#!/usr/bin/env python3
"""Restore verified Step-4 imports; never run Lake builds or change native state.

snapshot is gated on all 22 receipts and the continuing coordinator's verified
graph. install-root and audit are separate, explicit post-controller operations.
"""
from pathlib import Path, PurePosixPath
from contextlib import contextmanager
from datetime import datetime, timezone
import argparse
import fcntl
import gzip
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "evidence/verified-native"
COUNT = 22
MODULE = "FockCounterexample"
LEAN = "leanprover/lean4:v4.36.0-rc2"
MATHLIB = "65d730f7150f21fdfa32f3e73a3f549c1f96a0e9"
COORDINATOR = "01a2359e-0737-7862-b366-85d9390db56b"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PIN_FILES = ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    with path.open("rb") as handle:
        result = hashlib.sha256()
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            result.update(block)
        return result.hexdigest()


def read_json(path):
    return json.loads(path.read_text())


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def relative(path):
    return path.resolve().relative_to(ROOT.resolve()).as_posix()


def safe_path(name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and str(p) == name,
            f"Unsafe archive/project path: {name}")
    return ROOT / name


def pins():
    require((ROOT / "lean-toolchain").read_text().strip() == LEAN, "Wrong Lean pin")
    manifest = read_json(ROOT / "lake-manifest.json")
    require(any(p["name"] == "mathlib" and p["rev"] == MATHLIB
                for p in manifest["packages"]), "Wrong Mathlib pin")
    return {name: digest(ROOT / name) for name in PIN_FILES}


def controller_idle():
    require(not (ROOT / ".lean-workflow.lock").exists(),
            "Native controller lock exists; wait for it to exit (do not remove its lock).")


@contextmanager
def lock(kind):
    runtime = Path(os.environ.get("XDG_RUNTIME_DIR", "/tmp"))
    identity = sha(str(ROOT).encode())[:16]
    name = f"leanworkflow-{identity}.compile.lock" if kind == "compile" else f"nge-prepare-{identity}.lock"
    with (runtime / name).open("a") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        yield


def axiom_sets(output, declarations):
    result = {}
    for name in declarations:
        found = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
        if found:
            axioms = {a.strip() for a in found[1].split(",") if a.strip()}
        else:
            require(re.search("'" + re.escape(name) + r"' does not depend on any axioms", output),
                    f"Missing recursive axiom output for {name}")
            axioms = set()
        require(axioms <= ALLOWED, f"Disallowed axioms for {name}: {sorted(axioms-ALLOWED)}")
        result[name] = sorted(axioms)
    return result


def root_source(ids):
    return ("-- Generated delivery import root; native proof declarations are unchanged.\n"
            "-- A direct Lean invocation imports restored artifacts and audits all endpoints.\n" +
            "".join(f"import {MODULE}.{name}\n" for name in ids) + "\n" +
            "".join(f"#print axioms {name}\n" for name in ids)).encode()


def owner_data():
    """Normalize the two existing archive layouts without altering either."""
    result = []
    for folder, checksum, full_paths in [
        ("owner-reuse", "compiled-closure.sha256", True),
        ("owner-tableau-reuse", "compiled-closure.tar.gz.sha256", False),
    ]:
        base = ROOT / "evidence" / folder
        meta = read_json(base / "manifest.json")
        require(meta["lean"] == LEAN and meta["mathlib"] == MATHLIB, f"Wrong owner pins: {folder}")
        entries, sources = {}, {}
        for module in meta["modules"]:
            source = ROOT / module["source"] if full_paths else ROOT / "vendor/mackey-core" / module["source"]
            require(digest(source) == module["source_sha256"], f"Owner source changed: {source}")
            sources[module["module"]] = relative(source)
            if full_paths:
                for suffix, expected in module["artifacts"].items():
                    name = ".lake/build/lib/lean/" + module["module"].replace(".", "/") + "." + suffix
                    entries[name] = {"sha256": expected, "target": name}
            else:
                for artifact in module["artifacts"]:
                    name = artifact["path"]
                    entries[name] = {"sha256": artifact["sha256"], "target": ".lake/build/lib/lean/" + name}
        archive = base / "compiled-closure.tar.gz"
        expected_sha = (base / checksum).read_text().split()[0]
        require(digest(archive) == expected_sha, f"Owner archive changed: {archive}")
        result.append({"folder": folder, "modules": sources, "entries": entries,
                       "archive": relative(archive), "archive_sha256": expected_sha,
                       "manifest_sha256": digest(base / "manifest.json"),
                       "checksum_file": relative(base / checksum), "checksum_sha256": digest(base / checksum)})
    return result


def completed_records():
    state = read_json(ROOT / "state.json")
    items = state["plan"]["items"]
    ids = [item["id"] for item in items]
    require(len(ids) == COUNT and len(set(ids)) == COUNT, f"Expected {COUNT} planned items")
    require(state["input"]["moduleRoot"] == MODULE and state["input"]["lean"] == LEAN
            and state["input"]["mathlib"] == MATHLIB, "Native workspace pins/root changed")
    require(state["input"].get("deferCloseout") is True and not state.get("complete"),
            "This preparation path is for deferred Step-4 closeout, not a Step-5 transition")
    missing = [name for name in ids if not state.get("proved", {}).get(name)]
    require(not missing, f"Native proofs incomplete ({COUNT-len(missing)}/{COUNT}): {', '.join(missing)}")
    require(state.get("proofCoordinatorSession") == COORDINATOR, "Continuing coordinator session changed")
    graph = state.get("proofGraph", {})
    require(graph.get("verified") is True, "Continuing coordinator graph is not verified")
    require(read_json(ROOT / "proof-graph.json") == graph, "Exported graph differs from native state")
    actual = graph["graph"]
    require(not actual.get("repairs") and not actual.get("holds") and not actual.get("blocker"),
            "Coordinator graph still has repairs/holds/blocker")
    routes = {route["id"]: route for route in actual["routes"]}
    require(set(routes) == set(ids), "Coordinator graph does not cover all 22 items")
    records = []
    for item in items:
        name = item["id"]
        source = ROOT / MODULE / (name + ".lean")
        receipt_path = ROOT / "evidence" / (name + "-compile.json")
        receipt = read_json(receipt_path)
        source_hash = digest(source)
        artifact = ROOT / ".lake/build/lib/lean" / MODULE / (name + ".olean")
        require(source_hash == state["proved"][name] == receipt.get("source_sha256"), f"Source/receipt mismatch: {name}")
        require(receipt.get("ok") is True and receipt["build"]["code"] == 0
                and receipt["axioms"]["code"] == 0, f"Unsuccessful native receipt: {name}")
        axiom_sets(receipt["axioms"]["output"], [name])
        require(digest(artifact) == receipt.get("olean_sha256"), f"Artifact/receipt mismatch: {name}")
        require(routes[name].get("proofHash") == source_hash
                and set(routes[name]["deps"]) <= set(item["deps"]), f"Unbound coordinator route: {name}")
        records.append({"id": name, "module": MODULE + "." + name, "source": relative(source),
                        "source_sha256": source_hash, "receipt": relative(receipt_path),
                        "receipt_sha256": digest(receipt_path), "olean_sha256": digest(artifact)})
    verify_receipts = []
    for path in sorted((ROOT / "evidence").glob("proof-coordinator-*.json")):
        receipt = read_json(path)
        context = receipt.get("context", {})
        if context.get("phase") != "verify" or receipt.get("answer") != actual:
            continue
        if context.get("proved") != state["proved"] or context.get("plan") != state["plan"]:
            continue
        if any(context.get("translations", {}).get(name) != state.get("translations", {}).get(name) for name in ids):
            continue
        verify_receipts.append(relative(path))
    require(verify_receipts, "No native coordinator verify receipt matches the exact graph/proofs/plan/translations")
    return state, records, verify_receipts[-1]


def imports(source):
    """Read ordinary Lean import headers, respecting nested block comments."""
    text = source.read_text()
    out, depth, index = [], 0, 0
    while index < len(text):
        if depth and text.startswith("-/", index):
            depth -= 1; index += 2
        elif text.startswith("/-", index):
            depth += 1; index += 2
        elif depth:
            out.append("\n" if text[index] == "\n" else " "); index += 1
        elif text.startswith("--", index):
            end = text.find("\n", index)
            index = len(text) if end < 0 else end
        elif text[index] == '"':
            # Proof bodies can contain comment markers inside strings. They
            # are irrelevant to headers, but must not alter comment depth.
            out.append('"'); index += 1
            while index < len(text):
                ch = text[index]; out.append(ch); index += 1
                if ch == "\\" and index < len(text):
                    out.append(text[index]); index += 1
                elif ch == '"':
                    break
        else:
            out.append(text[index]); index += 1
    require(depth == 0, f"Unclosed comment: {source}")
    result = []
    for line in "".join(out).splitlines():
        line = line.strip()
        if not line or line in {"module", "prelude"}:
            continue
        match = re.fullmatch(r"(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?(.+)", line)
        if not match:
            break
        for name in match[1].split():
            require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", name), f"Unsupported import header: {line}")
            result.append(name)
    return result


def local_closure(records, owners, support_roots):
    owner_sources = {name: path for owner in owners for name, path in owner["modules"].items()}
    roots = [ROOT] + [safe_path(name) for name in support_roots]
    package_manifest = read_json(ROOT / "lake-manifest.json")
    packages = [ROOT / ".lake/packages" / p["name"] for p in package_manifest["packages"]]
    seen, local = set(), []
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        if name in owner_sources:
            source, kind = safe_path(owner_sources[name]), "owner"
        else:
            rel = Path(*name.split(".")).with_suffix(".lean")
            candidates = list(dict.fromkeys(root / rel for root in roots if (root / rel).is_file()))
            require(len(candidates) <= 1, f"Ambiguous local import {name}: {candidates}")
            if candidates:
                source, kind = candidates[0], "local"
            elif name.split(".")[0] in {"Init", "Lean", "Std"} or any((p / rel).is_file() for p in packages):
                return  # Pinned toolchain/package source; no upstream traversal or rebuild.
            else:
                raise ValueError(f"Unresolved actual import {name}; retain its source and pass --support-root if needed")
        dependencies = imports(source)
        for imported in dependencies:
            visit(imported)
        if kind == "local":
            stem = ROOT / ".lake/build/lib/lean" / Path(*name.split("."))
            require(stem.with_suffix(".olean").is_file(), f"Missing local import artifact: {name}")
            artifacts = []
            for base in [ROOT / ".lake/build/lib/lean", ROOT / ".lake/build/ir"]:
                prefix = base / Path(*name.split("."))
                if prefix.parent.exists():
                    artifacts.extend(path for path in prefix.parent.glob(prefix.name + ".*") if path.is_file())
            local.append({"module": name, "source": relative(source), "source_sha256": digest(source),
                          "imports": dependencies, "artifacts": sorted(set(map(relative, artifacts)))})
    for record in records:
        visit(record["module"])
    return local


def validate_tar(path, entries):
    with tarfile.open(path, "r:gz") as tf:
        members = tf.getmembers()
        require(len(members) == len(entries) and {m.name for m in members} == set(entries), f"Archive member mismatch: {path}")
        for member in members:
            safe_path(member.name)
            require(member.isfile(), f"Non-regular archive member: {member.name}")
            require(sha(tf.extractfile(member).read()) == entries[member.name]["sha256"], f"Bad archived bytes: {member.name}")


def write_tar(path, payload):
    with path.open("wb") as handle, gzip.GzipFile(filename="", fileobj=handle, mode="wb", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w") as tf:
            for name, data in sorted(payload.items()):
                info = tarfile.TarInfo(name); info.size = len(data); info.mode = 0o644
                tf.addfile(info, io.BytesIO(data))


def snapshot(support_roots):
    state, records, coordinator_receipt = completed_records()
    controller_idle()
    pinned = pins()
    owners = owner_data()
    closure = local_closure(records, owners, support_roots)
    require(not OUT.exists(), f"Snapshot output already exists; preserve it: {OUT}")
    payload, entries = {}, {}
    def add(name, path=None, data=None, role="metadata", target=None):
        value = data if data is not None else path.read_bytes()
        require(name not in payload, f"Duplicate snapshot member: {name}")
        payload[name] = value
        entries[name] = {"sha256": sha(value), "bytes": len(value), "role": role}
        if target:
            entries[name]["target"] = target
    for module in closure:
        add("sources/" + module["source"], path=safe_path(module["source"]), role="source", target=module["source"])
        for artifact in module["artifacts"]:
            add(artifact, path=safe_path(artifact), role="artifact", target=artifact)
    evidence = ["state.json", "proof-graph.json", coordinator_receipt] + PIN_FILES + [r["receipt"] for r in records]
    if (ROOT / "evidence/external-lean-verifications.json").exists():
        evidence.append("evidence/external-lean-verifications.json")
    for name in evidence:
        add("metadata/" + name, path=safe_path(name), target=name)
    aggregate = root_source([r["id"] for r in records])
    add("generated/FockCounterexample.lean", data=aggregate, role="root_template")
    # Recheck the exact inputs after collecting bytes; never snapshot an active change.
    require(read_json(ROOT / "state.json") == state, "Native state changed during snapshot preparation")
    for entry in entries.values():
        if entry.get("target"):
            require(digest(safe_path(entry["target"])) == entry["sha256"], f"Input changed: {entry['target']}")
    with tempfile.TemporaryDirectory(prefix="nge-native-snapshot-") as tmp:
        archive = Path(tmp) / "compiled-native.tar.gz"
        write_tar(archive, payload)
        manifest = {"format": 1, "kind": "verifiedStep4-artifact-snapshot", "lean": LEAN,
                    "mathlib": MATHLIB, "coordinator_session": COORDINATOR, "pins": pinned,
                    "native_records": records, "local_import_closure": closure,
                    "support_source_roots": support_roots, "coordinator_receipt": coordinator_receipt,
                    "proof_graph_input_hash": state["proofGraph"]["inputHash"],
                    "workflow_complete_at_snapshot": state.get("complete", False),
                    "deferCloseout": state["input"].get("deferCloseout", False),
                    "owners": owners, "files": entries,
                    "aggregate_source_sha256": sha(aggregate), "archive_sha256": digest(archive)}
        OUT.mkdir()
        (OUT / "compiled-native.tar.gz").write_bytes(archive.read_bytes())
        (OUT / "manifest.json").write_bytes(encoded(manifest))
        (OUT / "compiled-native.tar.gz.sha256").write_text(manifest["archive_sha256"] + "  compiled-native.tar.gz\n")
    print(f"Saved {len(records)} checked native modules and {len(closure)-len(records)} local support modules; no compilation or state transition.")


def checked_manifest():
    meta = read_json(OUT / "manifest.json")
    require(meta["format"] == 1 and meta["lean"] == LEAN and meta["mathlib"] == MATHLIB, "Snapshot pins/format changed")
    require(len(meta["native_records"]) == COUNT and meta["coordinator_session"] == COORDINATOR, "Wrong snapshot scope/session")
    require(pins() == meta["pins"], "Checkout pin files differ from the snapshot")
    require(owner_data() == meta["owners"], "Owner archive/source bindings differ from snapshot")
    archive = OUT / "compiled-native.tar.gz"
    require(digest(archive) == meta["archive_sha256"], "Native archive hash mismatch")
    require((OUT / "compiled-native.tar.gz.sha256").read_text().split()[0] == meta["archive_sha256"], "Native archive checksum file mismatch")
    validate_tar(archive, meta["files"])
    # Never alter proofs, receipts, pin files or state. These must be delivered in Git.
    for entry in meta["files"].values():
        if entry.get("target") and entry["role"] != "artifact":
            require(safe_path(entry["target"]).is_file() and digest(safe_path(entry["target"])) == entry["sha256"],
                    f"Bound source/evidence differs or is missing: {entry['target']}")
    return meta


def restore(meta):
    for owner in meta["owners"]:
        validate_tar(safe_path(owner["archive"]), owner["entries"])
    jobs = [(safe_path(owner["archive"]), owner["entries"]) for owner in meta["owners"]]
    jobs.append((OUT / "compiled-native.tar.gz", {name: entry for name, entry in meta["files"].items() if entry["role"] == "artifact"}))
    restored = 0
    for archive, entries in jobs:
        with tarfile.open(archive, "r:gz") as tf:
            for name, entry in entries.items():
                target = safe_path(entry["target"])
                if not target.exists() or digest(target) != entry["sha256"]:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(tf.extractfile(name).read())
                    restored += 1
    print(f"Restored {restored} exact owner/native/support artifact files; no compiler or standalone owner audits ran.")


def install_root(meta):
    with tarfile.open(OUT / "compiled-native.tar.gz", "r:gz") as tf:
        data = tf.extractfile("generated/FockCounterexample.lean").read()
    require(sha(data) == meta["aggregate_source_sha256"], "Wrong root template")
    target = ROOT / (MODULE + ".lean")
    if target.exists() and target.read_bytes() != data:
        # Preserve the prior entrypoint rather than silently discarding it.
        previous = OUT / ("entrypoint-before-" + digest(target) + ".lean")
        if not previous.exists():
            previous.write_bytes(target.read_bytes())
    target.write_bytes(data)
    print("Installed the exact aggregate import/axiom root; no native module source or state changed.")


def audit(meta):
    source = ROOT / (MODULE + ".lean")
    require(source.is_file() and digest(source) == meta["aggregate_source_sha256"], "Install the bound aggregate root first")
    for owner in meta["owners"]:
        for entry in owner["entries"].values():
            require(digest(safe_path(entry["target"])) == entry["sha256"], "Restore exact owner artifacts first")
    for entry in meta["files"].values():
        if entry["role"] == "artifact":
            require(digest(safe_path(entry["target"])) == entry["sha256"], "Restore exact native/support artifacts first")
    artifact = ROOT / ".lake/build/lib/lean/FockCounterexample.olean"
    artifact.parent.mkdir(parents=True, exist_ok=True)
    command = ["lake", "env", "lean", "-j1", "-o", relative(artifact), source.name]
    with lock("compile"):
        controller_idle()
        run = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    evidence = OUT / "audits" / stamp
    evidence.mkdir(parents=True)
    (evidence / "import-axioms.log").write_text(run.stdout)
    result = {"command": command, "exit_code": run.returncode, "ok": False,
              "aggregate_source_sha256": digest(source), "log_sha256": digest(evidence / "import-axioms.log"),
              "snapshot_manifest_sha256": digest(OUT / "manifest.json"), "native_state_changed": False,
              "upstream_rebuild": False, "native_step5_complete_claim": False}
    try:
        require(run.returncode == 0, "Aggregate import/audit failed; see " + relative(evidence / "import-axioms.log"))
        result["axioms"] = axiom_sets(run.stdout, [r["id"] for r in meta["native_records"]])
        result["aggregate_olean_sha256"] = digest(artifact)
        result["ok"] = True
    finally:
        (evidence / "receipt.json").write_bytes(encoded(result))
    print(f"One aggregate import compile and all {COUNT} recursive axiom checks passed (Std3 only): {relative(evidence)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["status", "render-root", "snapshot", "restore", "install-root", "audit"])
    parser.add_argument("--support-root", action="append", default=[], help="Retained project-relative source root for an actually imported local helper")
    args = parser.parse_args()
    if args.command == "render-root":
        state = read_json(ROOT / "state.json")
        sys.stdout.buffer.write(root_source([i["id"] for i in state["plan"]["items"]]))
        return
    if args.command == "status":
        pins()
        state, records, receipt = completed_records()
        print(json.dumps({"checked":len(records),"graph_verified":True,"coordinator_session":state["proofCoordinatorSession"],"verify_receipt":receipt},sort_keys=True))
        return
    with lock("delivery"):
        controller_idle()
        if args.command == "snapshot":
            snapshot(args.support_root)
        else:
            meta = checked_manifest()
            {"restore":restore,"install-root":install_root,"audit":audit}[args.command](meta)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, tarfile.TarError) as error:
        raise SystemExit(str(error))
