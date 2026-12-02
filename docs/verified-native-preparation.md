# Restoring the verified native imports

`scripts/prepare_verified.py` prepares delivery from the native Step-4 receipts.
It never runs `lake build`, rebuilds an upstream library, edits a proof module,
or changes `state.json`. It does not mark the native workflow complete or run
Step 5. Closeout remains deferred.

The snapshot is not created by installing this script. The gate initially
refused the 21/22 state. All 22 receipts and their actual import closure have
now been inspected read-only; final coordinator verification and the
controller's clean exit are still separate requirements. The snapshot command
refuses an unverified graph or an active native controller lock. The controller
and its continuing coordinator must finish normally first.

## Root's one-time snapshot

After all 22 proofs and the exact final graph are verified, run:

```sh
python3 scripts/prepare_verified.py status
python3 scripts/prepare_verified.py snapshot
```

This requires the existing continuing coordinator session, all 22 successful
native compile/recursive-axiom receipts, exact source and `.olean` hashes,
verified routes bound to those same hashes, and a matching coordinator
`verify` receipt. The exported graph must equal the native state's graph.
Neither the graph nor a receipt is manufactured by this preparation script.

The result is `evidence/verified-native/manifest.json`,
`compiled-native.tar.gz`, and its SHA256 file. The manifest binds:

- Lean `v4.36.0-rc2`, Mathlib
  `65d730f7150f21fdfa32f3e73a3f549c1f96a0e9`, and the exact pin files;
- every native module's source, receipt and actual compiled artifact;
- the actual local import closure, including any retained proof-support
  modules, with their exact sources and artifact files;
- the exact native state, graph and coordinator-verification evidence;
- both existing owner archives and their source/artifact manifests;
- the generated aggregate import/axiom root.

The archive contains the native/support artifacts, source copies and metadata
copies. Source and receipt copies are inspection evidence: restoration checks
the committed source/evidence files and never overwrites them or native state.
Commit the manifest-listed source and receipt paths along with the snapshot;
this includes a retained helper source if the final module actually imports
one. Unused scratch/helper modules are excluded.

Sources are normally resolved from the project root, while the two owner
closures use their existing vendor map. If a genuinely imported local support
module lives under another retained project-relative source root, provide it
explicitly, for example:

```sh
python3 scripts/prepare_verified.py snapshot --support-root evidence/retained-support
```

Its compiled module must already be present at its normal module path under
`.lake/build/lib/lean`. The script does not compile or invent a replacement.
Missing or ambiguous imports fail preparation. It does not traverse or
repackage the pinned Mathlib/toolchain implementation.

An existing snapshot is never silently replaced. Preserve it as evidence
before preparing a changed verified frontier through an explicitly revised
delivery process.

## A fresh checkout

Install the pinned Lean toolchain through elan. Materialize the committed
Lake dependencies and obtain the pinned Mathlib cache once:

```sh
lake update
lake exe cache get
```

Keep `lean-toolchain`, `lake-manifest.json`, and `lakefile.toml` at their
committed bytes. The restoration manifest checks these exact pins. Do not
substitute a newer Mathlib checkout or run a full native/owner library build.

Then restore the existing owner14 and owner59 archives and all native/support
artifacts in one preparation path:

```sh
python3 scripts/prepare_verified.py restore
python3 scripts/prepare_verified.py install-root
python3 scripts/prepare_verified.py audit
```

`restore` validates all archive members/hashes and the existing source/receipt
files, then writes only build artifacts. The owner archives remain unchanged.
Their 14 overlapping modules have matching source/artifact bindings. The
legacy `prepare_owner.py` and `prepare_tableau_owner.py` remain available for
their separate owner audits, but are not needed in this combined path.

`install-root` is an explicit post-controller operation. It generates
`FockCounterexample.lean` with direct imports of the actual 22 native modules
and one `#print axioms` command for each registered endpoint. If the prior
entrypoint differs, its exact bytes are preserved beside the snapshot before
replacement. No endpoint's proof source is changed. Before snapshotting, the
generator can be inspected without modifying the root:

```sh
python3 scripts/prepare_verified.py render-root
```

`audit` takes the shared compilation lock and performs exactly one Lean
invocation:

```sh
lake env lean -j1 -o .lake/build/lib/lean/FockCounterexample.olean FockCounterexample.lean
```

The existing 22 native artifacts and owner artifacts are imported. Only the
aggregate root is elaborated and emitted. Its 22 recursive axiom results must
each be a subset of `propext`, `Classical.choice`, and `Quot.sound`.
Missing output, a compiler failure, or any other axiom makes the audit fail.
The generated root `.olean` then supplies the ordinary
`import FockCounterexample` entrypoint.

Each actual audit writes a new timestamped log and receipt under
`evidence/verified-native/audits/`; it does not overwrite earlier audits.
The receipt binds the exact root, result artifact, snapshot manifest and log.
No receipt claiming that this audit passed exists merely because the script
or snapshot was prepared. No Step-5 completion is asserted by this delivery
check.

## Preparation validation

The script was syntax checked without invoking Lean. Its archive plumbing was
checked on temporary data for deterministic output and rejection of altered
bytes; its import reader was checked on nested comments and quoted comment
markers. All 22 modules' source/receipt/`.olean` bindings and stored Std3-only
axiom outputs were checked read-only. The actual completed local import closure
contains exactly those 22 modules; no additional support module is imported.
The snapshot command rediscovers and validates the closure rather than relying
on that observation if an approved final input subsequently changes.

No snapshot, aggregate-root overwrite, compilation or new axiom audit was run
as part of preparing this script.
