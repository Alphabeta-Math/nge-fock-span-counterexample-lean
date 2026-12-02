#!/usr/bin/env python3
"""Restore the pinned owner tableau closure and audit its imported theorem."""
from pathlib import Path
import fcntl
import hashlib
import json
import os
import re
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'evidence/owner-tableau-reuse'
meta = json.loads((OUT / 'manifest.json').read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert (ROOT / 'lean-toolchain').read_text().strip() == meta['lean']
pins = json.loads((ROOT / 'lake-manifest.json').read_text())
assert any(p['name'] == 'mathlib' and p['rev'] == meta['mathlib']
           for p in pins['packages'])
expected = {}
for entry in meta['modules']:
    source = ROOT / 'vendor/mackey-core' / entry['source']
    assert sha(source) == entry['source_sha256'], source
    for artifact in entry['artifacts']:
        assert artifact['path'] not in expected
        expected[artifact['path']] = artifact['sha256']
archive = OUT / 'compiled-closure.tar.gz'
assert sha(archive) == (OUT / 'compiled-closure.tar.gz.sha256').read_text().split()[0]
with tarfile.open(archive, 'r:gz') as tf:
    members = [m for m in tf.getmembers() if m.isfile()]
    assert {m.name for m in members} == set(expected)
    for member in members:
        data = tf.extractfile(member).read()
        assert hashlib.sha256(data).hexdigest() == expected[member.name]
        dest = ROOT / '.lake/build/lib/lean' / member.name
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists() or sha(dest) != expected[member.name]:
            dest.write_bytes(data)
runtime = Path(os.environ.get('XDG_RUNTIME_DIR', '/tmp'))
identity = hashlib.sha256(str(ROOT).encode()).hexdigest()[:16]
lock = runtime / f'leanworkflow-{identity}.compile.lock'
with lock.open('a') as handle:
    fcntl.flock(handle, fcntl.LOCK_EX)
    run = subprocess.run(['lake', 'env', 'lean', '-j1',
                          'evidence/owner-tableau-reuse/Audit.lean'],
                         cwd=ROOT, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
(OUT / 'ReplayAudit.log').write_text(run.stdout)
if run.returncode:
    raise SystemExit(run.stdout)
match = re.search(r"'OneSidedTableauCosetRepresentatives' depends on axioms:\s*\[([^\]]*)\]",
                  run.stdout)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
if not match or not {a.strip() for a in match[1].split(',')} <= allowed:
    raise SystemExit('Missing or disallowed recursive axiom audit')
print('Restored the exact owner tableau artifacts and passed their import/axiom audit.')
