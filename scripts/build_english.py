#!/usr/bin/env python3
"""Build the English PDF twice and retain its exact source/build hashes.

Requires pdfLaTeX, AMS packages, hyperref and TikZ (TeX Live
texlive-latex-base, texlive-latex-recommended, texlive-pictures).
TEXINPUTS may point to an unpacked TeX tree when system packages are absent.
"""
from pathlib import Path
import hashlib
import json
import os
import subprocess

ROOT = Path(__file__).resolve().parents[1]
source = ROOT / 'english/nge-fock-span-counterexample.tex'
pdf = source.with_suffix('.pdf')
env = os.environ.copy()
env.setdefault('SOURCE_DATE_EPOCH', '1796169600')
logs = []
for number in (1, 2):
    result = subprocess.run(
        ['pdflatex', '-interaction=nonstopmode', '-halt-on-error', source.name],
        cwd=source.parent, env=env, text=True, capture_output=True)
    logs.append(f'PASS {number}\n{result.stdout}{result.stderr}')
    if result.returncode:
        raise SystemExit(logs[-1])
if 'undefined references' in logs[-1] or 'Overfull' in logs[-1]:
    raise SystemExit('Unresolved references or overflowing content in final PDF pass')
out = ROOT / 'evidence/english-build'
out.mkdir(parents=True, exist_ok=True)
log = out / 'build.log'
log.write_text('\n'.join(logs))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
receipt = {
    'ok': True, 'source': str(source.relative_to(ROOT)),
    'source_sha256': sha(source), 'pdf': str(pdf.relative_to(ROOT)),
    'pdf_sha256': sha(pdf), 'pdf_bytes': pdf.stat().st_size,
    'command': ['pdflatex', '-interaction=nonstopmode', '-halt-on-error', source.name],
    'passes': 2, 'source_date_epoch': env['SOURCE_DATE_EPOCH'],
    'log_sha256': sha(log), 'lean_verification_claim': False,
    'source_inputs': {
        str(p.relative_to(ROOT)): sha(p)
        for p in sorted(source.parent.glob('*.tex'))
        if not p.name.endswith('-draft.tex')
    },
}
(out / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
