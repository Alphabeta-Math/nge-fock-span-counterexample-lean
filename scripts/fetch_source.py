#!/usr/bin/env python3
"""Download the exact original source PDF and check its recorded digest."""
from pathlib import Path
import hashlib
import urllib.request

root = Path(__file__).resolve().parents[1]
dest = root / 'source/2302.09354v2.pdf'
dest.parent.mkdir(exist_ok=True)
data = urllib.request.urlopen('https://arxiv.org/pdf/2302.09354v2', timeout=60).read()
digest = hashlib.sha256(data).hexdigest()
expected = 'a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb'
if digest != expected:
    raise SystemExit(f'Source digest differs: {digest}; inspect before replacing the bound PDF')
dest.write_bytes(data)
print(f'Checked source PDF: {digest}')
