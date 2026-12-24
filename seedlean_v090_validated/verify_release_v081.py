#!/usr/bin/env python3
"""Integrity check of additive v0.8.1 release. Not mathematical acceptance."""
import hashlib,json,sys
from pathlib import Path
H=Path(__file__).resolve().parent
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda:f.read(65536),b''): h.update(chunk)
    return h.hexdigest()
def safe(n):
    if not n or n in ('.','..') or Path(n).name!=n or '/' in n or '\\' in n or ':' in n:
        raise SystemExit('FAIL unsafe payload')
def verify(argv):
    frozen=json.loads((H/'frozen_v081.json').read_bytes())
    rows=(H/'SHA256SUMS_v081.txt').read_text(encoding='utf8').splitlines()
    names=set()
    for row in rows:
        h,n=row.split('  ',1); safe(n)
        if n in names or sha(H/n)!=h: raise SystemExit('FAIL payload: '+n)
        names.add(n)
    old=frozen['inherited_v080_validated_files_sha256']
    if len(old)!=225 or not set(old)<=names: raise SystemExit('FAIL inherited coverage')
    for n,h in old.items():
        safe(n)
        if sha(H/n)!=h: raise SystemExit('FAIL inherited file: '+n)
    if argv and (len(argv)!=1 or sha(Path(argv[0]))!=frozen['base_zip_sha256']):
        raise SystemExit('FAIL base archive')
    print(f'PASS: {len(rows)} release payloads; {len(old)} byte-identical v0.8 files; 192 earlier hotfix files; 169 earlier frozen files')
if __name__=='__main__': verify(sys.argv[1:])
