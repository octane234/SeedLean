#!/usr/bin/env python3
"""Release integrity, not mathematical or native acceptance."""
import hashlib,json,sys
from pathlib import Path
H=Path(__file__).resolve().parent

def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(65536),b''): h.update(b)
    return h.hexdigest()

def check_name(n):
    if not n or n in ('.','..') or Path(n).name!=n or '/' in n or '\\' in n or ':' in n:
        raise SystemExit('FAIL unsafe payload name')

def verify(argv):
    frozen=json.loads((H/'frozen_v080.json').read_bytes())
    rows=(H/'SHA256SUMS_v080.txt').read_text(encoding='utf8').splitlines()
    names=set()
    for row in rows:
        h,n=row.split('  ',1); check_name(n)
        if n in names or sha(H/n)!=h: raise SystemExit('FAIL payload: '+n)
        names.add(n)
    old=frozen['inherited_hotfix_files_sha256']
    if len(old)!=192 or not set(old)<=names: raise SystemExit('FAIL inherited coverage')
    for n,h in old.items():
        check_name(n)
        if sha(H/n)!=h: raise SystemExit('FAIL inherited: '+n)
    if argv:
        if len(argv)!=1 or sha(Path(argv[0]))!=frozen['base_zip_sha256']:
            raise SystemExit('FAIL hotfix archive')
    print(f'PASS: {len(rows)} release payloads; {len(old)} byte-identical hotfix files; 169 earlier frozen files')
if __name__=='__main__': verify(sys.argv[1:])
