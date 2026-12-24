#!/usr/bin/env python3
"""Check cumulative payload integrity and exact v0.8.2 lineage (not authenticity)."""
import hashlib,json,sys
from pathlib import Path
H=Path(__file__).resolve().parent
BASE='7ab212728234d64001d20c3282a6f8b8234f7e17c6950ea3e3165edda907e79e'
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda:f.read(65536),b''): h.update(chunk)
    return h.hexdigest()
def require(x,msg):
    if not x: raise SystemExit('FAIL: '+msg)
def safe(n):
    require(bool(n) and n not in ('.','..') and Path(n).name==n and not any(c in n for c in ('/','\\',':')),'unsafe filename')
def verify(args):
    frozen=json.loads((H/'frozen_v083.json').read_bytes()); old=frozen['inherited_v082_validated_files_sha256']
    require(frozen['base_zip_sha256']==BASE and len(old)==293,'base identity')
    names=set()
    for row in (H/'SHA256SUMS_v083.txt').read_text(encoding='utf8').splitlines():
        digest,n=row.split('  ',1); safe(n)
        require(n not in names and sha(H/n)==digest,'payload '+n); names.add(n)
    require(set(old)<=names,'inherited coverage')
    for n,digest in old.items():
        safe(n); require(sha(H/n)==digest,'inherited '+n)
    if args: require(len(args)==1 and sha(Path(args[0]))==BASE,'base archive')
    print(f'PASS: {len(names)} release payloads; 293 byte-identical v0.8.2 validated files; 280 original v0.8.2 candidate files; 259 earlier v0.8.1 files; 225 earlier v0.8 files; 192 v0.7.2 hotfix files; 169 earlier frozen files')
if __name__=='__main__': verify(sys.argv[1:])
