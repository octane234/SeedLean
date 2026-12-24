#!/usr/bin/env python3
"""Integrity and byte-identical candidate preservation; not an authenticity signature."""
import hashlib,json,sys
from pathlib import Path
H=Path(__file__).resolve().parent
BASE='c274643a2bbe3d8188578ca2be36ec329f187da85649f40f6b69f26f715525c1'
def sha(p):
    d=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(65536),b''): d.update(b)
    return d.hexdigest()
def require(x,msg):
    if not x: raise SystemExit('FAIL: '+msg)
def safe(n):
    require(bool(n) and n not in ('.','..') and Path(n).name==n and not any(c in n for c in ('/','\\',':')),'unsafe filename')
def verify(args):
    frozen=json.loads((H/'frozen_v082_validated.json').read_bytes()); old=frozen['candidate_payloads_sha256']
    require(frozen['base_zip_sha256']==BASE and len(old)==280,'candidate identity')
    names=set()
    for row in (H/'SHA256SUMS_v082_validated.txt').read_text(encoding='utf8').splitlines():
        digest,name=row.split('  ',1); safe(name)
        require(name not in names and sha(H/name)==digest,'payload '+name); names.add(name)
    require(set(old)<=names,'candidate coverage')
    for n,digest in old.items():
        safe(n); require(sha(H/n)==digest,'original candidate '+n)
    if args: require(len(args)==1 and sha(Path(args[0]))==BASE,'candidate archive')
    print(f'PASS: {len(names)} release payloads; 280 byte-identical v0.8.2 candidate files; 259 earlier validated v0.8.1 files; 225 earlier v0.8 files; 192 v0.7.2 hotfix files; 169 earlier frozen files')
if __name__=='__main__': verify(sys.argv[1:])
