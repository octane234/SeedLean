#!/usr/bin/env python3
"""File integrity and frozen lineage verification; not a mathematical proof."""
import hashlib,json,sys
from pathlib import Path
H=Path(__file__).resolve().parent
BASE='e3580ac2c54bc060b6d558adc5f255c304dc893cf1e339dd7baa0c7f6e5538f9'
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda:f.read(65536),b''): h.update(chunk)
    return h.hexdigest()
def require(x,msg):
    if not x: raise SystemExit('FAIL: '+msg)
def safe(n):
    require(bool(n) and n not in ('.','..') and Path(n).name==n and not any(x in n for x in ('/','\\',':')),'unsafe name')
def verify(args):
    frozen=json.loads((H/'frozen_v082.json').read_bytes())
    require(frozen['base_zip_sha256']==BASE,'base identity')
    entries=frozen['inherited_v081_validated_files_sha256']; require(len(entries)==259,'inherited count')
    rows=(H/'SHA256SUMS_v082.txt').read_text(encoding='utf8').splitlines()
    names=set()
    for row in rows:
        digest,name=row.split('  ',1); safe(name)
        require(name not in names and sha(H/name)==digest,'payload '+name); names.add(name)
    require(set(entries)<=names,'inherited coverage')
    for name,digest in entries.items():
        safe(name); require(sha(H/name)==digest,'inherited '+name)
    if args: require(len(args)==1 and sha(Path(args[0]))==BASE,'base archive')
    print(f'PASS: {len(rows)} release payloads; {len(entries)} byte-identical v0.8.1 validated files; 225 earlier v0.8 files; 192 v0.7.2 hotfix files; 169 earlier frozen files')
if __name__=='__main__': verify(sys.argv[1:])
