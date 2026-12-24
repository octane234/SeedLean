#!/usr/bin/env python3
"""Exact candidate preservation and additive fixture hotfix integrity."""
import json,sys
from pathlib import Path
import verify_release_v083 as common
import verify_release_v084 as old
H=Path(__file__).resolve().parent
BASE='bf5994e30976606ca37468644295e5e44bf39407661db6b56153a25a11fa2153'
def verify(args):
    old.verify([])
    f=json.loads((H/'frozen_v084_hotfix.json').read_bytes());originals=f['original_files_sha256']
    common.require(f['original_zip_sha256']==BASE and len(originals)==365,'original candidate identity')
    names=set()
    for row in (H/'SHA256SUMS_v084_hotfix.txt').read_text(encoding='utf8').splitlines():
        digest,n=row.split('  ',1);common.safe(n)
        common.require(n not in names and common.sha(H/n)==digest,'payload '+n);names.add(n)
    common.require(set(originals)<=names,'candidate coverage')
    for n,d in originals.items():
        common.safe(n);common.require(common.sha(H/n)==d,'original byte drift '+n)
    if args:common.require(len(args)==1 and common.sha(Path(args[0]))==BASE,'original candidate archive')
    print(f'PASS: {len(names)} hotfix payloads; 365 byte-identical original v0.8.4 files')
if __name__=='__main__':verify(sys.argv[1:])
