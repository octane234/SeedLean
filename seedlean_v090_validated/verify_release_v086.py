#!/usr/bin/env python3
"""Verify additive predecessor lineage and exact candidate payloads."""
import json,sys
from pathlib import Path
import verify_release_v083 as common
import verify_release_v085_validated as old
H=Path(__file__).resolve().parent
BASE='2e5f3cc92fc2cff47ff6c4f6cbf3328ff6d816b8bc2735b19bba892b309ecdd8'
def verify(args):
    old.verify([])
    frozen=json.loads((H/'frozen_v086.json').read_bytes())
    prev=frozen['v085_validated_files_sha256']
    common.require(frozen['base_zip_sha256']==BASE and len(prev)==447,'base archive identity')
    names=set()
    for row in (H/'SHA256SUMS_v086.txt').read_text(encoding='utf8').splitlines():
        digest,n=row.split('  ',1);common.safe(n)
        common.require(n not in names and common.sha(H/n)==digest,'payload '+n);names.add(n)
    common.require(set(prev)<=names,'baseline coverage')
    for n,digest in prev.items():
        common.safe(n);common.require(common.sha(H/n)==digest,'predecessor drift '+n)
    if args:common.require(len(args)==1 and common.sha(Path(args[0]))==BASE,'predecessor archive digest')
    print(f'PASS: {len(names)} v0.8.6 payloads; 447 byte-identical validated v0.8.5 files')
if __name__=='__main__':verify(sys.argv[1:])
