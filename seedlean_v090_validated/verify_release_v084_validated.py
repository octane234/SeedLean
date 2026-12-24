#!/usr/bin/env python3
"""Validate exact hotfix lineage and additive evidence; not authenticity."""
import json,sys
from pathlib import Path
import verify_release_v083 as common
import verify_release_v084_hotfix as old
H=Path(__file__).resolve().parent
BASE='ed5d68295a8fbb1178df15ab7cb395d46649b7146390124e337592e75f0c55ea'
def verify(args):
    old.verify([])
    f=json.loads((H/'frozen_v084_validated.json').read_bytes());originals=f['hotfix_files_sha256']
    common.require(f['hotfix_zip_sha256']==BASE and len(originals)==375,'hotfix identity')
    names=set()
    for row in (H/'SHA256SUMS_v084_validated.txt').read_text(encoding='utf8').splitlines():
        digest,n=row.split('  ',1);common.safe(n)
        common.require(n not in names and common.sha(H/n)==digest,'payload '+n);names.add(n)
    common.require(set(originals)<=names,'hotfix coverage')
    for n,d in originals.items():
        common.safe(n);common.require(common.sha(H/n)==d,'hotfix byte drift '+n)
    if args:common.require(len(args)==1 and common.sha(Path(args[0]))==BASE,'hotfix archive digest')
    print(f'PASS: {len(names)} validated payloads; 375 byte-identical hotfix files; 365 original v0.8.4 candidate files')
if __name__=='__main__':verify(sys.argv[1:])
