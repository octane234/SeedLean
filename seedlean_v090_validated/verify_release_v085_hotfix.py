#!/usr/bin/env python3
"""Exact original candidate preservation and additive hotfix integrity."""
import json,sys
from pathlib import Path
import verify_release_v083 as common
import verify_release_v085 as old
H=Path(__file__).resolve().parent
BASE='8ffca2bbe61c31898ca5a3b8de99ccfd55bd4136c1b7f68eaa1115a26f998ed8'
def verify(args):
    old.verify([])
    f=json.loads((H/'frozen_v085_hotfix.json').read_bytes());originals=f['original_files_sha256']
    common.require(f['original_zip_sha256']==BASE and len(originals)==410,'original candidate identity')
    names=set()
    for row in (H/'SHA256SUMS_v085_hotfix.txt').read_text(encoding='utf8').splitlines():
        digest,n=row.split('  ',1);common.safe(n)
        common.require(n not in names and common.sha(H/n)==digest,'payload '+n);names.add(n)
    common.require(set(originals)<=names,'candidate coverage')
    for n,d in originals.items():
        common.safe(n);common.require(common.sha(H/n)==d,'original byte drift '+n)
    if args:common.require(len(args)==1 and common.sha(Path(args[0]))==BASE,'original candidate archive')
    print(f'PASS: {len(names)} hotfix payloads; 410 byte-identical original v0.8.5 files')
if __name__=='__main__':verify(sys.argv[1:])
