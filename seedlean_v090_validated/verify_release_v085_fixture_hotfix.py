#!/usr/bin/env python3
"""Exact preservation of the first hotfix and additive final fixture repair."""
import json,sys
from pathlib import Path
import verify_release_v083 as common
import verify_release_v085_hotfix as old
H=Path(__file__).resolve().parent
BASE='e85fe1f4934e93994a3569a0ea176aeec8e8901d33f06619f5db6ced8e1bfe3f'
def verify(args):
    old.verify([])
    f=json.loads((H/'frozen_v085_fixture_hotfix.json').read_bytes());originals=f['original_files_sha256']
    common.require(f['original_zip_sha256']==BASE and len(originals)==424,'original first hotfix identity')
    names=set()
    for row in (H/'SHA256SUMS_v085_fixture_hotfix.txt').read_text(encoding='utf8').splitlines():
        digest,n=row.split('  ',1);common.safe(n)
        common.require(n not in names and common.sha(H/n)==digest,'payload '+n);names.add(n)
    common.require(set(originals)<=names,'first hotfix coverage')
    for n,d in originals.items():
        common.safe(n);common.require(common.sha(H/n)==d,'original byte drift '+n)
    if args:common.require(len(args)==1 and common.sha(Path(args[0]))==BASE,'original first hotfix archive')
    print(f'PASS: {len(names)} fixture hotfix payloads; 424 byte-identical first hotfix files')
if __name__=='__main__':verify(sys.argv[1:])
