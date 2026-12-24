#!/usr/bin/env python3
"""Verify cumulative lineage and candidate payloads, not authenticity."""
import json,sys
from pathlib import Path
import verify_release_v083 as old
import verify_release_v083_validated as prev
H=Path(__file__).resolve().parent
BASE='1970ff9abbab0f238aa7ddd78c4b94725e2558f27d001ab55968d6fd43bc4fb1'
def verify(args):
    prev.verify([])
    f=json.loads((H/'frozen_v084.json').read_bytes());inherited=f['inherited_files_sha256']
    old.require(f['validated_v083_zip_sha256']==BASE and len(inherited)==342,'validated v0.8.3 identity')
    names=set()
    for row in (H/'SHA256SUMS_v084.txt').read_text(encoding='utf8').splitlines():
        digest,n=row.split('  ',1);old.safe(n)
        old.require(n not in names and old.sha(H/n)==digest,'payload '+n);names.add(n)
    old.require(set(inherited)<=names,'inherited coverage')
    for n,d in inherited.items():
        old.safe(n);old.require(old.sha(H/n)==d,'inherited byte drift '+n)
    if args:old.require(len(args)==1 and old.sha(Path(args[0]))==BASE,'validated v0.8.3 archive digest')
    print(f'PASS: {len(names)} v0.8.4 payloads; 342 byte-identical validated v0.8.3 files')
if __name__=='__main__':verify(sys.argv[1:])
