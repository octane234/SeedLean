#!/usr/bin/env python3
"""Integrity and exact hotfix lineage; not an authenticity signature."""
import json,sys
from pathlib import Path
import verify_release_v083 as old
import verify_release_v083_hotfix as hotfix
H=Path(__file__).resolve().parent
BASE='1c86e87d194803782fdf205b044d71ea7e013a513985b4bdd66b456696bad174'
def verify(args):
    hotfix.verify([])
    frozen=json.loads((H/'frozen_v083_validated.json').read_bytes())
    originals=frozen['hotfix_files_sha256']
    old.require(frozen['hotfix_zip_sha256']==BASE and len(originals)==330,'hotfix identity')
    names=set()
    for row in (H/'SHA256SUMS_v083_validated.txt').read_text(encoding='utf8').splitlines():
        digest,n=row.split('  ',1);old.safe(n)
        old.require(n not in names and old.sha(H/n)==digest,'payload '+n);names.add(n)
    old.require(set(originals)<=names,'hotfix coverage')
    for n,d in originals.items():
        old.safe(n);old.require(old.sha(H/n)==d,'hotfix byte drift '+n)
    if args:old.require(len(args)==1 and old.sha(Path(args[0]))==BASE,'hotfix archive digest')
    print(f'PASS: {len(names)} validated payloads; 330 byte-identical hotfix files; 316 original v0.8.3 candidate files')
if __name__=='__main__':verify(sys.argv[1:])
