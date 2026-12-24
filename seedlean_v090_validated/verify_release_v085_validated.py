#!/usr/bin/env python3
"""Validate exact final fixture-hotfix lineage and additive evidence."""
import json,sys
from pathlib import Path
import verify_release_v083 as common
import verify_release_v085_fixture_hotfix as old
H=Path(__file__).resolve().parent
BASE='663d36c450148d74895c7b3bb557dd9e0403617364db6cad95024751345e5ff5'
def verify(args):
    old.verify([])
    f=json.loads((H/'frozen_v085_validated.json').read_bytes());originals=f['fixture_hotfix_files_sha256']
    common.require(f['fixture_hotfix_zip_sha256']==BASE and len(originals)==435,'fixture hotfix identity')
    names=set()
    for row in (H/'SHA256SUMS_v085_validated.txt').read_text(encoding='utf8').splitlines():
        digest,n=row.split('  ',1);common.safe(n)
        common.require(n not in names and common.sha(H/n)==digest,'payload '+n);names.add(n)
    common.require(set(originals)<=names,'fixture hotfix coverage')
    for n,d in originals.items():
        common.safe(n);common.require(common.sha(H/n)==d,'fixture hotfix byte drift '+n)
    if args:common.require(len(args)==1 and common.sha(Path(args[0]))==BASE,'fixture hotfix archive digest')
    print(f'PASS: {len(names)} validated payloads; 435 byte-identical final fixture hotfix files; 424 first hotfix files; 410 original v0.8.5 files')
if __name__=='__main__':verify(sys.argv[1:])
