"""Preserve every namespace hotfix member and verify validated payloads."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v088_namespace_hotfix as old
H=Path(__file__).resolve().parent
BASE='7b50ded2ede684a0787411b6acdc6d13f5fa4920180be1e3cd7e7830e0eed017'
def verify(args):
    old.verify([])
    f=json.loads((H/'frozen_v088_validated.json').read_bytes());prev=f['candidate_files_sha256']
    c.require(f['base_zip_sha256']==BASE and len(prev)==572,'candidate identity')
    names=set()
    for row in (H/'SHA256SUMS_v088_validated.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n);c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(prev)<=names,'candidate coverage')
    for n,h in prev.items():c.safe(n);c.require(c.sha(H/n)==h,'candidate byte drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'candidate archive')
    print(f'PASS: {len(names)} validated payloads, 572 byte-identical namespace hotfix files')
if __name__=='__main__':verify(sys.argv[1:])
