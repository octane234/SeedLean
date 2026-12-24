"""Verify original release and byte preservation of all rejected-candidate files."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v089 as previous
H=Path(__file__).resolve().parent
BASE='9928b85828e97e14c7d45fa42203351eff6b33fc0244037e5f900cf83bd85a5c'
def verify(args):
    previous.verify([])
    f=json.loads((H/'frozen_v089_lift_hotfix.json').read_bytes());old=f['base_files_sha256']
    c.require(f['base_zip_sha256']==BASE and len(old)==610,'original candidate identity')
    names=set()
    for row in (H/'SHA256SUMS_v089_lift_hotfix.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n);c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(old)<=names,'base coverage')
    for n,h in old.items():c.safe(n);c.require(c.sha(H/n)==h,'original release byte drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'base archive')
    print(f'PASS: {len(names)} lift-hotfix payloads; 610 byte-identical original v0.8.9 members')
if __name__=='__main__':verify(sys.argv[1:])
