"""Preserve the exact candidate and verify all validated payloads."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v086 as old
H=Path(__file__).resolve().parent
BASE='5e6785988ad8e7a1f3b2cc15e9e7209bcadffea5ff13061f33c3c3c140e91bf1'
def verify(args):
    old.verify([])
    f=json.loads((H/'frozen_v086_validated.json').read_bytes());prev=f['candidate_files_sha256']
    c.require(f['base_zip_sha256']==BASE and len(prev)==467,'candidate identity')
    names=set()
    for row in (H/'SHA256SUMS_v086_validated.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n);c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(prev)<=names,'candidate coverage')
    for n,h in prev.items():c.safe(n);c.require(c.sha(H/n)==h,'candidate byte drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'candidate archive')
    print(f'PASS: {len(names)} validated payloads, 467 byte-identical v0.8.6 candidate files')
if __name__=='__main__':verify(sys.argv[1:])
