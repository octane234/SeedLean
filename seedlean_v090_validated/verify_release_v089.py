"""Cumulative byte integrity, not authenticity or native proof acceptance."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v088_validated as old
H=Path(__file__).resolve().parent
BASE='9ae231f02206785cdc87b9d91970974e811880a38e24a02f8a7f86df177bcd8d'
def verify(args):
    old.verify([])
    f=json.loads((H/'frozen_v089.json').read_bytes());prev=f['base_files_sha256']
    c.require(f['base_zip_sha256']==BASE and len(prev)==581,'base identity')
    names=set()
    for row in (H/'SHA256SUMS_v089.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n);c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(prev)<=names,'base coverage')
    for n,h in prev.items():c.safe(n);c.require(c.sha(H/n)==h,'base byte drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'baseline archive')
    print(f'PASS: {len(names)} v0.8.9 payloads; 581 byte-identical validated v0.8.8 members')
if __name__=='__main__':verify(sys.argv[1:])
