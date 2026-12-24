"""Verify the exact validated v0.8.9 lineage and v0.9.0 payload inventory."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v089_validated as previous
H=Path(__file__).resolve().parent
BASE='41f3b2304a7b7082e04e1895e077efd1db449a2821c0d45d864e7a5f56bad8f0'
def verify(args):
    previous.verify([])
    f=json.loads((H/'frozen_v090.json').read_bytes());old=f['base_files_sha256']
    c.require(f['base_zip_sha256']==BASE and len(old)==646,'validated v0.8.9 identity')
    names=set()
    for row in (H/'SHA256SUMS_v090.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n)
        c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(old)<=names,'base coverage')
    for n,h in old.items():c.safe(n);c.require(c.sha(H/n)==h,'validated v0.8.9 drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'base archive')
    print(f'PASS: {len(names)} v0.9.0 payloads; 646 byte-identical validated v0.8.9 members')
if __name__=='__main__':verify(sys.argv[1:])
