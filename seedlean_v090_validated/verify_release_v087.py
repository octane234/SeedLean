"""Verify exact validated predecessor and additive candidate payloads."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v086_validated as old
H=Path(__file__).resolve().parent
BASE='3bd70bfaa0b1cad9ab57ce2c1f5e0bb2243e93c8d189646aa38623b502785924'
def verify(args):
    old.verify([])
    f=json.loads((H/'frozen_v087.json').read_bytes());prev=f['v086_validated_files_sha256']
    c.require(f['base_zip_sha256']==BASE and len(prev)==478,'predecessor identity')
    names=set()
    for row in (H/'SHA256SUMS_v087.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n);c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(prev)<=names,'predecessor coverage')
    for n,h in prev.items():c.safe(n);c.require(c.sha(H/n)==h,'predecessor byte drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'predecessor archive')
    print(f'PASS: {len(names)} v0.8.7 payloads, 478 byte-identical validated v0.8.6 files')
if __name__=='__main__':verify(sys.argv[1:])
