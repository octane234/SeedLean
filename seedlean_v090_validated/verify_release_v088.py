"""Preserve every validated v0.8.7 archive member byte-for-byte."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v087_validated as prev
H=Path(__file__).resolve().parent
BASE='16408e0491e0b933de5261bb3ffda8dacb60ccd4167a9ecb8426cabd10f8b9d3'
def verify(args):
    prev.verify([])
    f=json.loads((H/'frozen_v088.json').read_bytes());old=f['base_files_sha256']
    c.require(f['base_zip_sha256']==BASE and len(old)==536,'base identity')
    names=set()
    for row in (H/'SHA256SUMS_v088.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n);c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(old)<=names,'base coverage')
    for n,h in old.items():c.safe(n);c.require(c.sha(H/n)==h,'base byte drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'base archive')
    print(f'PASS: {len(names)} v0.8.8 payloads; 536 byte-identical validated v0.8.7 files')
if __name__=='__main__':verify(sys.argv[1:])
