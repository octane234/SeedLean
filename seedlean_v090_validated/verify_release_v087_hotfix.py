"""Exact original candidate preservation and additive repair integrity."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v087 as old
H=Path(__file__).resolve().parent
BASE='158555725861182f91ee6d99b2fc8d22e1cba97f1bed61a76f68d99b8041107d'
def verify(args):
    old.verify([])
    f=json.loads((H/'frozen_v087_hotfix.json').read_bytes());prev=f['original_files_sha256']
    c.require(f['original_zip_sha256']==BASE and len(prev)==500,'original candidate identity')
    names=set()
    for row in (H/'SHA256SUMS_v087_hotfix.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n);c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(prev)<=names,'original coverage')
    for n,h in prev.items():c.safe(n);c.require(c.sha(H/n)==h,'candidate drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'candidate zip')
    print(f'PASS: {len(names)} hotfix payloads; 500 byte-identical original v0.8.7 candidate files')
if __name__=='__main__':verify(sys.argv[1:])
