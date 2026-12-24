"""Check byte preservation of every member of the rejected candidate."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v088 as previous
H=Path(__file__).resolve().parent
BASE='c01686d5ab6972e92e0aa3facca2e5b7772e9590fedc7160b7b7db0cc78a344a'
def verify(args):
    previous.verify([])
    f=json.loads((H/'frozen_v088_namespace_hotfix.json').read_bytes());old=f['base_files_sha256']
    c.require(f['base_zip_sha256']==BASE and len(old)==559,'original candidate identity')
    names=set()
    for row in (H/'SHA256SUMS_v088_namespace_hotfix.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n);c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(old)<=names,'base coverage')
    for n,h in old.items():c.safe(n);c.require(c.sha(H/n)==h,'base byte drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'base archive')
    print(f'PASS: {len(names)} namespace-hotfix payloads; 559 byte-identical v0.8.8 candidate files')
if __name__=='__main__':verify(sys.argv[1:])
