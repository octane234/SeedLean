"""Check exact v0.9.0 candidate lineage and every validated payload."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v090 as previous
H=Path(__file__).resolve().parent
BASE='20422f26c9fa273bc2ec1a5a838bd9537480823c4ab5711078661eaa0e5d38b9'
def verify(args):
    previous.verify([])
    f=json.loads((H/'frozen_v090_validated.json').read_bytes());old=f['base_files_sha256']
    c.require(f['base_zip_sha256']==BASE and len(old)==668,'candidate identity')
    names=set()
    for row in (H/'SHA256SUMS_v090_validated.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n);c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(old)<=names,'base coverage')
    for n,h in old.items():c.safe(n);c.require(c.sha(H/n)==h,'candidate drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'base archive')
    print(f'PASS: {len(names)} validated payloads; 668 byte-identical v0.9.0 candidate members')
if __name__=='__main__':verify(sys.argv[1:])
