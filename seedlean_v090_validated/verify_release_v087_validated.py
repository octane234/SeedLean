"""Preserve the exact second hotfix, and verify all validated payloads."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v087_refl_hotfix as old
H=Path(__file__).resolve().parent
BASE='263d500f632524440d6608242b0b138e33a4b85c8498674d7f09ae8f25a36276'
def verify(args):
    old.verify([])
    f=json.loads((H/'frozen_v087_validated.json').read_bytes());prev=f['candidate_files_sha256']
    c.require(f['base_zip_sha256']==BASE and len(prev)==528,'candidate identity')
    names=set()
    for row in (H/'SHA256SUMS_v087_validated.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n);c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(prev)<=names,'candidate coverage')
    for n,h in prev.items():c.safe(n);c.require(c.sha(H/n)==h,'candidate byte drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'candidate archive')
    print(f'PASS: {len(names)} validated payloads, 528 byte-identical second hotfix files')
if __name__=='__main__':verify(sys.argv[1:])
