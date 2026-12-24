"""Check additive preservation of all first-hotfix payloads."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v087_hotfix as previous
H=Path(__file__).resolve().parent
BASE='b1d2f79f47fcca7c4a542d92980f632b166e3a0fce4bcec3fad4796184b50a0c'
def verify(args):
    previous.verify([])
    f=json.loads((H/'frozen_v087_refl_hotfix.json').read_bytes());prev=f['previous_files_sha256']
    c.require(f['previous_zip_sha256']==BASE and len(prev)==515,'first hotfix identity')
    names=set()
    for row in (H/'SHA256SUMS_v087_refl_hotfix.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n);c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(prev)<=names,'prior coverage')
    for n,h in prev.items():c.safe(n);c.require(c.sha(H/n)==h,'prior hotfix drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'first hotfix zip')
    print(f'PASS: {len(names)} refl hotfix payloads; 515 byte-identical first hotfix files')
if __name__=='__main__':verify(sys.argv[1:])
