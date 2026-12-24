"""Verify both prior candidates and all original lift-hotfix files."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v089_lift_hotfix as previous
H=Path(__file__).resolve().parent
BASE='7e473cc60de27aa225be4dfb01e6c2c104663cf8efbb2fcdd00be9fd12e08b16'
def verify(args):
    previous.verify([])
    f=json.loads((H/'frozen_v089_option_hotfix.json').read_bytes());old=f['base_files_sha256']
    c.require(f['base_zip_sha256']==BASE and len(old)==623,'lift hotfix identity')
    names=set()
    for row in (H/'SHA256SUMS_v089_option_hotfix.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n);c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(old)<=names,'base coverage')
    for n,h in old.items():c.safe(n);c.require(c.sha(H/n)==h,'lift hotfix drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'base archive')
    print(f'PASS: {len(names)} option-hotfix payloads; 623 byte-identical lift-hotfix members')
if __name__=='__main__':verify(sys.argv[1:])
