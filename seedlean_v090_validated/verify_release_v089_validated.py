"""Check every option-hotfix archive member and new validated payload."""
import json,sys
from pathlib import Path
import verify_release_v083 as c
import verify_release_v089_option_hotfix as previous
H=Path(__file__).resolve().parent
BASE='fbf0bbfa1edf5190671036620dc7fc387fc27a00ef181c8ec997bd44e835bb22'
def verify(args):
    previous.verify([])
    f=json.loads((H/'frozen_v089_validated.json').read_bytes());old=f['base_files_sha256']
    c.require(f['base_zip_sha256']==BASE and len(old)==636,'option hotfix identity')
    names=set()
    for row in (H/'SHA256SUMS_v089_validated.txt').read_text(encoding='utf8').splitlines():
        h,n=row.split('  ',1);c.safe(n);c.require(n not in names and c.sha(H/n)==h,'payload '+n);names.add(n)
    c.require(set(old)<=names,'base coverage')
    for n,h in old.items():c.safe(n);c.require(c.sha(H/n)==h,'option hotfix drift '+n)
    if args:c.require(len(args)==1 and c.sha(Path(args[0]))==BASE,'base archive')
    print(f'PASS: {len(names)} validated payloads; 636 byte-identical option-hotfix members')
if __name__=='__main__':verify(sys.argv[1:])
