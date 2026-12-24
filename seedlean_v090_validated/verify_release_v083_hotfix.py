"""Verify all exact candidate files and new hotfix payloads. Not authenticity."""
import json,sys
from pathlib import Path
import verify_release_v083 as old
H=Path(__file__).resolve().parent
BASE='ddb5a15a0c31535ba4daa175073a87d85eb502b615878a5badd810cbe7d8a8fa'
def verify(args):
    old.verify([])
    frozen=json.loads((H/'frozen_v083_hotfix.json').read_bytes())
    originals=frozen['original_files_sha256']
    old.require(frozen['original_zip_sha256']==BASE and len(originals)==316,'original identity')
    names=set()
    for row in (H/'SHA256SUMS_v083_hotfix.txt').read_text(encoding='utf8').splitlines():
        digest,n=row.split('  ',1);old.safe(n)
        old.require(n not in names and old.sha(H/n)==digest,'payload '+n);names.add(n)
    old.require(set(originals)<=names,'original coverage')
    for n,d in originals.items():
        old.safe(n);old.require(old.sha(H/n)==d,'original byte drift '+n)
    if args:old.require(len(args)==1 and old.sha(Path(args[0]))==BASE,'original archive digest')
    print(f'PASS: {len(names)} hotfix payloads; 316 byte-identical original v0.8.3 candidate files')
if __name__=='__main__':verify(sys.argv[1:])
