"""Validate additive v0.8.5 manifest and exact predecessor lineage."""
import json,sys
from pathlib import Path
import verify_release_v083 as common
import verify_release_v084_validated as prior
H=Path(__file__).resolve().parent
BASE='81c699e2ffa9075fa97832a5d109cd51f24452a2099e971eba743b1c3ad93d20'
def verify(args):
    prior.verify([])
    f=json.loads((H/'frozen_v085.json').read_bytes());originals=f['validated_v084_files_sha256']
    common.require(f['validated_v084_zip_sha256']==BASE and len(originals)==387,'validated predecessor identity')
    names=set()
    for row in (H/'SHA256SUMS_v085.txt').read_text(encoding='utf8').splitlines():
        digest,n=row.split('  ',1);common.safe(n)
        common.require(n not in names and common.sha(H/n)==digest,'payload '+n);names.add(n)
    common.require(set(originals)<=names,'validated predecessor coverage')
    for n,d in originals.items():
        common.safe(n);common.require(common.sha(H/n)==d,'predecessor byte drift '+n)
    if args:common.require(len(args)==1 and common.sha(Path(args[0]))==BASE,'validated predecessor archive digest')
    print(f'PASS: {len(names)} v0.8.5 payloads; 387 byte-identical validated v0.8.4 files')
if __name__=='__main__':verify(sys.argv[1:])
