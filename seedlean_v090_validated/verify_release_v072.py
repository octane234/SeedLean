"""Verify v0.7.2 payloads, inherited files, and optional old archive folder(s)."""
import hashlib,json,sys
from pathlib import Path
H=Path(__file__).resolve().parent
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((H/'frozen_v072.json').read_bytes()); rows=(H/'SHA256SUMS_v072.txt').read_text().splitlines()
for row in rows:
    h,n=row.split('  ',1)
    if digest(H/n)!=h: raise SystemExit('FAIL payload: '+n)
for n,h in f['inherited_v071_files_sha256'].items():
    if digest(H/n)!=h: raise SystemExit('FAIL inherited: '+n)
for folder in sys.argv[1:]:
    for n,h in f['archive_sha256'].items():
        if digest(Path(folder)/n)!=h: raise SystemExit('FAIL archive: '+n)
print(f'PASS: {len(rows)} release payloads; {len(f["inherited_v071_files_sha256"])} frozen inherited files')
