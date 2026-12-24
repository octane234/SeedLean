"""Verify this release and frozen v0.5 archive contents; optional earlier ZIP directory."""
import hashlib,json,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((HERE/'frozen_v051.json').read_bytes()); rows=(HERE/'SHA256SUMS_v051.txt').read_text().splitlines()
for row in rows:
    h,n=row.split('  ',1)
    if digest(HERE/n)!=h: raise SystemExit('FAIL payload: '+n)
for n,h in f['inherited_v05_files_sha256'].items():
    if digest(HERE/n)!=h: raise SystemExit('FAIL frozen: '+n)
for folder in sys.argv[1:]:
    for n,h in f['archive_sha256'].items():
        if digest(Path(folder)/n)!=h: raise SystemExit('FAIL archive: '+n)
print(f'PASS: {len(rows)} release payloads; {len(f["inherited_v05_files_sha256"])} frozen inherited files')
