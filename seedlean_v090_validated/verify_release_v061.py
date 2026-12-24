"""Verify release bytes and optional prior ZIP archives; not proof validity."""
import hashlib,json,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((HERE/'frozen_v061.json').read_bytes()); rows=(HERE/'SHA256SUMS_v061.txt').read_text().splitlines()
for row in rows:
    h,n=row.split('  ',1)
    if digest(HERE/n)!=h: raise SystemExit('FAIL payload: '+n)
for n,h in f['inherited_v06_files_sha256'].items():
    if digest(HERE/n)!=h: raise SystemExit('FAIL inherited: '+n)
for folder in sys.argv[1:]:
    for n,h in f['archive_sha256'].items():
        if digest(Path(folder)/n)!=h: raise SystemExit('FAIL archive: '+n)
print(f'PASS: {len(rows)} release payloads; {len(f["inherited_v06_files_sha256"])} frozen inherited files')
