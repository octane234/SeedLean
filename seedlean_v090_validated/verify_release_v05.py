"""Verify frozen prior payloads and the v0.5 manifest; optional prior ZIP directory."""
import hashlib,json,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
def h(p): return hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((HERE/'frozen_v05.json').read_text())
rows=(HERE/'SHA256SUMS_v05.txt').read_text().splitlines()
for row in rows:
    expected,name=row.split('  ',1)
    if h(HERE/name)!=expected: raise SystemExit('FAIL: '+name)
for n,expected in f['inherited_v041_files_sha256'].items():
    if h(HERE/n)!=expected: raise SystemExit('FAIL frozen: '+n)
for folder in sys.argv[1:]:
    for n,expected in f['archive_sha256'].items():
        if h(Path(folder)/n)!=expected: raise SystemExit('FAIL archive: '+n)
print(f'PASS: {len(rows)} release payloads; {len(f["inherited_v041_files_sha256"])} frozen inherited files')
