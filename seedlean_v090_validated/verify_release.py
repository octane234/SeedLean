"""Check every payload and inherited v0.4 file; optional prior ZIP paths."""
from pathlib import Path
import hashlib,json,sys
HERE=Path(__file__).resolve().parent
def h(p): return hashlib.sha256(p.read_bytes()).hexdigest()
rows=(HERE/'SHA256SUMS.txt').read_text().splitlines()
for row in rows:
    expected,name=row.split('  ',1); assert h(HERE/name)==expected,name
f=json.loads((HERE/'frozen_baselines.json').read_text())
for n,expected in f['inherited_v04_files_sha256'].items(): assert h(HERE/n)==expected,n
for folder in sys.argv[1:]:
    for n,expected in f['archive_sha256'].items(): assert h(Path(folder)/n)==expected,n
print(f'PASS: {len(rows)} release payloads; {len(f["inherited_v04_files_sha256"])} frozen inherited files')
