"""Deterministic replay of all v0.7 executable checks; no native claims."""
import json
from pathlib import Path
import formal_audit as f
HERE=Path(__file__).resolve().parent
x=f.audit(); data=f.fixture_source()
assert x==json.loads((HERE/'formal_audit_results.json').read_bytes())
assert data==(HERE/'FormalAudit.lean').read_bytes()
print(json.dumps({'audit_sha256':f.sha(json.dumps(x,sort_keys=True,separators=(',',':')).encode()),'generated_source_sha256':f.sha(data),'universal_lean_proofs':'UNVERIFIED','python_implementation_soundness':'UNPROVEN'},sort_keys=True))
