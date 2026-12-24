"""Deterministic replay: exact artifacts and independent kernel algorithm agreement."""
import json
from pathlib import Path
import seedlean as s, seedlean_dag as d, seedlean_interop as b, reference_dag as rd, reference_interop as r
HERE=Path(__file__).resolve().parent

def fixture(raw):
    k,nd,src,rec=b.prepare(raw); imported=b.Reader(True).parse(nd); ref=rd.read_fixture(raw)
    assert list(k.env.items())==ref==list(imported.env.items())
    return {'declarations':len(ref),'theorems':len(b.fingerprints(k)),'dag_sha256':b.sha(raw),'ndjson_sha256':b.sha(nd),'lean_sha256':b.sha(src),'receipt_payload_sha256':b.sha(b.receipt_payload(rec)),'fingerprints':b.fingerprints(k),'kernel_units':k.total_steps,'oracle_units':r.Oracle().check_entries(ref),'native_lean':'UNVERIFIED'}

def main():
    data={n:fixture((HERE/(n+'.sld')).read_bytes()) for n in ('demo','arithmetic','add_comm')}
    k=d.load(HERE/'arithmetic.sld'); targets={}
    for n,h in b.fingerprints(k).items():
        raw,_=d.pack(k,[n]); a=fixture(raw); assert a['fingerprints'][n]==h; targets[n]={'fingerprint':h,'dag_sha256':a['dag_sha256'],'ndjson_sha256':a['ndjson_sha256'],'oracle_units':a['oracle_units']}
    print(json.dumps({'fixtures':data,'individual_targets':targets,'native_lean':'UNVERIFIED'},indent=2,sort_keys=True))
if __name__=='__main__': main()
