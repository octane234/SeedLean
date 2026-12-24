"""Deterministic source-only replay; explicitly does not execute Lean."""
import json
from pathlib import Path
import seedlean_direct as x
from reference_direct import compare
from reference_interop import Oracle
HERE=Path(__file__).resolve().parent

def replay():
    parent=(HERE/'arithmetic.sld').read_bytes(); rows=[]
    for targets in ([],['add_comm'],['family_succ'],['add_comm','mul_one']):
        for layout in ('raw','shared'):
            k,selected,src,receipt,m=x.prepare(parent,targets,layout)
            rows.append({'layout':layout,'targets':targets,'selected_sha256':x.sha(selected),'source_sha256':x.sha(src),'receipt_payload_sha256':x.sha(x.receipt_payload(receipt)),'declarations':len(k.env),'theorems':m['theorems'],'fingerprints':m['fingerprints'],'oracle_units':Oracle().check_entries(list(k.env.items())),'reference_dictionary_nodes':compare(src,selected) if layout=='shared' else None,'native_kernel':'UNVERIFIED'})
    return {'version':x.VERSION,'native_kernel':'UNVERIFIED','rows':rows}
if __name__=='__main__': print(json.dumps(replay(),indent=2,sort_keys=True))
