"""Deterministic semantic replay of the three frozen native-audit scopes."""
import json,tempfile
from pathlib import Path
import seedlean_refine_stream as x,seedlean_refine as r,reference_refine_stream as ref
H=Path(__file__).resolve().parent
baseline=json.loads((H/'refine_replay_results.json').read_bytes()); result={}
for n,cert,t in [('identity','demo.sld',['identity']),('add_comm','arithmetic.sld',['add_comm']),('arithmetic','arithmetic.sld',[])]:
    p=(H/cert).read_bytes(); stream=H/(n+'_refinement.srx'); old=r.decode((H/(n+'_refinement.slr')).read_bytes()); assert ref.decode(stream.read_bytes())==old
    with tempfile.TemporaryDirectory() as td:
        output=Path(td)/'audit.lean'; a=x.source(p,stream,output,t); expected=baseline[n]; assert a['source_sha256']==expected['source_sha256'] and a['source_bytes']==expected['source_bytes']; assert a['audits']==expected['new_axiom_audits']
        v=x.verify(p,stream,t,dual=True); b=expected['result']; assert all(v[k]==b[k] for k in ('fingerprints','rows','replay_work','rules','selected_sha256','kernel_work','oracle_work'))
        result[n]={k:v[k] for k in ('stream_sha256','fingerprints','rows','replay_work','rules','selected_sha256','kernel_work','oracle_work','unique_templates','unique_contexts','unique_terms','premise_cache','syntactic_live_peak')}; result[n].update({'source_sha256':a['source_sha256'],'source_bytes':a['source_bytes'],'axiom_audit_names':a['audits'],'legacy_trace_object_sha256':r.sha(r.canonical(old)),'native_replay_in_this_run':'UNVERIFIED'})
print(json.dumps(result,sort_keys=True,indent=2))
