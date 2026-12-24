"""Pinned reported Windows v0.8.7 native receipt and benchmark consistency."""
from pathlib import Path
import json,math
import parallel_audit as base
import parallel_audit_refl_hotfix087 as audit
import verify_windows_evidence_v086 as prior
import verify_parallel_benchmark087 as bench
import seedlean_refine as r
H=Path(__file__).resolve().parent
RECEIPT='windows_parallel_v087_refl.json'
RECEIPT_SHA='7bb94294a0f1b65f4d3496535ba004cb10b88650f7d7813208b6b35a0195fb20'
SOURCE_SHA='cdaad176670092e5e92d7a8334dca4181edadf519648cd60493b49b265fdbff1'
SOURCE_BYTES=1118305
MODULE_SHA='baad8e3c4586ab0362a4a5666a3dde3c90e852db53beb6341576d7a489f65d4a'
LEAN=prior.LEAN
def receipt_evidence(rec):
    m,st=audit.plan()
    r.need(m['source_sha256']==SOURCE_SHA and m['source_bytes']==SOURCE_BYTES,'source identity')
    r.need(rec['lean_version']==LEAN and rec['core_olean_sha256']==MODULE_SHA,'reported Lean/core identity')
    out=base.evidence(rec,m,st)
    r.need(out['completed_stages']==60 and out['counts']==dict(baseline_examples=1832,baseline_theorems=239,new_examples=136,new_theorem_candidates=50),'exact counts')
    r.need(out['total_axiom_audits']==289 and out['axiom_free_theorems']==58 and out['sorryAx_dependent_theorems']==0,'axiom audit counts')
    t=rec['total_native_elapsed_s'];r.need(type(t) in (int,float) and math.isfinite(t) and t>0,'elapsed stage sum')
    new=[k for k,v in rec['axioms'].items() if k.startswith('SeedLeanFormal.Parallel087.') and not v]
    r.need(len(new)==28,'new axiom-free audits')
    return {**out,'receipt_sha256':RECEIPT_SHA,'source_bytes':SOURCE_BYTES,'lean_version_reported':rec['lean_version'],
        'core_olean_sha256_reported':MODULE_SHA,'successful_stage_elapsed_s_reported':t,'new_axiom_free_theorems':len(new),
        'new_axiom_free_names':new,'total_formal_examples':1968,'native_measurements_repeated_here':False}
def verify():
    prior.verify();p=H/RECEIPT;r.need(base.filehash(p)==RECEIPT_SHA,'pinned receipt bytes')
    native=receipt_evidence(base.jsonload(p));results={}
    for name,filename,consistency,digest in [
      ('local_benchmark','parallel_benchmark_v087.json','parallel_benchmark_consistency_v087.json','daeba2e134df08fb23096a4d721263e56942b3d82438c39301da4efc0f7c2fe0'),
      ('windows_benchmark','windows_parallel_benchmark_v087.json','windows_parallel_benchmark_consistency_v087.json','3ac9e4699da58a57fe620fbfd8993cc75fc8a22726bcb5eb5b45103e8cfd74a7')]:
        r.need(base.filehash(H/filename)==digest,name+' pinned bytes')
        out=bench.verify(H/filename);r.need(r.canonical(out)==r.canonical(base.jsonload(H/consistency)),name+' consistency drift');results[name]=out
    return dict(version='0.8.7',native_evidence=native,**results,windows_benchmark_status='ACCEPT_DETERMINISTIC_CONSISTENCY',native_execution_repeated_here=False,external_meaning='UNVERIFIED',python_implementation_soundness='UNPROVEN')
if __name__=='__main__':
    try:print(json.dumps(verify(),sort_keys=True,indent=2))
    except (r.Failure,r.Abstain,ValueError,KeyError,TypeError,AttributeError,OSError) as e:print('NO ACCEPT:',e);raise SystemExit(1)
