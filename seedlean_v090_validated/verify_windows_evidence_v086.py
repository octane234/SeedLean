"""Pinned Windows v0.8.6 receipt and benchmark consistency, not attestation."""
from pathlib import Path
import json,math
import rigidity_audit as audit
import verify_windows_evidence_v085 as prior
import verify_rigidity_benchmark086 as bench
import seedlean_refine as r
H=Path(__file__).resolve().parent
RECEIPT='windows_rigidity_v086.json'
RECEIPT_SHA='17dcfcc5fd2676eafb2e32ca50dc606a8a22f0e5d8bcfdcdb79e64af27c95896'
SOURCE_SHA='85736836b414fabb50ad70910560f80df8b994b6e71a30a0c8c1d1a29050c65c'
SOURCE_BYTES=1060244
MODULE_SHA='e3b7ae4af2f4140cdcb8d47200efcbb4d0cd5ae7be7e345dacdc1ae65532b397'
LEAN=prior.LEAN
def receipt_evidence(rec):
    meta,stages=audit.plan()
    r.need(meta['source_sha256']==SOURCE_SHA and meta['source_bytes']==SOURCE_BYTES,'source identity')
    r.need(rec['lean_version']==LEAN and rec['core_olean_sha256']==MODULE_SHA,'reported Lean/core identity')
    out=audit.evidence(rec,meta,stages)
    r.need(out['completed_stages']==51 and out['counts']==dict(baseline_examples=1726,baseline_theorems=202,new_examples=106,new_theorem_candidates=37),'exact counts')
    r.need(out['total_axiom_audits']==239 and out['axiom_free_theorems']==30 and out['sorryAx_dependent_theorems']==0,'axiom audit counts')
    t=rec['total_native_elapsed_s'];r.need(type(t) in (int,float) and math.isfinite(t) and t>0,'elapsed stage sum')
    new=[k for k,v in rec['axioms'].items() if k.startswith('SeedLeanFormal.Rigidity086.') and not v]
    r.need(len(new)==20,'new axiom-free audits')
    return {**out,'receipt_sha256':RECEIPT_SHA,'source_bytes':SOURCE_BYTES,'lean_version_reported':rec['lean_version'],
        'core_olean_sha256_reported':MODULE_SHA,'successful_stage_elapsed_s_reported':t,'new_axiom_free_theorems':len(new),
        'new_axiom_free_names':new,'total_formal_examples':1832,'native_measurements_repeated_here':False}
def verify():
    prior.verify();p=H/RECEIPT;r.need(audit.filehash(p)==RECEIPT_SHA,'pinned receipt bytes')
    native=receipt_evidence(audit.jsonload(p));results={}
    for name,filename,consistency,digest in [
      ('local_benchmark','rigidity_benchmark_v086.json','rigidity_benchmark_consistency_v086.json','ba3412a83e52f66590149961ad26a9d8dad1fa03c7c38ea4a12d1fcd7caf3160'),
      ('windows_benchmark','windows_rigidity_benchmark_v086.json','windows_rigidity_benchmark_consistency_v086.json','e66581fea91322f576a6036c4c21d01c66c846af2dd70f4026416116e779bf52')]:
        r.need(audit.filehash(H/filename)==digest,name+' pinned bytes')
        out=bench.verify(H/filename);r.need(r.canonical(out)==r.canonical(audit.jsonload(H/consistency)),name+' consistency drift');results[name]=out
    return dict(version='0.8.6',native_evidence=native,**results,windows_benchmark_status='ACCEPT_DETERMINISTIC_CONSISTENCY',native_execution_repeated_here=False,external_meaning='UNVERIFIED',python_implementation_soundness='UNPROVEN')
if __name__=='__main__':
    try:print(json.dumps(verify(),sort_keys=True,indent=2))
    except (r.Failure,r.Abstain,ValueError,KeyError,TypeError,AttributeError,OSError) as e:print('NO ACCEPT:',e);raise SystemExit(1)
