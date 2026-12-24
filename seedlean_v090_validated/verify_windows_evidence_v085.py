#!/usr/bin/env python3
"""Pinned Windows native receipt and benchmark consistency; not fresh Lean execution."""
from pathlib import Path
import json,math
import inversion_audit_fixture_hotfix085 as h
import inversion_audit as audit
import verify_windows_evidence_v084 as prior
import verify_inversion_benchmark085 as bench
import seedlean_refine as r
H=Path(__file__).resolve().parent
RECEIPT='windows_inversion_v085_fixture_hotfix.json'
RECEIPT_SHA='dac079b014e54e65bbee69e6dff618f069d4aec72764fb7a17f0f0784d55e333'
SOURCE_SHA='b911ac355c1f755809f7feedf00598f9e3198c8d1d2eab7c358ff4d7c16eabf5'
SOURCE_BYTES=989299
MODULE_SHA='08413b6e55c4458dc26ed91050a7e8dd3d7fceaeff983d28dfd367fecf1ffca0'
LEAN=prior.LEAN

def receipt_evidence(rec):
    meta,stages=h.plan()
    old,old_stages=h.ORIGINAL_PLAN()
    r.need(meta['source_sha256']==SOURCE_SHA and meta['source_bytes']==SOURCE_BYTES,'corrected source identity')
    r.need(meta['stages'][:-1]==old['stages'][:-1] and stages[:-1]==old_stages[:-1],'migrated prefix identity')
    r.need(rec['lean_version']==LEAN,'exact Windows Lean version')
    r.need(rec['core_olean_sha256']==MODULE_SHA,'reported compiled module identity')
    out=audit.evidence(rec,meta,stages)
    r.need(out['completed_stages']==44 and out['counts']==dict(baseline_examples=1606,baseline_theorems=175,new_examples=120,new_theorem_candidates=27),'exact counts')
    r.need(out['total_axiom_audits']==202 and out['axiom_free_theorems']==10 and out['sorryAx_dependent_theorems']==0,'axiom audit counts')
    t=rec['total_native_elapsed_s'];r.need(type(t) in (int,float) and math.isfinite(t) and t>0,'elapsed stage sum')
    new=[k for k,v in rec['axioms'].items() if k.startswith('SeedLeanFormal.Inversion085.') and not v]
    r.need(new==[],'new axiom-free theorems')
    return {**out,'receipt_sha256':RECEIPT_SHA,'source_bytes':SOURCE_BYTES,
            'lean_version_reported':rec['lean_version'],'core_olean_sha256_reported':MODULE_SHA,
            'successful_stage_elapsed_s_reported':t,'new_axiom_free_theorems':len(new),
            'new_axiom_free_names':new,'total_formal_examples':1726,
            'unchanged_prefix_stages':43,'native_measurements_repeated_here':False}

def verify():
    prior.verify()
    p=H/RECEIPT;r.need(audit.filehash(p)==RECEIPT_SHA,'pinned receipt bytes')
    native=receipt_evidence(audit.jsonload(p))
    results={}
    for name,filename,consistency,digest in [
        ('local_benchmark','inversion_benchmark_v085.json','inversion_benchmark_consistency_v085.json','53bb97d76e8b877b6a74e80b3092de5bd72b23dad972d06df4364f22b1291f0e'),
        ('windows_benchmark','windows_inversion_benchmark_v085.json','windows_inversion_benchmark_consistency_v085.json','75770ac318c381aa8590563632c51afa39e5e77d2fe66506c7d52df4ef4216ba')]:
        r.need(audit.filehash(H/filename)==digest,name+' pinned bytes')
        measured=bench.verify(H/filename)
        r.need(r.canonical(measured)==r.canonical(audit.jsonload(H/consistency)),name+' consistency drift')
        results[name]=measured
    return dict(version='0.8.5',native_evidence=native,**results,
                windows_benchmark_status='ACCEPT_DETERMINISTIC_CONSISTENCY',native_execution_repeated_here=False,
                external_meaning='UNVERIFIED',python_implementation_soundness='UNPROVEN')
if __name__=='__main__':
    try:print(json.dumps(verify(),sort_keys=True,indent=2))
    except (r.Failure,r.Abstain,ValueError,KeyError,TypeError,AttributeError,OSError) as e:
        print('NO ACCEPT:',e);raise SystemExit(1)
