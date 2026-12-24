#!/usr/bin/env python3
"""Pinned receipt and local benchmark consistency; not fresh native execution."""
from pathlib import Path
import json,math
import reduction_audit_hotfix084 as h
import reduction_audit as audit
import verify_windows_evidence_v083 as prior
import verify_reduction_benchmark084 as bench
import seedlean_refine as r
H=Path(__file__).resolve().parent
RECEIPT='windows_reduction_v084_hotfix.json'
RECEIPT_SHA='c9e6a30eb893885a9baff5a537f7fcbad13e9d943266511e662d45c9b36c92ae'
SOURCE_SHA='d3573c4eb60ed2237c0477f6ea53deeb8ebb1f2c277d3b248fed535d8531ce30'
SOURCE_BYTES=885919
MODULE_SHA='fd05cc1c45d2e9996d90bee6b493c5a08d72d26871b3e3d5895da88c3e275e73'
LEAN=prior.LEAN

def receipt_evidence(rec):
    meta,stages=h.plan()
    old,old_stages=h.ORIGINAL_PLAN()
    r.need(meta['source_sha256']==SOURCE_SHA and meta['source_bytes']==SOURCE_BYTES,'corrected source identity')
    r.need(meta['stages'][:-1]==old['stages'][:-1] and stages[:-1]==old_stages[:-1],'migrated prefix identity')
    r.need(rec['lean_version']==LEAN,'exact Windows Lean version')
    r.need(rec['core_olean_sha256']==MODULE_SHA,'reported compiled module identity')
    out=audit.evidence(rec,meta,stages)
    r.need(out['completed_stages']==36 and out['counts']==dict(baseline_examples=1431,baseline_theorems=150,new_examples=175,new_theorem_candidates=25),'exact counts')
    r.need(out['total_axiom_audits']==175 and out['axiom_free_theorems']==10 and out['sorryAx_dependent_theorems']==0,'axiom audit counts')
    t=rec['total_native_elapsed_s'];r.need(type(t) in (int,float) and math.isfinite(t) and t>0,'elapsed stage sum')
    new=[k for k,v in rec['axioms'].items() if k.startswith('SeedLeanFormal.Reduction084.') and not v]
    r.need(new==['SeedLeanFormal.Reduction084.raw_step_conversion'],'new axiom-free theorem')
    return {**out,'receipt_sha256':RECEIPT_SHA,'source_bytes':SOURCE_BYTES,
            'lean_version_reported':rec['lean_version'],'core_olean_sha256_reported':MODULE_SHA,
            'successful_stage_elapsed_s_reported':t,'new_axiom_free_theorems':len(new),
            'new_axiom_free_names':new,'total_formal_examples':1606,
            'unchanged_prefix_stages':35,'native_measurements_repeated_here':False}

def verify():
    prior.verify()
    p=H/RECEIPT;r.need(audit.filehash(p)==RECEIPT_SHA,'pinned receipt bytes')
    native=receipt_evidence(audit.jsonload(p))
    measured=bench.verify(H/'reduction_benchmark_v084.json')
    r.need(r.canonical(measured)==r.canonical(audit.jsonload(H/'reduction_benchmark_consistency_v084.json')),'local benchmark consistency drift')
    return dict(version='0.8.4',native_evidence=native,local_benchmark=measured,
                windows_benchmark_status='NOT_SUPPLIED',native_execution_repeated_here=False,
                external_meaning='UNVERIFIED',python_implementation_soundness='UNPROVEN')
if __name__=='__main__':
    try:print(json.dumps(verify(),sort_keys=True,indent=2))
    except (r.Failure,r.Abstain,ValueError,KeyError,TypeError,AttributeError,OSError) as e:
        print('NO ACCEPT:',e);raise SystemExit(1)
