"""Check the exact reported Windows receipt against the frozen v0.9.0 plan.
No native replay or cryptographic attestation is claimed here."""
import json,math
from pathlib import Path
import canonical_audit as audit
import iota_audit as old
import seedlean_refine as r
import verify_canonical_benchmark090 as bench
H=Path(__file__).resolve().parent
RECEIPT='windows_canonical_v090.json'
RECEIPT_SHA='af5bdeac82f32057bd71492cffad43d00e1050015fa434b5f830b1a539a11487'
SOURCE_SHA='417e8f4daaaa4f1c9f38d93c1e29d2470f3d9ee961a358fa31d6be2d0a8b7767'
MODULE_SHA='a92b78fe00a9ccdcac2f78cbb83dcd290518e00327885bde164b47ed2fcb95d1'
LEAN=audit.prior.LEAN

def verify():
    audit.prior.verify()
    p=H/RECEIPT
    r.need(old.filehash(p)==RECEIPT_SHA and p.stat().st_size==27812,'pinned Windows receipt')
    rec=old.jsonload(p);m,st=audit.verify_plan()
    r.need(m['specification_sha256']==SOURCE_SHA and rec['canonical_core_sha256']==MODULE_SHA,'source/core identity')
    r.need(rec['lean_version']==LEAN,'Lean version')
    out=audit.evidence(rec,m,st)
    r.need(out['completed_new_stages']==11 and out['historical_stages']==80 and out['total_axiom_audits']==380 and out['total_formal_examples']==2371,'exact audit totals')
    r.need(out['axiom_free_theorems']==80 and out['new_axiom_free_theorems']==5 and out['sorryAx_dependent_theorems']==0,'axiom totals')
    t=rec['total_native_elapsed_s'];r.need(type(t) in (int,float) and math.isfinite(t) and t>0,'native elapsed')
    local=H/'canonical_benchmark_v090.json'
    r.need(old.filehash(local)=='326cf3a4d9b1d11cbb947914b0a936bb94bde7686bb5f4008210baa7fe2fe657','local benchmark bytes')
    b=bench.verify(local)
    r.need(r.canonical(b)==r.canonical(old.jsonload(H/'canonical_benchmark_consistency_v090.json')),'local benchmark consistency')
    return dict(version='0.9.0',native_evidence={**out,'receipt_sha256':RECEIPT_SHA,'receipt_bytes':p.stat().st_size,
      'canonical_core_sha256_reported':MODULE_SHA,'lean_version_reported':rec['lean_version'],
      'successful_new_stage_elapsed_s_reported':t,'native_measurements_repeated_here':False},
      local_benchmark=b,windows_benchmark_status='NOT_SUPPLIED',native_execution_repeated_here=False,
      general_normalization='UNPROVEN',strong_normalization='UNPROVEN',full_calculus_canonicity='UNPROVEN',
      python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')
if __name__=='__main__':
    try:print(json.dumps(verify(),sort_keys=True,indent=2))
    except (r.Failure,r.Abstain,ValueError,KeyError,TypeError,AttributeError,OSError) as e:
        print('REJECT:',e);raise SystemExit(1)
