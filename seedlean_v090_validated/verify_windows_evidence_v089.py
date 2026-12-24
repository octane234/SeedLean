"""Check the exact reported Windows receipt and the frozen local benchmark.
No native execution or cryptographic attestation is claimed here.
"""
from pathlib import Path
import json,math
import subject_audit_option_hotfix089 as audit
import iota_audit as old
import verify_subject_benchmark089 as bench
import seedlean_refine as r
H=Path(__file__).resolve().parent
RECEIPT='windows_subject_v089_option.json'
RECEIPT_SHA='968068f1cc6b21bbf73242c996053baaf696f1475d7649e384c118d07dd555bb'
SOURCE_SHA='8a03c090754b0e576a6175ffdc7fa5f9ed0e4fe79e7e3bfe3954ecaa38d66e43'
MODULE_SHA='6df9aa99e7d17d307f52644a9165832a0fb1bcce021689b8b44bb77107f98112'
LEAN=audit.base.prior.LEAN
def verify():
    audit.base.prior.verify()
    p=H/RECEIPT
    r.need(old.filehash(p)==RECEIPT_SHA and p.stat().st_size==22067,'pinned Windows receipt')
    rec=old.jsonload(p);m,st=audit.verify_plan()
    r.need(m['specification_sha256']==SOURCE_SHA and rec['subject_core_sha256']==MODULE_SHA,'corrected source/core identity')
    r.need(rec['lean_version']==LEAN,'Lean version')
    out=audit.base.evidence(rec,m,st)
    r.need(out['completed_new_stages']==9 and out['historical_stages']==71 and out['total_axiom_audits']==352 and out['total_formal_examples']==2223,'exact audit totals')
    r.need(out['axiom_free_theorems']==75 and out['new_axiom_free_theorems']==0 and out['sorryAx_dependent_theorems']==0,'axiom totals')
    t=rec['total_native_elapsed_s'];r.need(type(t) in (int,float) and math.isfinite(t) and t>0,'native elapsed')
    local=H/'subject_benchmark_v089.json'
    r.need(old.filehash(local)=='339ca24c91de3dc3d7a53b5b900cb4ebe22af30db654fd0db75c81bd825b0da4','local benchmark bytes')
    b=bench.verify(local)
    r.need(r.canonical(b)==r.canonical(old.jsonload(H/'subject_benchmark_consistency_v089.json')),'local benchmark consistency')
    return dict(version='0.8.9',native_evidence={**out,'receipt_sha256':RECEIPT_SHA,'receipt_bytes':p.stat().st_size,
      'subject_core_sha256_reported':MODULE_SHA,'lean_version_reported':rec['lean_version'],
      'successful_new_stage_elapsed_s_reported':t,'native_measurements_repeated_here':False},
      local_benchmark=b,windows_benchmark_status='NOT_SUPPLIED',native_execution_repeated_here=False,
      python_implementation_soundness='UNPROVEN',normalization='UNPROVEN',external_meaning='UNVERIFIED')
if __name__=='__main__':
    try:print(json.dumps(verify(),sort_keys=True,indent=2))
    except (r.Failure,r.Abstain,ValueError,KeyError,TypeError,AttributeError,OSError) as e:
        print('REJECT:',e);raise SystemExit(1)
