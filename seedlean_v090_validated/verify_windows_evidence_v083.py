#!/usr/bin/env python3
"""Pinned Windows receipt and benchmark consistency, NOT fresh native execution."""
from pathlib import Path
import json,math
import binder_audit_hotfix as audit
import verify_binder_evidence_hotfix083 as bench
import verify_windows_evidence_v082 as prior
import seedlean_refine as r
H=Path(__file__).resolve().parent
RECEIPT='windows_binder_v083_hotfix.json'
RECEIPT_SHA='f82534c719048b3afc98e2643c235e8783f0d623641a54ccea3eb47ddcb05ce0'
SOURCE_SHA='71b6b28774b63519f1403e6d73d39c82852f3549a4285f9021a0e5f5eaca3286'
SOURCE_BYTES=681523
CORE_OLEAN_SHA='a97b22b06795005c9fe2b99debd5550fc6a0a84def950b17489e01c1dbc6def8'
LEAN=prior.LEAN

def receipt_evidence(rec):
    meta,stages=audit.plan()
    r.need(meta['source_sha256']==SOURCE_SHA and meta['source_bytes']==SOURCE_BYTES,'corrected source identity')
    r.need(rec['lean_version']==LEAN,'exact Windows Lean version')
    r.need(rec['core_olean_sha256']==CORE_OLEAN_SHA,'reported core module identity')
    out=audit.evidence(rec,meta,stages)
    r.need(out['completed_stages']==25 and out['counts']==dict(baseline_examples=907,baseline_theorems=115,new_examples=524,new_theorem_candidates=35),'exact counts')
    r.need(out['total_axiom_audits']==150 and out['axiom_free_theorems']==9 and out['sorryAx_dependent_theorems']==0,'axiom audit counts')
    elapsed=rec['total_native_elapsed_s']
    r.need(type(elapsed) in (int,float) and math.isfinite(elapsed) and elapsed>0,'elapsed stage sum')
    new=[k for k,v in rec['axioms'].items() if k.startswith('SeedLeanFormal.Binder083.') and not v]
    r.need(len(new)==1,'new axiom-free count')
    return {
                **out,'receipt_sha256':RECEIPT_SHA,'source_bytes':SOURCE_BYTES,
                'lean_version_reported':rec['lean_version'],'core_olean_sha256_reported':CORE_OLEAN_SHA,
                'successful_stage_elapsed_s_reported':elapsed,'new_axiom_free_theorems':len(new),
                'new_axiom_free_names':new,'total_formal_examples':1431,
                'native_measurements_repeated_here':False}

def verify():
    # Historical verification regenerated before evaluating the new receipt.
    prior.verify()
    p=H/RECEIPT
    r.need(audit.filehash(p)==RECEIPT_SHA,'pinned receipt bytes')
    rec=audit.jsonload(p)
    native=receipt_evidence(rec)
    measured=bench.verify()
    r.need(r.canonical(measured)==r.canonical(audit.jsonload(H/'windows_binder_evidence_hotfix083.json')),'benchmark and probe summary drift')
    return dict(version='0.8.3',native_evidence=native,benchmark_evidence=measured['benchmark'],
                original_failed_probe=measured['probe'],native_execution_repeated_here=False,
                external_meaning='UNVERIFIED',python_implementation_soundness='UNPROVEN')
if __name__=='__main__':
    try: print(json.dumps(verify(),sort_keys=True,indent=2))
    except (r.Failure,r.Abstain,ValueError,KeyError,TypeError,AttributeError,OSError) as ex:
        print('NO ACCEPT:',ex);raise SystemExit(1)
