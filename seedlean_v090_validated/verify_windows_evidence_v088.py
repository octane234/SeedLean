"""Verify pinned reported native receipt, prior probe transcript, and local benchmark."""
from pathlib import Path
import json,math
import iota_audit as base
import iota_audit_namespace_hotfix088 as audit
import verify_windows_evidence_v087 as prior
import verify_iota_benchmark088 as bench
import seedlean_refine as r
H=Path(__file__).resolve().parent
RECEIPT='windows_iota_v088_namespace.json'
RECEIPT_SHA='363f0c94b0473762e72b9cef6027e213c3be8fef608fe3e4e58eae7f1dea8cff'
SOURCE_SHA='cee4200b4d1655602a12c876e83dbb809ece2997fd54d66eee161747004ade67'
SOURCE_BYTES=1234716
MODULE_SHA='afd2f271718ad718497f987eecf46c9f33ab92d2c2d62430b44decb2fb3c4d75'
LEAN=prior.LEAN
PROBE='iota_namespace_probe.txt'
PROBE_SHA='1d07136a0e054fb86f774b6564e02adda01f0783f5e15278391ed665eb805152'
def receipt_evidence(rec):
    m,st=audit.plan()
    r.need(m['source_sha256']==SOURCE_SHA and m['source_bytes']==SOURCE_BYTES,'source identity')
    r.need(rec['lean_version']==LEAN and rec['core_olean_sha256']==MODULE_SHA,'reported Lean/core identity')
    out=base.evidence(rec,m,st)
    r.need(out['completed_stages']==71 and out['counts']==dict(baseline_examples=1968,baseline_theorems=289,new_examples=175,new_theorem_candidates=35),'exact counts')
    r.need(out['total_axiom_audits']==324 and out['axiom_free_theorems']==75 and out['sorryAx_dependent_theorems']==0,'axiom audit counts')
    t=rec['total_native_elapsed_s'];r.need(type(t) in (int,float) and math.isfinite(t) and t>0,'elapsed stage sum')
    new=[k for k,v in rec['axioms'].items() if k.startswith('SeedLeanFormal.Iota088.') and not v]
    r.need(len(new)==17,'new axiom-free audits')
    return {**out,'receipt_sha256':RECEIPT_SHA,'source_bytes':SOURCE_BYTES,'lean_version_reported':rec['lean_version'],
        'core_olean_sha256_reported':MODULE_SHA,'successful_stage_elapsed_s_reported':t,'new_axiom_free_theorems':len(new),
        'new_axiom_free_names':new,'total_formal_examples':2143,'native_measurements_repeated_here':False}
def verify_probe(rec):
    p=H/PROBE;r.need(base.filehash(p)==PROBE_SHA,'probe identity')
    b=p.read_bytes();s=b.decode('utf-16') if b.startswith((b'\xff\xfe',b'\xfe\xff')) else b.decode('utf-8-sig')
    _,exp=audit.probe_source()
    ax=base.parse_log(0,s.encode(),b'',exp)
    summary=json.loads(s[s.rfind('\n{'):])
    r.need(summary==dict(proof_probe='ACCEPT',new_audits=35,new_examples=175,native_iota_specification='UNVERIFIED',final_receipt_written=False),'probe summary')
    r.need(len(ax)==35 and all(rec['axioms'][n]==v for n,v in ax.items()),'probe audit match')
    return dict(transcript_consistency='ACCEPT',transcript_sha256=PROBE_SHA,new_audits=35,new_examples=175,axiom_free_theorems=17,receipt_written_by_probe=False,native_execution_repeated_here=False)
def verify():
    prior.verify();p=H/RECEIPT;r.need(base.filehash(p)==RECEIPT_SHA,'pinned receipt bytes')
    rec=base.jsonload(p);native=receipt_evidence(rec);probe=verify_probe(rec)
    file='iota_benchmark_v088.json';r.need(base.filehash(H/file)=='90bd48a1303e5cc84c8c343835cd17a09bbac977a6872b776c5ce573e159afa4','local benchmark identity')
    b=bench.verify(H/file);r.need(r.canonical(b)==r.canonical(base.jsonload(H/'iota_benchmark_consistency_v088.json')),'benchmark drift')
    return dict(version='0.8.8',native_evidence=native,probe_evidence=probe,local_benchmark=b,windows_benchmark_status='NOT_SUPPLIED',native_execution_repeated_here=False,external_meaning='UNVERIFIED',python_implementation_soundness='UNPROVEN')
if __name__=='__main__':
    try:print(json.dumps(verify(),sort_keys=True,indent=2))
    except (r.Failure,r.Abstain,ValueError,KeyError,TypeError,AttributeError,OSError) as e:print('NO ACCEPT:',e);raise SystemExit(1)
