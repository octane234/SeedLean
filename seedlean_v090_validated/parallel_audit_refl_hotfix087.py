"""Additive repair of five Lean 4.36 Steps.refl case binder arities."""
import argparse, copy, json, re, subprocess, sys
from pathlib import Path
import parallel_audit as base
import parallel_audit_hotfix087 as prior
import seedlean_refine as r
H=Path(__file__).resolve().parent
SPEC='ParallelConfluenceAlgebra_v087_refl_corrected.lean'
FULL='SeedLean087_ParallelAudit_refl_corrected.lean'
THEOREMS=('steps_trans','steps_map','strip','steps_diamond','bd_reduces_pi_projection')
need=r.need

def delta(data):
    # Constrain changes to exactly one case label per named theorem.
    # BDConv.refl has a different signature and is intentionally unchanged.
    for name in THEOREMS:
        pattern=rb'(?m)(^theorem '+name.encode()+rb'\b(?:(?!^theorem ).)*?^  \| refl) t( =>)'
        # DOTALL permits newlines; the negative lookahead bounds the theorem.
        data,n=re.subn(pattern,rb'\1\2',data,count=1,flags=re.S)
        need(n==1,'missing refl repair: '+name)
    return data

def plan():
    old,stages=prior.plan()
    need(len(stages)==60 and stages[0]['name']=='BinderCore','previous stage inventory')
    full=delta((H/prior.CORRECTED_FULL).read_bytes())
    need(full==(H/FULL).read_bytes(),'refl corrected full source')
    need(delta((H/prior.CORRECTED_SPEC).read_bytes())==(H/SPEC).read_bytes(),'refl corrected specification')
    core=dict(stages[0],source=delta(stages[0]['source']))
    meta=copy.deepcopy(old)
    meta.update(audit_revision='parallel-1-refl-arity-hotfix-2',source_bytes=len(full),source_sha256=r.sha(full),previous_plan_sha256=r.sha(r.canonical(old)))
    meta['stages'][0].update(source_bytes=len(core['source']),source_sha256=r.sha(core['source']))
    return meta,[core]+stages[1:]

def check():
    m,st=plan();base.prior_evidence.verify()
    return dict(version='0.8.7',audit_revision=m['audit_revision'],counts=m['counts'],source_sha256=m['source_sha256'],source_bytes=m['source_bytes'],stage_count=len(st),unchanged_stage_sources=59,changed_stages=['BinderCore'],changed_case_labels=list(THEOREMS),theorem_statements_changed=0,native_parallel_specification='UNVERIFIED',beta_delta_confluence='NATIVE_PENDING_CLOSED_VALUES',beta_delta_pi_injectivity='NATIVE_PENDING_CLOSED_VALUES',raw_confluence='UNPROVEN',pi_injectivity='UNPROVEN',python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')

def native(exe,timeout,state,receipt):
    saved=base.plan
    try:
        base.plan=plan
        return base.native(exe,timeout,state,receipt)
    finally:base.plan=saved

def probe(exe,timeout,prior_state):
    saved=base.SPEC
    try:
        base.SPEC=SPEC
        return base.proof_probe(exe,timeout,prior_state)
    finally:base.SPEC=saved

def main():
    p=argparse.ArgumentParser(description=__doc__);s=p.add_subparsers(dest='cmd',required=True)
    s.add_parser('check')
    q=s.add_parser('probe');q.add_argument('--lean-exe',default='lean');q.add_argument('--timeout',type=int,default=1800);q.add_argument('--prior-state',type=Path,required=True)
    n=s.add_parser('native');n.add_argument('--lean-exe',default='lean');n.add_argument('--timeout',type=int,default=1800)
    n.add_argument('--state',type=Path,default=Path('windows_parallel_v087_refl_state'));n.add_argument('--receipt',type=Path,default=Path('windows_parallel_v087_refl.json'))
    t=s.add_parser('receipt');t.add_argument('path',type=Path)
    a=p.parse_args()
    try:
        if a.cmd=='check':out=check()
        elif a.cmd=='native':out=native(a.lean_exe,a.timeout,a.state,a.receipt)
        elif a.cmd=='probe':out=probe(a.lean_exe,a.timeout,a.prior_state)
        else:out=base.evidence(base.jsonload(a.path),*plan())
        print(json.dumps(out,sort_keys=True,indent=2));return 0
    except (r.Abstain,subprocess.TimeoutExpired,MemoryError,RecursionError) as ex:
        print('ABSTAIN:',ex,'; native parallel UNVERIFIED');return 2
    except (r.Failure,ValueError,KeyError,TypeError,OSError,AttributeError) as ex:
        print('REJECT:',ex,'; native parallel UNVERIFIED');return 1
if __name__=='__main__':sys.exit(main())
