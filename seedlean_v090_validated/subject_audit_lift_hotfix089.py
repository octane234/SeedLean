"""Exact two-binder proof repair; unchanged original audit gate and fixtures."""
import argparse,copy,json,subprocess,sys
from pathlib import Path
import subject_audit as base
import seedlean_refine as r
H=Path(__file__).resolve().parent
SPEC='SubjectReductionAlgebra_v089_lift_corrected.lean'
CORE='SubjectCore_v089_lift_corrected.lean'
FULL='SeedLean089_SubjectAudit_lift_corrected.lean'
PLAN='subject_lift_plan_v089.json'
need=r.need
OLD=b'  | pi a b ia ib => simp only [lift, ia, ib]\n  | lam a b ia ib => simp only [lift, ia, ib]\n'
NEW=b'''  | pi a b ia ib =>
    simp only [lift]
    rw [ia c, Nat.add_assoc d c 1, ib (c + 1)]
  | lam a b ia ib =>
    simp only [lift]
    rw [ia c, Nat.add_assoc d c 1, ib (c + 1)]
'''
ANCHOR=b'#print axioms context_wellformed\n'
def delta(spec):
    need(spec.count(OLD)==1 and spec.count(ANCHOR)==1,'exact failed proof and print anchor')
    # pp.width only changes log presentation, never acceptance rules.
    return spec.replace(OLD,NEW,1).replace(ANCHOR,b'set_option pp.width 240\n'+ANCHOR,1)
def plan():
    previous,st=base.verify_plan()
    spec=(H/base.SPEC).read_bytes();fixed=delta(spec)
    need((H/SPEC).read_bytes()==fixed,'corrected spec identity')
    full=base.combined_source(fixed,list(base.fixtures.groups()))
    need((H/FULL).read_bytes()==full,'combined source identity')
    core=dict(st[0],source=b'import BinderCore\n'+fixed)
    need((H/CORE).read_bytes()==core['source'],'corrected core identity')
    meta=copy.deepcopy(previous)
    meta.update(revision='subject-1-lift-hotfix-1',previous_plan_sha256=r.sha(r.canonical(previous)),
                specification_sha256=r.sha(fixed),specification_bytes=len(fixed),
                combined_source_sha256=r.sha(full))
    meta['stages'][0].update(source_bytes=len(core['source']),source_sha256=r.sha(core['source']))
    return meta,[core]+st[1:]
def verify_plan():
    m,st=plan()
    need(base.old.jsonload(H/PLAN)==m,'frozen hotfix plan drift')
    return m,st
def check():
    m,st=verify_plan();base.prior.verify()
    return dict(version='0.8.9',revision=m['revision'],counts=m['counts'],
                specification_sha256=m['specification_sha256'],changed_source_stages=['SubjectCore'],
                unchanged_fixture_stage_sources=8,theorem_statements_semantically_changed=0,
                native_subject_specification='UNVERIFIED',general_raw_subject_reduction='NATIVE_PENDING_CHECKED_ENV_WF_CONTEXT',
                context_conversion='NATIVE_PENDING',iota_preservation='NATIVE_PENDING',
                multi_step_preservation='NATIVE_PENDING',python_implementation_soundness='UNPROVEN',
                normalization='UNPROVEN',external_meaning='UNVERIFIED')
def native(exe,timeout,state,receipt,prior_state,proof_only=False):
    frozen=verify_plan()
    saved=base.verify_plan
    try:
        base.verify_plan=lambda:frozen
        return base.native(exe,timeout,state,receipt,prior_state,proof_only)
    finally:
        base.verify_plan=saved
def main():
    p=argparse.ArgumentParser(description=__doc__);s=p.add_subparsers(dest='cmd',required=True);s.add_parser('check')
    n=s.add_parser('native');n.add_argument('--lean-exe',default='lean');n.add_argument('--timeout',type=int,default=7200)
    n.add_argument('--prior-state',type=Path,required=True);n.add_argument('--state',type=Path,default=Path('windows_subject_v089_lift_state'))
    n.add_argument('--receipt',type=Path,default=Path('windows_subject_v089_lift.json'));n.add_argument('--proof-only',action='store_true')
    t=s.add_parser('receipt');t.add_argument('path',type=Path)
    a=p.parse_args()
    try:
        if a.cmd=='check':out=check()
        elif a.cmd=='receipt':
            m,st=verify_plan();base.prior.verify();out=base.evidence(base.old.jsonload(a.path),m,st)
        else:out=native(a.lean_exe,a.timeout,a.state,a.receipt,a.prior_state,a.proof_only)
        print(json.dumps(out,sort_keys=True,indent=2));return 0
    except (r.Abstain,subprocess.TimeoutExpired,MemoryError,RecursionError) as ex:print('ABSTAIN:',ex,'; native subject UNVERIFIED');return 2
    except (r.Failure,ValueError,TypeError,OSError,KeyError,AttributeError) as ex:print('REJECT:',ex,'; native subject UNVERIFIED');return 1
if __name__=='__main__':sys.exit(main())
