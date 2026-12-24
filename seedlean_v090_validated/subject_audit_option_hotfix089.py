"""Delete one unsupported presentation option; preserve all proof and audit logic."""
import argparse,copy,json,subprocess,sys
from pathlib import Path
import subject_audit_lift_hotfix089 as previous
import subject_audit as base
import seedlean_refine as r
H=Path(__file__).resolve().parent
SPEC='SubjectReductionAlgebra_v089_option_corrected.lean'
CORE='SubjectCore_v089_option_corrected.lean'
FULL='SeedLean089_SubjectAudit_option_corrected.lean'
PLAN='subject_option_plan_v089.json'
OPTION=b'set_option pp.width 240\n'
need=r.need
def delta(spec):
    need(spec.count(OPTION)==1,'expected exact unsupported option')
    return spec.replace(OPTION,b'',1)
def plan():
    old,st=previous.verify_plan()
    spec=(H/previous.SPEC).read_bytes();fixed=delta(spec)
    need((H/SPEC).read_bytes()==fixed,'corrected spec identity')
    full=base.combined_source(fixed,list(base.fixtures.groups()))
    need((H/FULL).read_bytes()==full,'combined source identity')
    core=dict(st[0],source=b'import BinderCore\n'+fixed)
    need((H/CORE).read_bytes()==core['source'],'corrected core identity')
    meta=copy.deepcopy(old)
    meta.update(revision='subject-1-lift-hotfix-2-option-removal',
      previous_plan_sha256=r.sha(r.canonical(old)),
      specification_sha256=r.sha(fixed),specification_bytes=len(fixed),
      combined_source_sha256=r.sha(full))
    meta['stages'][0].update(source_bytes=len(core['source']),source_sha256=r.sha(core['source']))
    return meta,[core]+st[1:]
def verify_plan():
    m,st=plan()
    need(base.old.jsonload(H/PLAN)==m,'frozen option hotfix plan drift')
    return m,st
def check():
    m,st=verify_plan();base.prior.verify()
    return dict(version='0.8.9',revision=m['revision'],counts=m['counts'],
      specification_sha256=m['specification_sha256'],changed_source_stages=['SubjectCore'],
      removed_option='pp.width',theorem_proof_changes=0,theorem_statement_changes=0,
      unchanged_fixture_stage_sources=8,native_subject_specification='UNVERIFIED',
      general_raw_subject_reduction='NATIVE_PENDING_CHECKED_ENV_WF_CONTEXT',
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
    n.add_argument('--prior-state',type=Path,required=True);n.add_argument('--state',type=Path,default=Path('windows_subject_v089_option_state'))
    n.add_argument('--receipt',type=Path,default=Path('windows_subject_v089_option.json'));n.add_argument('--proof-only',action='store_true')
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
