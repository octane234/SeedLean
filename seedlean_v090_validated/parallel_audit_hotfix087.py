#!/usr/bin/env python3
"""Additive repair of the two rejected sequential-closure bridge proofs.

The original candidate and all theorem statements are immutable.
Only two proof bodies in the core differ; fixture stages remain byte-identical.
The proof probe checks the new bodies without recompiling the previous core.
"""
import argparse,copy,json,os,shutil,subprocess,sys,tempfile,re
from pathlib import Path
import parallel_audit as base
import seedlean_refine as r
H=Path(__file__).resolve().parent
ORIGINAL_PLAN=base.plan
ORIGINAL_FULL=base.FULL
ORIGINAL_SPEC=base.SPEC
CORRECTED_SPEC='ParallelConfluenceAlgebra_v087_corrected.lean'
CORRECTED_FULL='SeedLean087_ParallelAudit_corrected.lean'
need=r.need
# Explicitly expose the closure and avoid positional names of indexed
# constructors; inference uses hypotheses with precise relation types.
OLD1=b'''theorem bd_reduces_raw (e : Env) (a b : Term) (h : BDReduces e a b) : Reduces e a b := by
  induction h with
  | refl t => exact Reduces.refl t
  | tail h1 h2 ih => exact Reduces.trans ih (Reduces.single (bd_step_raw e _ _ h2))
'''
NEW1='''theorem bd_reduces_raw (e : Env) (a b : Term) (h : BDReduces e a b) : Reduces e a b := by
  change Steps (BDStep e) a b at h
  induction h with
  | refl => exact Rigidity086.Reduces.refl _
  | tail =>
    apply Rigidity086.Reduces.trans
    · assumption
    · apply Rigidity086.Reduces.single
      apply bd_step_raw
      assumption
'''.encode('utf8')
OLD2=b'''theorem bd_reduces_conv (e : Env) (a b : Term) (h : BDReduces e a b) : BDConv e a b := by
  induction h with
  | refl t => exact BDConv.refl t
  | tail h1 h2 ih => exact BDConv.trans ih (BDConv.step h2)
'''
NEW2='''theorem bd_reduces_conv (e : Env) (a b : Term) (h : BDReduces e a b) : BDConv e a b := by
  change Steps (BDStep e) a b at h
  induction h with
  | refl => exact BDConv.refl _
  | tail =>
    apply BDConv.trans
    · assumption
    · apply BDConv.step
      assumption
'''.encode('utf8')
def delta(data):
    for old,new in ((OLD1,NEW1),(OLD2,NEW2)):
        need(data.count(old)==1,'unique bridge proof repair')
        data=data.replace(old,new)
    return data
def plan():
    old,stages=ORIGINAL_PLAN()
    need(len(stages)==60 and stages[0]['name']=='BinderCore','original stage inventory')
    source=(H/ORIGINAL_FULL).read_bytes()
    need(r.sha(source)==old['source_sha256'],'original combined source')
    full=delta(source)
    need((H/CORRECTED_FULL).read_bytes()==full,'corrected combined source')
    need((H/CORRECTED_SPEC).read_bytes()==delta((H/ORIGINAL_SPEC).read_bytes()),'corrected specification')
    core=dict(stages[0],source=delta(stages[0]['source']))
    meta=copy.deepcopy(old)
    meta['audit_revision']='parallel-1-closure-bridge-hotfix-1'
    meta['source_bytes']=len(full);meta['source_sha256']=r.sha(full)
    meta['previous_plan_sha256']=r.sha(r.canonical(old))
    meta['stages'][0].update(source_bytes=len(core['source']),source_sha256=r.sha(core['source']))
    return meta,[core]+stages[1:]
def native(exe,timeout,state,receipt):
    # Core bytes change, so failed candidate checkpoint directories are not reusable.
    saved=base.plan
    try:
        base.plan=plan
        return base.native(exe,timeout,state,receipt)
    finally:base.plan=saved
def probe(exe,timeout,prior_state):
    # Reuse only the digest-bound *validated v0.8.6* core, not v0.8.7's failed core.
    saved=base.SPEC
    try:
        base.SPEC=CORRECTED_SPEC
        return base.proof_probe(exe,timeout,prior_state)
    finally:base.SPEC=saved
def check():
    m,st=plan();base.prior_evidence.verify()
    return dict(version='0.8.7',audit_revision=m['audit_revision'],counts=m['counts'],
        source_sha256=m['source_sha256'],source_bytes=m['source_bytes'],
        previous_plan_sha256=m['previous_plan_sha256'],stage_count=len(st),
        unchanged_stage_sources=59,changed_stages=['BinderCore'],
        changed_proof_bodies=['bd_reduces_raw','bd_reduces_conv'],theorem_statements_changed=0,
        native_parallel_specification='UNVERIFIED',beta_delta_confluence='NATIVE_PENDING_CLOSED_VALUES',
        beta_delta_pi_injectivity='NATIVE_PENDING_CLOSED_VALUES',raw_confluence='UNPROVEN',
        pi_injectivity='UNPROVEN',python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')
def main():
    p=argparse.ArgumentParser(description=__doc__);s=p.add_subparsers(dest='cmd',required=True)
    s.add_parser('check')
    q=s.add_parser('probe');q.add_argument('--lean-exe',default='lean');q.add_argument('--timeout',type=int,default=1800);q.add_argument('--prior-state',type=Path,required=True)
    n=s.add_parser('native');n.add_argument('--lean-exe',default='lean');n.add_argument('--timeout',type=int,default=1800)
    n.add_argument('--state',type=Path,default=Path('windows_parallel_v087_hotfix_state'))
    n.add_argument('--receipt',type=Path,default=Path('windows_parallel_v087_hotfix.json'))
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
