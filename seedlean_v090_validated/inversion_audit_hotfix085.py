#!/usr/bin/env python3
"""Additive v0.8.5 repair for indexed HeadTyping constructor case patterns.

The original source and plan are preserved. Only the three failing
case branches in head_has_type change; no theorem types or other stages
change. No original checkpoints are reused because BinderCore changed.
"""
import argparse,copy,json,subprocess,sys
from pathlib import Path
import inversion_audit as base
import seedlean_refine as r
H=Path(__file__).resolve().parent
ORIGINAL_PLAN=base.plan
ORIGINAL_SPEC=base.SPEC
ORIGINAL_FULL=base.FULL
CORRECTED_SPEC='TypingInversionAlgebra_v085_corrected.lean'
CORRECTED_FULL='SeedLean085_InversionAudit_corrected.lean'
OLD=b'''  | sort g u => exact HasType.sort g u
  | var g i a h => exact HasType.var g i a h
  | cn g c a h => exact HasType.cn g c a h
'''
NEW=b'''  | sort => exact HasType.sort _ _
  | var => exact HasType.var _ _ _ (by assumption)
  | cn => exact HasType.cn _ _ _ (by assumption)
'''
need=r.need

def delta(b):
    need(b.count(OLD)==1,'unique head_has_type pattern repair')
    return b.replace(OLD,NEW)

def plan():
    old,stages=ORIGINAL_PLAN()
    need(len(stages)==44 and stages[0]['name']=='BinderCore','original stage inventory')
    source=(H/ORIGINAL_FULL).read_bytes()
    need(r.sha(source)==old['source_sha256'],'original combined source')
    full=delta(source)
    need((H/CORRECTED_FULL).read_bytes()==full,'corrected combined source')
    need((H/CORRECTED_SPEC).read_bytes()==delta((H/ORIGINAL_SPEC).read_bytes()),'corrected specification')
    core=dict(stages[0],source=delta(stages[0]['source']))
    meta=copy.deepcopy(old)
    meta['audit_revision']='inversion-1-head-cases-hotfix-1'
    meta['source_bytes']=len(full);meta['source_sha256']=r.sha(full)
    meta['previous_plan_sha256']=r.sha(r.canonical(old))
    meta['stages'][0].update(source_bytes=len(core['source']),source_sha256=r.sha(core['source']))
    return meta,[core]+stages[1:]

def native(exe,timeout,state,receipt):
    # The unmodified native engine checks the corrected plan. Because the
    # compiled core changes, never migrate checkpoints from the failed plan.
    saved=base.plan
    try:
        base.plan=plan
        return base.native(exe,timeout,state,receipt)
    finally:
        base.plan=saved

def check():
    meta,stages=plan()
    base.prior_evidence.verify()
    return dict(version='0.8.5',audit_revision=meta['audit_revision'],counts=meta['counts'],
                source_sha256=meta['source_sha256'],source_bytes=meta['source_bytes'],
                previous_plan_sha256=meta['previous_plan_sha256'],stage_count=len(stages),
                unchanged_stage_sources=43,changed_stages=['BinderCore'],
                native_inversion_specification='UNVERIFIED',typing_regularity='NATIVE_PENDING',
                pi_injectivity='UNPROVEN',general_raw_subject_reduction='UNPROVEN',
                python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')

def main():
    p=argparse.ArgumentParser(description=__doc__);s=p.add_subparsers(dest='cmd',required=True)
    s.add_parser('check')
    n=s.add_parser('native');n.add_argument('--lean-exe',default='lean');n.add_argument('--timeout',type=int,default=1800)
    n.add_argument('--state',type=Path,default=Path('windows_inversion_v085_hotfix_state'))
    n.add_argument('--receipt',type=Path,default=Path('windows_inversion_v085_hotfix.json'))
    t=s.add_parser('receipt');t.add_argument('path',type=Path)
    a=p.parse_args()
    try:
        if a.cmd=='check':out=check()
        elif a.cmd=='native':out=native(a.lean_exe,a.timeout,a.state,a.receipt)
        else:out=base.evidence(base.jsonload(a.path),*plan())
        print(json.dumps(out,sort_keys=True,indent=2));return 0
    except (r.Abstain,subprocess.TimeoutExpired,MemoryError,RecursionError) as ex:
        print('ABSTAIN:',ex,'; native inversion UNVERIFIED');return 2
    except (r.Failure,ValueError,KeyError,TypeError,OSError,AttributeError) as ex:
        print('REJECT:',ex,'; native inversion UNVERIFIED');return 1
if __name__=='__main__':sys.exit(main())
