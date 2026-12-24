#!/usr/bin/env python3
"""Additive v0.8.4 fixture elaboration repair and verified prefix migration."""
import argparse,copy,os,re,shutil,subprocess,sys,tempfile
from pathlib import Path
import reduction_audit as base
import seedlean_refine as r
H=Path(__file__).resolve().parent
ORIGINAL_PLAN=base.plan
ORIGINAL_FULL='SeedLean084_ReductionAudit.lean'
CORRECTED_FULL='SeedLean084_ReductionAudit_corrected.lean'
OLD=b'  exact checked_delta_endpoints _ [] "identity" _ (CheckedEnv.push CheckedEnv.empty identity_admissible) (by decide)'
NEW='  exact checked_delta_endpoints [("identity", ⟨.thm, identityType, identityValue⟩)] [] "identity" ⟨.thm, identityType, identityValue⟩ (CheckedEnv.push CheckedEnv.empty identity_admissible) (by decide)'.encode('utf8')
need=r.need

def delta(b):
    need(b.count(OLD)==1,'unique fixture repair')
    return b.replace(OLD,NEW)
def plan():
    old,stages=ORIGINAL_PLAN()
    need(len(stages)==36 and stages[-1]['name']=='ReductionBatch011' and stages[-1]['examples']==15,'old final stage')
    source=(H/ORIGINAL_FULL).read_bytes()
    need(r.sha(source)==old['source_sha256'],'original combined source')
    full=delta(source)
    need((H/CORRECTED_FULL).read_bytes()==full,'corrected combined source')
    meta=copy.deepcopy(old)
    final=dict(stages[-1],source=delta(stages[-1]['source']))
    meta['audit_revision']='reduction-1-fixture-hotfix-1'
    meta['source_bytes']=len(full);meta['source_sha256']=r.sha(full)
    meta['previous_plan_sha256']=r.sha(r.canonical(old))
    meta['stages'][-1].update(source_bytes=len(final['source']),source_sha256=r.sha(final['source']))
    return meta,stages[:-1]+[final]

def verify_prefix(state):
    old,stages=ORIGINAL_PLAN();new,corrected=plan()
    ident=base.jsonload(state/'identity.json')
    need(set(ident)=={'plan','lean_version','lean_executable_sha256'} and ident['plan']==old,'old state identity')
    need(isinstance(ident['lean_version'],str) and ident['lean_version'].startswith('Lean (version 4.36.0,'),'old Lean version')
    need(isinstance(ident['lean_executable_sha256'],str) and re.fullmatch('[0-9a-f]{64}',ident['lean_executable_sha256']),'old executable digest')
    core=state/'BinderCore.olean';need(core.is_file(),'missing compiled core')
    module=base.filehash(core);historical=base.baseline()
    for i,(s,m) in enumerate(zip(stages[:-1],old['stages'][:-1])):
        need(s==corrected[i] and m==new['stages'][i],'changed predecessor stage')
        src=state/(s['name']+'.lean');rec=state/(s['name']+'.json')
        need(src.is_file() and src.read_bytes()==s['source'],'old stage source '+s['name'])
        need(rec.is_file(),'missing successful checkpoint '+s['name'])
        base.verify_stage(base.jsonload(rec),s,m,module,historical if i==0 else None)
    last=stages[-1]['name']
    need(not (state/(last+'.json')).exists(),'final checkpoint already exists; refusing migration')
    src=state/(last+'.lean')
    need(src.is_file() and src.read_bytes()==stages[-1]['source'],'original failed final stage source')
    return ident,module

def migrate(source,state):
    source=source.resolve();state=state.resolve()
    need(source.is_dir() and not state.exists() and source!=state and source not in state.parents,
         'source must exist and destination must be fresh and outside source')
    state.parent.mkdir(parents=True,exist_ok=True)
    lock=source/'running.lock'
    try:
        fd=os.open(lock,os.O_CREAT|os.O_EXCL|os.O_WRONLY)
    except FileExistsError:raise r.Failure('original state is locked; stop audit before migration')
    os.close(fd)
    tmp=Path(tempfile.mkdtemp(prefix=state.name+'_staging_',dir=state.parent))
    try:
        ident,module=verify_prefix(source)
        target=tmp/'state'
        shutil.copytree(source,target,ignore=shutil.ignore_patterns('running.lock'))
        copied_ident,copied_module=verify_prefix(target)
        need(copied_ident==ident and copied_module==module,'copy drift')
        new,stages=plan()
        base.atomic(target/(stages[-1]['name']+'.lean'),stages[-1]['source'])
        base.save(target/'identity.json',dict(ident,plan=new))
        # Keep original audit artifacts verbatim in the original directory.
        need(not state.exists(),'destination appeared during migration')
        target.rename(state)
        print(f'PASS: verified and migrated 35 unchanged checkpoints; repaired {stages[-1]["name"]} only')
        return dict(migrated_stages=35,pending_stages=1,core_olean_sha256=module,
                    source_sha256=new['source_sha256'],native_reduction_specification='UNVERIFIED',
                    restricted_subject_reduction='NATIVE_PENDING')
    finally:
        shutil.rmtree(tmp)
        lock.unlink()

def native(exe,timeout,state,receipt):
    # The unchanged engine validates all checkpoint bindings and runs the sole
    # unfinished stage against the corrected plan. No checkpoint is synthesized.
    saved=base.plan
    try:
        base.plan=plan
        return base.native(exe,timeout,state,receipt)
    finally:base.plan=saved

def check():
    new,stages=plan();base.prior_evidence.verify()
    return dict(version='0.8.4',audit_revision=new['audit_revision'],counts=new['counts'],
                source_sha256=new['source_sha256'],source_bytes=new['source_bytes'],stage_count=len(stages),
                identical_stages=35,native_reduction_specification='UNVERIFIED',
                restricted_subject_reduction='NATIVE_PENDING',general_raw_subject_reduction='UNPROVEN',
                python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')

def main():
    import json
    p=argparse.ArgumentParser(description=__doc__);s=p.add_subparsers(dest='cmd',required=True)
    s.add_parser('check')
    m=s.add_parser('migrate');m.add_argument('--from-state',type=Path,required=True);m.add_argument('--state',type=Path,required=True)
    n=s.add_parser('native');n.add_argument('--lean-exe',default='lean');n.add_argument('--timeout',type=int,default=1800)
    n.add_argument('--state',type=Path,default=Path('windows_reduction_v084_hotfix_state'));n.add_argument('--receipt',type=Path,default=Path('windows_reduction_v084_hotfix.json'))
    t=s.add_parser('receipt');t.add_argument('path',type=Path)
    a=p.parse_args()
    try:
        if a.cmd=='check':out=check()
        elif a.cmd=='migrate':out=migrate(a.from_state,a.state)
        elif a.cmd=='native':out=native(a.lean_exe,a.timeout,a.state,a.receipt)
        else:out=base.evidence(base.jsonload(a.path),*plan())
        print(json.dumps(out,sort_keys=True,indent=2));return 0
    except (r.Abstain,subprocess.TimeoutExpired,MemoryError,RecursionError) as ex:
        print('ABSTAIN:',ex,'; native reduction UNVERIFIED');return 2
    except (r.Failure,ValueError,KeyError,TypeError,OSError,AttributeError) as ex:
        print('REJECT:',ex,'; native reduction UNVERIFIED');return 1
if __name__=='__main__':sys.exit(main())
