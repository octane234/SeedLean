"""Additive native audit on exact v0.8.8 reported compiled core.
Historical examples/audits are preserved, not claimed rerun by this driver.
New stages independently checked and resumable; no acceptance from partial logs.
"""
import argparse,json,math,os,re,shutil,subprocess,sys,time,uuid
from pathlib import Path
import iota_audit as old
import verify_windows_evidence_v088 as prior
import seedlean_refine as r
import subject_formal_fixtures as fixtures
H=Path(__file__).resolve().parent;SPEC='SubjectReductionAlgebra_v089.lean'
MARKER='SEEDLEAN089_SUBJECT_SPEC_COMPLETE';FINAL='SEEDLEAN089_SUBJECT_FIXTURES_COMPLETE'
need=r.need;MAX_TIMEOUT=86400
NATIVE_FIELDS={'native_subject_specification':'ACCEPT',
  'general_raw_subject_reduction':'ACCEPT_CHECKED_ENV_WF_CONTEXT',
  'context_conversion':'ACCEPT_DECLARATIONWISE_FORMED_CONVERSION',
  'iota_preservation':'ACCEPT_CHECKED_ENV_WF_CONTEXT','multi_step_preservation':'ACCEPT_CHECKED_ENV_WF_CONTEXT',
  'python_implementation_soundness':'UNPROVEN','normalization':'UNPROVEN','external_meaning':'UNVERIFIED'}
HEADER=b"""namespace SeedLeanFormal.Subject089
open SeedLeanFormal Dependent080 Context081 Naturality082 Binder083 Reduction084 Inversion085 Rigidity086
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
"""
def combined_source(spec,gs):
    base=(H/'SeedLean088_IotaAudit_namespace_corrected.lean').read_bytes()
    need(r.sha(base)==prior.SOURCE_SHA,'baseline combined source identity')
    return base+b'\n'+spec+b'\n'+HEADER+b''.join(gs)+b'end SeedLeanFormal.Subject089\n#eval IO.println "SEEDLEAN089_SUBJECT_FIXTURES_COMPLETE"\n'
def plan():
    spec=(H/SPEC).read_bytes()
    names=re.findall(rb'^#print axioms ([A-Za-z_][A-Za-z0-9_]*)$',spec,re.M)
    decls=re.findall(rb'^theorem ([A-Za-z_][A-Za-z0-9_]*)',spec,re.M)
    need(names==decls and len(names)==28,'theorem inventory')
    gs=list(fixtures.groups())
    need(len(gs)==80 and all(x.count(b'example : ')==1 for x in gs),'example inventory')
    stages=[dict(name='SubjectCore',source=b'import BinderCore\n'+spec,
                 expected=['SeedLeanFormal.Subject089.'+n.decode() for n in names]+[MARKER],examples=0)]
    for start in range(0,len(gs),10):
        batch=start//10+1;name=f'SubjectBatch{batch:03d}';parts=[b'import SubjectCore\n',HEADER];expected=[]
        for i,g in enumerate(gs[start:start+10],1):
            marker=f'SEEDLEAN089_BATCH_{batch:03d}_GROUP_{i:03d}'
            expected.append(marker);parts.extend([f'#eval IO.println "{marker}"\n'.encode(),g])
        parts.append(b'end SeedLeanFormal.Subject089\n')
        marker=f'SEEDLEAN089_BATCH_{batch:03d}_COMPLETE'
        expected.append(marker);parts.append(f'#eval IO.println "{marker}"\n'.encode())
        if start+10==len(gs):
            expected.append(FINAL);parts.append(f'#eval IO.println "{FINAL}"\n'.encode())
        stages.append(dict(name=name,source=b''.join(parts),expected=expected,examples=len(gs[start:start+10])))
    meta=dict(version='0.8.9',revision='subject-1',baseline_receipt_sha256=prior.RECEIPT_SHA,
      baseline_source_sha256=prior.SOURCE_SHA,baseline_core_olean_sha256=prior.MODULE_SHA,
      counts=dict(baseline_theorems=324,baseline_examples=2143,new_theorem_candidates=len(names),new_examples=len(gs)),
      specification_sha256=r.sha(spec),specification_bytes=len(spec),
      combined_source_sha256=r.sha(combined_source(spec,gs)),
      stages=[dict(name=x['name'],source_sha256=r.sha(x['source']),source_bytes=len(x['source']),expected=x['expected'],examples=x['examples']) for x in stages])
    return meta,stages
def verify_plan():
    m,s=plan()
    need(old.jsonload(H/'subject_native_plan_v089.json')==m,'frozen plan drift')
    need((H/'SubjectCore_v089.lean').read_bytes()==s[0]['source'],'standalone stage drift')
    need(old.filehash(H/'SeedLean089_SubjectAudit.lean')==m['combined_source_sha256'],'combined source drift')
    return m,s
def check():
    m,s=verify_plan();prior.verify()
    return dict(version='0.8.9',counts=m['counts'],new_stages=len(s),historical_stages=71,
      specification_sha256=m['specification_sha256'],native_subject_specification='UNVERIFIED',
      general_raw_subject_reduction='NATIVE_PENDING_CHECKED_ENV_WF_CONTEXT',
      context_conversion='NATIVE_PENDING',iota_preservation='NATIVE_PENDING',
      multi_step_preservation='NATIVE_PENDING',normalization='UNPROVEN',
      python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')
def ishash(x):return isinstance(x,str) and re.fullmatch('[0-9a-f]{64}',x) is not None
def validate_stage(row,stage,meta,core_sha):
    r.exact_keys(row,('name','source_sha256','examples','prior_core_sha256','subject_core_sha256',
      'returncode','elapsed_s','timeout_s','stdout_utf8','stderr_utf8','stdout_sha256','stderr_sha256','axioms'))
    need(row['name']==stage['name'] and row['source_sha256']==r.sha(stage['source']) and row['examples']==stage['examples'],'stage identity')
    need(row['prior_core_sha256']==meta['baseline_core_olean_sha256'] and row['subject_core_sha256']==core_sha and ishash(core_sha),'module identity')
    elapsed,budget=row['elapsed_s'],row['timeout_s']
    need(type(budget) is int and 1<=budget<=MAX_TIMEOUT and type(elapsed) in (int,float)
         and math.isfinite(elapsed) and 0<elapsed<=budget+3,'stage time')
    o,e=(row[k+'_utf8'].encode() for k in ('stdout','stderr'))
    need(r.sha(o)==row['stdout_sha256'] and r.sha(e)==row['stderr_sha256'],'log digest')
    ax=old.parse_log(row['returncode'],o,e,stage['expected'])
    need(ax==row['axioms'],'axiom map')
    return ax
def evidence(rec,meta,stages):
    r.exact_keys(rec,('plan','lean_version','lean_executable_sha256','subject_core_sha256','stages','axioms','total_native_elapsed_s',*NATIVE_FIELDS))
    need(rec['plan']==meta and rec['lean_version']==prior.LEAN and ishash(rec['lean_executable_sha256']),'receipt identity')
    need(type(rec['stages']) is list and len(rec['stages'])==len(stages),'all new stages required')
    ax={}
    for row,stage in zip(rec['stages'],stages):
        a=validate_stage(row,stage,meta,rec['subject_core_sha256'])
        need(not set(ax)&set(a),'duplicate theorem');ax.update(a)
    baseline=old.jsonload(H/prior.RECEIPT)['axioms']
    need(len(baseline)==324 and len(ax)==28 and not set(baseline)&set(ax) and rec['axioms']==ax,'audit counts')
    need(all(rec[k]==v for k,v in NATIVE_FIELDS.items()),'soundness labels')
    need(rec['total_native_elapsed_s']==sum(x['elapsed_s'] for x in rec['stages']),'stage time sum')
    return dict(receipt_consistency='ACCEPT',historical_v088_receipt_consistency='ACCEPT',
      native_execution_repeated_here=False,receipt_is_cryptographic_attestation=False,
      completed_new_stages=len(stages),historical_stages=71,counts=meta['counts'],
      total_axiom_audits=len(baseline)+len(ax),total_formal_examples=meta['counts']['baseline_examples']+meta['counts']['new_examples'],
      axiom_free_theorems=sum(not a for a in [*baseline.values(),*ax.values()]),
      new_axiom_free_theorems=sum(not a for a in ax.values()),sorryAx_dependent_theorems=0,
      specification_sha256=meta['specification_sha256'],**NATIVE_FIELDS)
def native(exe,timeout,state,receipt,prior_state,proof_only=False):
    need(type(timeout) is int and 1<=timeout<=MAX_TIMEOUT,'timeout 1..86400')
    m,stages=verify_plan();prior.verify();start=time.monotonic()
    exe=shutil.which(exe)
    if not exe:raise r.Abstain('Lean unavailable')
    exe=str(Path(exe).resolve());state=state.resolve();prior_core=prior_state.resolve()/'BinderCore.olean'
    need(prior_core.is_file() and old.filehash(prior_core)==prior.MODULE_SHA,'prior BinderCore.olean missing or hash mismatch; use original successful v088 state')
    ver=subprocess.run([exe,'--version'],capture_output=True,timeout=30)
    need(ver.returncode==0 and ver.stdout.decode().strip()==prior.LEAN,'exact previous Lean version required')
    need(not receipt.exists(),'receipt already exists')
    identity=dict(plan=m,lean_version=prior.LEAN,lean_executable_sha256=old.filehash(Path(exe)))
    state.mkdir(parents=True,exist_ok=True);ident=state/'identity.json'
    if ident.exists():need(old.jsonload(ident)==identity,'checkpoint identity mismatch')
    else:
        need(not any(state.iterdir()),'nonempty unidentified state')
        old.save(ident,identity)
    lock=state/'running.lock'
    try:fd=os.open(lock,os.O_CREAT|os.O_EXCL|os.O_WRONLY)
    except FileExistsError:raise r.Failure('state locked; remove stale lock only after verifying no running process')
    os.close(fd)
    try:
        (state/'attempts').mkdir(exist_ok=True)
        imported=state/'BinderCore.olean'
        if not imported.exists():
            tmp=state/'BinderCore.olean.copy';shutil.copyfile(prior_core,tmp)
            need(old.filehash(tmp)==prior.MODULE_SHA,'copied baseline drift');os.replace(tmp,imported)
        need(old.filehash(imported)==prior.MODULE_SHA,'copied baseline drift')
        core=state/'SubjectCore.olean';rows=[];core_sha=None
        for i,stage in enumerate(stages[:1] if proof_only else stages):
            src=state/(stage['name']+'.lean');cp=state/(stage['name']+'.json')
            if src.exists():need(src.read_bytes()==stage['source'],'stage source drift')
            else:old.atomic(src,stage['source'])
            if cp.exists():
                row=old.jsonload(cp)
                if i==0:need(core.is_file(),'missing subject core');core_sha=old.filehash(core)
                validate_stage(row,stage,m,core_sha);rows.append(row)
                print('RESUME PASS '+stage['name'],flush=True);continue
            need(not any((state/(s['name']+'.json')).exists() for s in stages[i+1:]),'noncontiguous checkpoints')
            budget=int(timeout-(time.monotonic()-start))
            if budget<1:raise r.Abstain('elapsed budget; rerun to resume')
            need(old.filehash(imported)==prior.MODULE_SHA,'baseline drift')
            if i==0 and core.exists():core.unlink()
            if i>0:need(core.is_file() and old.filehash(core)==core_sha,'subject module drift')
            attempt=state/'attempts'/(stage['name']+'_'+uuid.uuid4().hex[:12]);attempt.mkdir()
            print(f'RUN {i+1}/{len(stages)} {stage["name"]} ({stage["examples"]} examples; {budget}s remaining)',flush=True)
            t=time.monotonic()
            op,ep=attempt/'stdout.txt',attempt/'stderr.txt'
            with op.open('wb') as of,ep.open('wb') as ef:
                try:p=subprocess.run([exe]+(['-o',core.name] if i==0 else [])+[src.name],cwd=state,
                    env=dict(os.environ,LEAN_PATH=str(state)),stdout=of,stderr=ef,timeout=budget)
                except subprocess.TimeoutExpired:raise r.Abstain('timeout at '+stage['name']+'; logs: '+str(attempt))
            elapsed=time.monotonic()-t
            need(op.stat().st_size+ep.stat().st_size<=old.MAX_LOG,'native log limit')
            o,e=op.read_bytes(),ep.read_bytes()
            try:ax=old.parse_log(p.returncode,o,e,stage['expected'])
            except (r.Failure,r.Abstain) as ex:
                # First diagnostics are more useful than downstream audit cascades.
                txt=(o+b'\n'+e).decode(errors='replace')
                print(txt[:12000]+'\n--- tail ---\n'+txt[-5000:],flush=True)
                raise type(ex)(str(ex)+'; logs: '+str(attempt)) from ex
            if i==0:need(core.is_file(),'core not produced');core_sha=old.filehash(core)
            need(old.filehash(core)==core_sha and old.filehash(imported)==prior.MODULE_SHA,'module drift')
            row=dict(name=stage['name'],source_sha256=r.sha(stage['source']),examples=stage['examples'],
              prior_core_sha256=prior.MODULE_SHA,subject_core_sha256=core_sha,returncode=p.returncode,elapsed_s=elapsed,
              timeout_s=budget,stdout_utf8=o.decode(),stderr_utf8=e.decode(),stdout_sha256=r.sha(o),stderr_sha256=r.sha(e),axioms=ax)
            validate_stage(row,stage,m,core_sha);old.save(cp,row);rows.append(row);print('PASS '+stage['name'],flush=True)
        if proof_only:return dict(proof_probe='ACCEPT',new_audits=len(rows[0]['axioms']),final_receipt_written=False,native_subject_specification='UNVERIFIED')
        rec=dict(plan=m,lean_version=prior.LEAN,lean_executable_sha256=identity['lean_executable_sha256'],
          subject_core_sha256=core_sha,stages=rows,axioms=rows[0]['axioms'],
          total_native_elapsed_s=sum(x['elapsed_s'] for x in rows),**NATIVE_FIELDS)
        out=evidence(rec,m,stages);old.save(receipt,rec);return out
    finally:lock.unlink()
def main():
    p=argparse.ArgumentParser(description=__doc__);s=p.add_subparsers(dest='cmd',required=True);s.add_parser('check')
    n=s.add_parser('native');n.add_argument('--lean-exe',default='lean');n.add_argument('--timeout',type=int,default=7200)
    n.add_argument('--prior-state',type=Path,required=True);n.add_argument('--state',type=Path,default=Path('windows_subject_v089_state'))
    n.add_argument('--receipt',type=Path,default=Path('windows_subject_v089.json'));n.add_argument('--proof-only',action='store_true')
    t=s.add_parser('receipt');t.add_argument('path',type=Path)
    a=p.parse_args()
    try:
        if a.cmd=='check':out=check()
        elif a.cmd=='receipt':
            m,st=verify_plan();prior.verify();out=evidence(old.jsonload(a.path),m,st)
        else:out=native(a.lean_exe,a.timeout,a.state,a.receipt,a.prior_state,a.proof_only)
        print(json.dumps(out,sort_keys=True,indent=2));return 0
    except (r.Abstain,subprocess.TimeoutExpired,MemoryError,RecursionError) as ex:print('ABSTAIN:',ex,'; native subject UNVERIFIED');return 2
    except (r.Failure,ValueError,TypeError,OSError,KeyError,AttributeError) as ex:print('REJECT:',ex,'; native subject UNVERIFIED');return 1
if __name__=='__main__':sys.exit(main())
