#!/usr/bin/env python3
"""v0.8.7 additive parallel confluence audit; resumable, longer local budget."""
import argparse, hashlib, json, math, os, re, shutil, subprocess, sys, time, uuid, tempfile
from pathlib import Path
import binder_audit as original
import rigidity_audit as prior_hotfix
import verify_windows_evidence_v086 as prior_evidence
import parallel_formal_fixtures as fixtures
import parallel_fixtures as fx
import seedlean_refine as r
import verify_windows_evidence_v082 as historical

H=Path(__file__).resolve().parent
SPEC='ParallelConfluenceAlgebra_v087.lean'
FULL='SeedLean087_ParallelAudit.lean'
MARKER='SEEDLEAN087_PARALLEL_SPEC_COMPLETE'
FINAL='SEEDLEAN087_PARALLEL_FIXTURES_COMPLETE'
MAX_NATIVE_TIMEOUT=7200
MAX_LOG=4*1024*1024
need=r.need

def jsonload(p):
    return json.loads(p.read_text(encoding='utf-8-sig'),object_pairs_hook=r.no_duplicates,
        parse_constant=lambda _: (_ for _ in ()).throw(r.Failure('invalid JSON number')))
def atomic(p, data):
    tmp=p.with_name(p.name+'.'+uuid.uuid4().hex+'.tmp')
    try:
        with tmp.open('xb') as f:
            f.write(data);f.flush();os.fsync(f.fileno())
        os.replace(tmp,p)
    finally:
        if tmp.exists(): tmp.unlink()
def save(p,x): atomic(p,r.canonical(x)+b'\n')
def filehash(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(65536),b''):h.update(b)
    return h.hexdigest()

def fixture_header():
    return b"\nnamespace SeedLeanFormal.Parallel087\nopen SeedLeanFormal Dependent080 Context081 Naturality082 Binder083 Reduction084 Inversion085 Rigidity086\nset_option autoImplicit false\nset_option debug.skipKernelTC false\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 4096\n"
def fixture_footer():
    return b'end SeedLeanFormal.Parallel087\n'+('#eval IO.println "'+FINAL+'"\n').encode()
def combined_source():
    base=(H/prior_hotfix.FULL).read_bytes()
    need(r.sha(base)==prior_evidence.SOURCE_SHA and len(base)==prior_evidence.SOURCE_BYTES,'validated baseline source')
    return base+b'\n'+(H/SPEC).read_bytes()+fixture_header()+b''.join(fixtures.groups())+fixture_footer()
def plan():
    prev_meta,prev=prior_hotfix.plan()
    spec=(H/SPEC).read_bytes()
    names=re.findall(rb'^#print axioms ([A-Za-z_][A-Za-z0-9_]*)$',spec,re.M)
    need(len(names)==50 and len(set(names))==50,'new theorem inventory')
    full=combined_source()
    need(full==(H/FULL).read_bytes(),'combined source identity')
    groups=list(fixtures.groups())
    need(len(groups)==136 and all(g.count(b'example : ')==1 for g in groups),'new fixture inventory')
    core=dict(name='BinderCore',source=prev[0]['source']+b'\n'+spec,
              expected=prev[0]['expected']+['SeedLeanFormal.Parallel087.'+x.decode() for x in names]+[MARKER],
              examples=907)
    stages=[core]+prev[1:]
    batch_size=16
    for start in range(0,len(groups),batch_size):
        j=start//batch_size+1;gs=groups[start:start+batch_size];markers=[];chunks=[]
        for k,g in enumerate(gs,1):
            m=f'SEEDLEAN087_BATCH_{j:03d}_GROUP_{k:03d}'
            markers.append(m);chunks.append(('#eval IO.println "'+m+'"\n').encode()+g)
        marker=f'SEEDLEAN087_BATCH_{j:03d}_COMPLETE';markers.append(marker)
        tail=b'end SeedLeanFormal.Parallel087\n'+('#eval IO.println "'+marker+'"\n').encode()
        if start+len(gs)==len(groups):
            tail+=fixture_footer().split(b'\n',1)[1];markers.append(FINAL)
        stages.append(dict(name=f'ParallelBatch{j:03d}',source=b'import BinderCore\n'+fixture_header()+b''.join(chunks)+tail,expected=markers,examples=len(gs)))
    need(sum(s['examples'] for s in stages)==1968,'all example counts')
    meta=dict(version='0.8.7',audit_revision='parallel-1',source_sha256=r.sha(full),source_bytes=len(full),
              historical_v086_receipt_sha256=prior_evidence.RECEIPT_SHA,
              historical_plan_sha256=r.sha(r.canonical(prev_meta)),
              counts=dict(baseline_theorems=239,baseline_examples=1832,new_theorem_candidates=50,new_examples=136),
              stages=[dict(name=s['name'],source_sha256=r.sha(s['source']),source_bytes=len(s['source']),
                           expected=s['expected'],examples=s['examples']) for s in stages])
    return meta,stages

def parse_log(rc,o,e,expected,baseline=None):
    need(len(o)+len(e)<=MAX_LOG,'native log limit')
    txt=(o+b'\n'+e).decode('utf8','strict')
    if rc!=0 and re.search(r'heartbeat|recursion depth|out of memory|timeout',txt,re.I):
        raise r.Abstain('native resources exhausted')
    need(type(rc) is int and rc==0 and not re.search(r'(?:^|:\s*)(?:error|warning):',txt,re.M|re.I),'Lean diagnostics or nonzero exit')
    need('sorryAx' not in txt,'untrusted sorryAx')
    seen=[];amap={}
    for line in txt.splitlines():
        msg=line.split(': info: ',1)[-1].strip().removeprefix('info: ')
        ma=re.fullmatch(r"'(SeedLeanFormal\.[A-Za-z0-9_.]+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",msg)
        if ma:
            n=ma[1];ax=[] if ma[3] is None else [x.strip() for x in ma[3].split(',')]
            need(set(ax)<=original.prior.prior.AXIOMS and len(set(ax))==len(ax),'unapproved/repeated axiom')
            seen.append(n);amap[n]=ax
        elif msg.startswith('SEEDLEAN'):seen.append(msg)
        elif 'depends on axioms:' in msg or 'does not depend on any axioms' in msg:raise r.Failure('unexpected audit format')
    need(seen==expected,'missing, repeated, unexpected or misordered audit/marker')
    if baseline is not None:
        need(len(amap)==289 and len(baseline)==239 and all(n in amap and set(amap[n])==set(a) for n,a in baseline.items()),'baseline axiom drift')
    return amap

def verify_stage(rec,stage,meta,module_sha,baseline):
    need(rec['name']==stage['name'] and rec['source_sha256']==meta['source_sha256']
         and rec['examples']==stage['examples'] and rec['core_olean_sha256']==module_sha,'stage binding')
    t=rec['elapsed_s']; budget=rec['timeout_s']
    need(type(t) in (float,int) and math.isfinite(t) and 0<t<=budget+2
         and type(budget) is int and 1<=budget<=MAX_NATIVE_TIMEOUT,'stage time evidence')
    o,e=(rec[k+'_utf8'].encode('utf8') for k in ('stdout','stderr'))
    need(r.sha(o)==rec['stdout_sha256'] and r.sha(e)==rec['stderr_sha256'],'log digest')
    ax=parse_log(rec['returncode'],o,e,stage['expected'],baseline)
    need(ax==rec['axioms'],'audit mapping')
    return ax

def baseline():
    p=H/prior_evidence.RECEIPT
    need(filehash(p)==prior_evidence.RECEIPT_SHA,'validated v0.8.6 receipt identity')
    return jsonload(p)['axioms']

def evidence(rec,meta,stages):
    need(rec['plan']==meta and rec['lean_version'].startswith('Lean (version 4.36.0,'),'receipt plan/version')
    module=rec['core_olean_sha256']
    need(isinstance(module,str) and re.fullmatch('[0-9a-f]{64}',module),'module hash')
    need(len(rec['stages'])==len(stages),'all stages required')
    old=baseline();allax={}
    for i,(s,m,t) in enumerate(zip(stages,meta['stages'],rec['stages'])):
        ax=verify_stage(t,s,m,module,old if i==0 else None)
        need(not set(ax)&set(allax),'duplicate audit');allax.update(ax)
    need(len(allax)==289 and allax==rec['axioms'],'total axiom audits')
    for k,v in [('native_parallel_specification','ACCEPT'),('beta_delta_confluence','ACCEPT_CLOSED_VALUES'),('beta_delta_pi_injectivity','ACCEPT_CLOSED_VALUES'),('raw_confluence','UNPROVEN'),('typing_uniqueness','CONDITIONAL_ON_FULL_RIGIDITY'),('pi_injectivity','UNPROVEN'),('general_raw_subject_reduction','UNPROVEN'),('python_implementation_soundness','UNPROVEN'),('external_meaning','UNVERIFIED')]:
        need(rec[k]==v,'soundness boundary')
    need(rec['total_native_elapsed_s']==sum(x['elapsed_s'] for x in rec['stages']),'total time')
    return dict(receipt_consistency='ACCEPT',native_execution_repeated_here=False,
                receipt_is_cryptographic_attestation=False,total_axiom_audits=289,
                axiom_free_theorems=sum(not x for x in allax.values()),sorryAx_dependent_theorems=0,
                counts=meta['counts'],completed_stages=len(stages),source_sha256=meta['source_sha256'],
                beta_delta_confluence='ACCEPT_CLOSED_VALUES',beta_delta_pi_injectivity='ACCEPT_CLOSED_VALUES',raw_confluence='UNPROVEN',typing_uniqueness='CONDITIONAL_ON_FULL_RIGIDITY',pi_injectivity='UNPROVEN',general_raw_subject_reduction='UNPROVEN',python_implementation_soundness='UNPROVEN',
                external_meaning='UNVERIFIED',historical_native_parallel_specification='ACCEPT')

def native(exe,timeout,state,receipt):
    need(type(timeout) is int and 1<=timeout<=MAX_NATIVE_TIMEOUT,'timeout must be 1..7200')
    start=time.monotonic()
    meta,stages=plan();prior_evidence.verify()
    exe=shutil.which(exe)
    if not exe:raise r.Abstain('Lean unavailable')
    exe=str(Path(exe).resolve());state=state.resolve()
    need(not receipt.exists(),'receipt already exists')
    def left():return int(timeout-(time.monotonic()-start))
    if left()<1:raise r.Abstain('time budget exhausted before Lean')
    ver=subprocess.run([exe,'--version'],capture_output=True,timeout=min(30,left()))
    v=ver.stdout.decode('utf8','strict').strip()
    if ver.returncode or not v.startswith('Lean (version 4.36.0,'):raise r.Abstain('Lean 4.36.0 required')
    identity={'plan':meta,'lean_version':v,'lean_executable_sha256':filehash(Path(exe))}
    state.mkdir(exist_ok=True,parents=True)
    ident=state/'identity.json'
    if ident.exists():need(jsonload(ident)==identity,'state identity mismatch; use a fresh state directory')
    else:
        need(not any(state.iterdir()),'nonempty unidentified state directory')
        save(ident,identity)
    (state/'attempts').mkdir(exist_ok=True)
    corefile=state/'BinderCore.olean';results=[];old=baseline();module=None
    # Reject concurrent invocations; a terminated process may leave a lock.
    lock=state/'running.lock'
    try:
        fd=os.open(lock,os.O_CREAT|os.O_EXCL|os.O_WRONLY)
    except FileExistsError:raise r.Failure('state is locked; ensure no process is running before removing stale running.lock')
    os.close(fd)
    try:
        for i,(s,m) in enumerate(zip(stages,meta['stages'])):
            src=state/(s['name']+'.lean');done=state/(s['name']+'.json')
            if src.exists():need(src.read_bytes()==s['source'],'state source mismatch '+s['name'])
            else:atomic(src,s['source'])
            if done.exists():
                rec=jsonload(done)
                if i==0:
                    need(corefile.is_file(),'missing core module')
                    module=filehash(corefile)
                verify_stage(rec,s,m,module,old if i==0 else None)
                results.append(rec);continue
            need(not any((state/(later['name']+'.json')).exists() for later in stages[i+1:]),'noncontiguous checkpoints')
            budget=left()
            if budget<1:raise r.Abstain('launch time exhausted; rerun to resume at '+s['name'])
            if i==0 and corefile.exists():corefile.unlink()
            if i>0:need(filehash(corefile)==module,'core module drift')
            attempt=state/'attempts'/(s['name']+'_'+uuid.uuid4().hex[:12])
            attempt.mkdir()
            args=[exe]+(['-o','BinderCore.olean'] if i==0 else [])+[src.name]
            env=dict(os.environ,LEAN_PATH=str(state))
            print(f'RUN {i+1}/{len(stages)} {s["name"]} ({s["examples"]} examples; {budget}s remaining)',flush=True)
            t=time.monotonic()
            with (attempt/'stdout.txt').open('wb') as of,(attempt/'stderr.txt').open('wb') as ef:
                try:p=subprocess.run(args,cwd=state,env=env,stdout=of,stderr=ef,timeout=budget)
                except subprocess.TimeoutExpired:
                    raise r.Abstain('timeout at '+s['name']+'; partial logs: '+str(attempt)+'; rerun same command')
            elapsed=time.monotonic()-t
            op,ep=attempt/'stdout.txt',attempt/'stderr.txt'
            need(op.stat().st_size+ep.stat().st_size<=MAX_LOG,'native log limit')
            o,e=op.read_bytes(),ep.read_bytes()
            try:ax=parse_log(p.returncode,o,e,s['expected'],old if i==0 else None)
            except (r.Failure,r.Abstain) as ex:
                print((o+b'\n'+e).decode('utf8',errors='replace')[-16000:],flush=True)
                raise type(ex)(str(ex)+'; logs: '+str(attempt)) from ex
            if i==0:
                need(corefile.is_file(),'no compiled core module')
                module=filehash(corefile)
            else:need(filehash(corefile)==module,'core module drift')
            rec=dict(name=s['name'],source_sha256=m['source_sha256'],examples=s['examples'],
                     core_olean_sha256=module,returncode=p.returncode,elapsed_s=elapsed,timeout_s=budget,
                     stdout_sha256=r.sha(o),stderr_sha256=r.sha(e),stdout_utf8=o.decode('utf8'),
                     stderr_utf8=e.decode('utf8'),axioms=ax)
            verify_stage(rec,s,m,module,old if i==0 else None)
            save(done,rec);results.append(rec)
            print('PASS '+s['name'],flush=True)
        rec=dict(plan=meta,lean_version=v,core_olean_sha256=module,stages=results,
                 axioms=results[0]['axioms'],total_native_elapsed_s=sum(x['elapsed_s'] for x in results),
                 native_parallel_specification='ACCEPT',beta_delta_confluence='ACCEPT_CLOSED_VALUES',beta_delta_pi_injectivity='ACCEPT_CLOSED_VALUES',raw_confluence='UNPROVEN',typing_uniqueness='CONDITIONAL_ON_FULL_RIGIDITY',pi_injectivity='UNPROVEN',general_raw_subject_reduction='UNPROVEN',
                 python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')
        summary=evidence(rec,meta,stages);save(receipt,rec);return summary
    finally:lock.unlink()

def check():
    meta,stages=plan();prior_evidence.verify()
    return dict(version='0.8.7',counts=meta['counts'],source_sha256=meta['source_sha256'],source_bytes=meta['source_bytes'],
                historical_v086_receipt_sha256=meta['historical_v086_receipt_sha256'],stage_count=len(stages),native_parallel_specification='UNVERIFIED',
                beta_delta_confluence='NATIVE_PENDING_CLOSED_VALUES',beta_delta_pi_injectivity='NATIVE_PENDING_CLOSED_VALUES',raw_confluence='UNPROVEN',typing_uniqueness='CONDITIONAL_ON_FULL_RIGIDITY',pi_injectivity='UNPROVEN',general_raw_subject_reduction='UNPROVEN',python_implementation_soundness='UNPROVEN',
                external_meaning='UNVERIFIED')
def proof_probe(exe, timeout, prior_state):
    """Fast diagnostic only: import the exact previously reported Windows core."""
    need(type(timeout) is int and 1<=timeout<=MAX_NATIVE_TIMEOUT,'timeout must be 1..7200')
    prior_evidence.verify()
    core=prior_state.resolve()/'BinderCore.olean'
    need(core.is_file() and filehash(core)==prior_evidence.MODULE_SHA,'prior compiled core missing or hash mismatch; use native instead')
    exe=shutil.which(exe)
    if not exe:raise r.Abstain('Lean unavailable')
    exe=str(Path(exe).resolve())
    ver=subprocess.run([exe,'--version'],capture_output=True,timeout=min(30,timeout))
    need(ver.returncode==0 and ver.stdout.decode('utf8').strip()==prior_evidence.LEAN,'prior Lean version required')
    spec=(H/SPEC).read_bytes()
    names=re.findall(rb'^#print axioms ([A-Za-z_][A-Za-z0-9_]*)$',spec,re.M)
    expected=['SeedLeanFormal.Parallel087.'+n.decode() for n in names]+[MARKER]
    with tempfile.TemporaryDirectory(prefix='seedlean087_probe_') as tmp:
        src=Path(tmp)/'ParallelProofProbe.lean'
        src.write_bytes(b'import BinderCore\n'+spec)
        proc=subprocess.run([exe,str(src)],cwd=tmp,env=dict(os.environ,LEAN_PATH=str(core.parent)),
                            capture_output=True,timeout=timeout)
        print((proc.stdout+b'\n'+proc.stderr).decode('utf8',errors='replace'))
        ax=parse_log(proc.returncode,proc.stdout,proc.stderr,expected)
    need(filehash(core)==prior_evidence.MODULE_SHA,'prior compiled core changed')
    return dict(proof_probe='ACCEPT',new_audits=len(ax),native_parallel_specification='UNVERIFIED',
                final_receipt_written=False,raw_confluence='UNPROVEN',pi_injectivity='UNPROVEN')

def main():
    p=argparse.ArgumentParser(description=__doc__);s=p.add_subparsers(dest='cmd',required=True)
    s.add_parser('check')
    probe=s.add_parser('probe');probe.add_argument('--lean-exe',default='lean');probe.add_argument('--timeout',type=int,default=1800);probe.add_argument('--prior-state',type=Path,required=True)
    t=s.add_parser('receipt');t.add_argument('path',type=Path)
    n=s.add_parser('native');n.add_argument('--lean-exe',default='lean');n.add_argument('--timeout',type=int,default=1800)
    n.add_argument('--state',type=Path,default=Path('windows_parallel_v087_state'));n.add_argument('--receipt',type=Path,default=Path('windows_parallel_v087.json'))
    a=p.parse_args()
    try:
        if a.cmd=='check':out=check()
        elif a.cmd=='probe':out=proof_probe(a.lean_exe,a.timeout,a.prior_state)
        elif a.cmd=='receipt':out=evidence(jsonload(a.path),*plan())
        else:out=native(a.lean_exe,a.timeout,a.state,a.receipt)
        print(json.dumps(out,sort_keys=True,indent=2));return 0
    except (r.Abstain,subprocess.TimeoutExpired,MemoryError,RecursionError) as ex:
        print('ABSTAIN: '+str(ex)+'; native parallel UNVERIFIED');return 2
    except (r.Failure,ValueError,KeyError,TypeError,OSError,AttributeError) as ex:
        print('REJECT: '+str(ex)+'; native parallel UNVERIFIED');return 1
if __name__=='__main__':sys.exit(main())
