"""Namespace-only repair of the rejected v0.8.8 core. No proof logic changes."""
import argparse,copy,json,os,re,shutil,subprocess,sys,tempfile
from pathlib import Path
import iota_audit as base
import seedlean_refine as r
H=Path(__file__).resolve().parent
SPEC='IotaConfluenceAlgebra_v088_namespace_corrected.lean'
FULL='SeedLean088_IotaAudit_namespace_corrected.lean'
OLD_OPEN=b'open Parallel087 (ClosedValues checked_closed_values Steps steps_single steps_trans steps_map steps_diamond Diamond)\n'
QUAL=b'_root_.SeedLeanFormal.Parallel087.'
NAMES=(b'ClosedValues',b'checked_closed_values',b'Steps',b'steps_single',b'steps_trans',b'steps_diamond',b'Diamond')
need=r.need
def delta(spec):
    need(spec.count(OLD_OPEN)==1,'exact ambiguous open')
    fixed=spec.replace(OLD_OPEN,b'',1)
    for name in NAMES:
        pat=rb'(?<![A-Za-z0-9_.])'+name+rb'(?![A-Za-z0-9_])'
        fixed,n=re.subn(pat,QUAL+name,fixed)
        need(n>0,'missing namespace reference '+name.decode())
    fixed,n=re.subn(rb'(?<![A-Za-z0-9_.])Parallel087\.',QUAL,fixed)
    need(n==2,'existing explicit counterexample references')
    return fixed
def plan():
    old,st=base.plan();spec=(H/base.SPEC).read_bytes();corrected=delta(spec)
    need((H/SPEC).read_bytes()==corrected,'corrected spec identity')
    full=(H/base.FULL).read_bytes()
    need(full.count(spec)==1 and st[0]['source'].count(spec)==1,'unique spec segment')
    fixed=full.replace(spec,corrected,1)
    need(fixed==(H/FULL).read_bytes(),'corrected combined source')
    core=dict(st[0],source=st[0]['source'].replace(spec,corrected,1))
    meta=copy.deepcopy(old);meta.update(audit_revision='iota-1-namespace-hotfix-1',source_bytes=len(fixed),source_sha256=r.sha(fixed),previous_plan_sha256=r.sha(r.canonical(old)))
    meta['stages'][0].update(source_bytes=len(core['source']),source_sha256=r.sha(core['source']))
    return meta,[core]+st[1:]
def check():
    m,st=plan();base.prior_evidence.verify()
    return dict(version='0.8.8',audit_revision=m['audit_revision'],counts=m['counts'],source_sha256=m['source_sha256'],source_bytes=m['source_bytes'],stage_count=len(st),unchanged_stage_sources=70,changed_stages=['BinderCore'],repair='fully-qualified references only',theorem_statements_semantically_changed=0,native_iota_specification='UNVERIFIED',raw_confluence='NATIVE_PENDING_CLOSED_VALUES',pi_injectivity='NATIVE_PENDING_CLOSED_VALUES',typing_uniqueness='NATIVE_PENDING',root_beta_preservation='NATIVE_PENDING',general_raw_subject_reduction='UNPROVEN',python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')
def native(exe,timeout,state,receipt):
    # Keep base parser, verification, expected audit inventory and history unchanged.
    saved=base.plan
    # Capture plan before patching to avoid recursion.
    frozen=plan()
    try:
        base.plan=lambda:frozen
        return base.native(exe,timeout,state,receipt)
    finally:base.plan=saved
def probe_source():
    spec=(H/SPEC).read_bytes()
    names=re.findall(rb'^#print axioms ([A-Za-z_][A-Za-z0-9_]*)$',spec,re.M)
    groups=list(base.fixtures.groups())
    need(len(names)==35 and len(groups)==175,'probe inventory')
    expected=['SeedLeanFormal.Iota088.'+n.decode() for n in names]+[base.MARKER]
    chunks=[b'import BinderCore\n',spec,base.fixture_header()]
    for i,g in enumerate(groups,1):
        mark=f'SEEDLEAN088_PROBE_EXAMPLE_{i:03d}'
        chunks.extend([('#eval IO.println "'+mark+'"\n').encode(),g])
        expected.append(mark)
    chunks.append(base.fixture_footer());expected.append(base.FINAL)
    return b''.join(chunks),expected
def probe(exe,timeout,prior_state):
    need(type(timeout) is int and 1<=timeout<=base.MAX_NATIVE_TIMEOUT,'timeout must be 1..7200')
    base.prior_evidence.verify()
    core=prior_state.resolve()/'BinderCore.olean'
    need(core.is_file() and base.filehash(core)==base.prior_evidence.MODULE_SHA,'prior compiled core missing or hash mismatch; use native instead')
    exe=shutil.which(exe)
    if not exe:raise r.Abstain('Lean unavailable')
    exe=str(Path(exe).resolve())
    ver=subprocess.run([exe,'--version'],capture_output=True,timeout=min(30,timeout))
    need(ver.returncode==0 and ver.stdout.decode('utf8').strip()==base.prior_evidence.LEAN,'prior Lean version required')
    source,expected=probe_source()
    with tempfile.TemporaryDirectory(prefix='seedlean088_namespace_probe_') as tmp:
        src=Path(tmp)/'IotaProofAndFixtureProbe.lean';src.write_bytes(source)
        proc=subprocess.run([exe,str(src)],cwd=tmp,env=dict(os.environ,LEAN_PATH=str(core.parent)),capture_output=True,timeout=timeout)
        print((proc.stdout+b'\n'+proc.stderr).decode('utf8',errors='replace'))
        ax=base.parse_log(proc.returncode,proc.stdout,proc.stderr,expected)
    need(base.filehash(core)==base.prior_evidence.MODULE_SHA,'prior compiled core changed')
    return dict(proof_probe='ACCEPT',new_audits=len(ax),new_examples=175,native_iota_specification='UNVERIFIED',final_receipt_written=False)
def main():
    p=argparse.ArgumentParser(description=__doc__);s=p.add_subparsers(dest='cmd',required=True)
    s.add_parser('check')
    q=s.add_parser('probe');q.add_argument('--lean-exe',default='lean');q.add_argument('--timeout',type=int,default=1800);q.add_argument('--prior-state',type=Path,required=True)
    n=s.add_parser('native');n.add_argument('--lean-exe',default='lean');n.add_argument('--timeout',type=int,default=3600)
    n.add_argument('--state',type=Path,default=Path('windows_iota_v088_namespace_state'));n.add_argument('--receipt',type=Path,default=Path('windows_iota_v088_namespace.json'))
    t=s.add_parser('receipt');t.add_argument('path',type=Path)
    a=p.parse_args()
    try:
        if a.cmd=='check':out=check()
        elif a.cmd=='native':out=native(a.lean_exe,a.timeout,a.state,a.receipt)
        elif a.cmd=='probe':out=probe(a.lean_exe,a.timeout,a.prior_state)
        else:out=base.evidence(base.jsonload(a.path),*plan())
        print(json.dumps(out,sort_keys=True,indent=2));return 0
    except (r.Abstain,subprocess.TimeoutExpired,MemoryError,RecursionError) as ex:
        print('ABSTAIN:',ex,'; native iota UNVERIFIED');return 2
    except (r.Failure,ValueError,KeyError,TypeError,OSError,AttributeError) as ex:
        print('REJECT:',ex,'; native iota UNVERIFIED');return 1
if __name__=='__main__':sys.exit(main())
