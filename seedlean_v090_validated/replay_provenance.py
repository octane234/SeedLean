"""Deterministic clean-process proof and provenance replays."""
import hashlib,json,subprocess,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
CLI=[sys.executable,str(HERE/'seedlean_provenance.py')]
def call(args,code=0):
    q=subprocess.run(CLI+list(map(str,args)),capture_output=True,text=True,timeout=90); assert q.returncode==code,(args,q.stdout,q.stderr); return (q.stdout+q.stderr).strip()
def hashes(path): return {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(path.iterdir())}
def main():
    results={}
    with tempfile.TemporaryDirectory() as td:
        root=Path(td)
        for name in ('semantic_demo','arithmetic'):
            src=HERE/(name+'.sl5'); runs=[]
            for i in range(2):
                out=root/f'{name}{i}'; call(['compile',src,'-o',out]); runs.append(hashes(out));
                for mode in ('full','disk'): call(['verify',src,out,'--mode',mode])
            assert runs[0]==runs[1]; results[name]={'two_compiles':runs,'four_verifies':'PASS'}
        assert results['arithmetic']['two_compiles'][0]['certificate.sld']==hashlib.sha256((HERE/'arithmetic.sld').read_bytes()).hexdigest()
        source=HERE/'scope_demo.sl5'; oldscope=HERE/'scope_old.json'; new_scope=HERE/'scope_expanded.json'; repaired=HERE/'scope_repaired.sl5'; old=root/'old'; call(['compile',source,'--scope',oldscope,'-o',old])
        stale=call(['verify',source,old,'--scope',new_scope],3); bad=root/'bad'; amb=call(['revise',source,source,old,'--old-scope',oldscope,'--scope',new_scope,'-o',bad],1); assert not bad.exists()
        revisions=[]
        for i in range(2):
            out=root/f'repaired{i}'; call(['revise',repaired,source,old,'--old-scope',oldscope,'--scope',new_scope,'--audit','-o',out]); call(['verify',repaired,out,'--scope',new_scope,'--mode','disk']); revisions.append(hashes(out)); r=json.loads((out/'revision.json').read_bytes()); assert r['reused']==2 and r['reelaborated']==1
        assert revisions[0]==revisions[1]; results['scope']={'stale':stale,'ambiguity':amb,'two_audited_repairs':revisions,'reuse':2,'reelaborated':1}
        transport=root/'transport'; call(['compile',HERE/'transport_demo.sl5','-o',transport]); tr=json.loads(call(['transport',transport/'certificate.sld',HERE/'transport_contract.json'])); al=json.loads(call(['alternatives',transport/'certificate.sld','formal_step','alternate','dependent_alt','back'])); rep=json.loads(call(['repair',HERE/'repair_demo.json'])); results['contracts']={'transport':tr,'alternatives':al,'repair':rep}
    print(json.dumps(results,indent=2,sort_keys=True))
if __name__=='__main__': main()
