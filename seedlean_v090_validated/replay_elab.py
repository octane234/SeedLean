"""Deterministic independent-process replays and scope-expansion control."""
import hashlib,json,subprocess,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent

def main():
    results={}; cli=[sys.executable,str(HERE/'seedlean_elab.py')]
    def call(args,code=0):
        q=subprocess.run(cli+list(map(str,args)),capture_output=True,text=True,timeout=90); assert q.returncode==code,(args,q.stdout,q.stderr); return (q.stdout+q.stderr).strip()
    with tempfile.TemporaryDirectory() as td:
        root=Path(td)
        for name in ('semantic_demo','arithmetic'):
            source=HERE/(name+'.sl5'); runs=[]
            for i in range(2):
                bundle=root/f'{name}{i}'; call(['compile',source,'-o',bundle]); runs.append({p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(bundle.iterdir())})
                for mode in ('full','disk'): call(['verify',source,bundle,'--mode',mode])
            assert runs[0]==runs[1]; results[name]={'two_clean_compiles':runs,'four_verify_replays':'PASS'}
        src=HERE/'scope_demo.sl5'; old=HERE/'scope_old.json'; new=HERE/'scope_expanded.json'; b=root/'scope'
        call(['compile',src,'--scope',old,'-o',b]); stale=call(['verify',src,b,'--scope',new],3); ambiguous=call(['compile',src,'--scope',new,'-o',root/'bad'],1); assert not (root/'bad').exists(); repaired=call(['compile',HERE/'scope_repaired.sl5','--scope',new,'-o',root/'repaired']); results['scope']={'old_receipt':stale,'new_elaboration':ambiguous,'repair':repaired}
    print(json.dumps(results,indent=2))
if __name__=='__main__': main()
