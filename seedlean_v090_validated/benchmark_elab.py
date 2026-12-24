"""Reproducible separate compilation, replay, and checker-only measurements."""
import argparse,json,platform,subprocess,sys,tempfile
from pathlib import Path
import seedlean as s,seedlean_dag as d,seedlean_elab as e,seedlean_meta as m
from benchmark_dag import measure
from benchmark_stream import rss
HERE=Path(__file__).resolve().parent

def run(mode,path):
    if mode=='compile': return e.compile_source(path.read_bytes())
    if mode=='dag': return m.verify(path,mode='full')
    if mode=='disk': return m.verify(path,mode='disk')
    raise ValueError(mode)
def worker(mode,path):
    before=rss(); result=run(mode,Path(path)); print(json.dumps({'startup_peak_B':before,'process_peak_B':rss()}))
def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--worker',nargs=2); p.add_argument('--repeats',type=int,default=3); p.add_argument('--memory-repeats',type=int,default=2); p.add_argument('--process-repeats',type=int,default=1); p.add_argument('--fixture',action='append'); p.add_argument('--max-scale',type=int,default=512); a=p.parse_args()
    if a.worker: worker(*a.worker); return
    if min(a.repeats,a.memory_repeats)<1 or a.process_repeats<0: p.error('invalid repeats')
    out={'python':platform.python_version(),'platform':platform.platform(),'timing_repeats':a.repeats,'memory_repeats':a.memory_repeats,'process_repeats':a.process_repeats,'method':'compile includes source read, parse, typed elaboration, kernel admission, binary recheck, text and receipt serialization; returns core/DAG/receipt in memory; replay re-elaborates and compares prebuilt inputs; DAG/disk verify only includes fingerprint reporting and returns summary; process high water includes interpreter/imports; traced memory omits native allocations; stages and return objects differ, not additive','fixtures':{}}
    with tempfile.TemporaryDirectory() as td:
        root=Path(td); fixtures={n: (HERE/(n+'.sl5')).read_bytes() for n in ('semantic_demo','arithmetic')}
        for n in (128,512):
            if n<=a.max_scale: fixtures[f'repeat_{n}']=''.join(f'theorem r{i:05} (P : Prop) (h : P) : P := by exact h\n' for i in range(n)).encode()
        for name,raw in fixtures.items():
            if a.fixture and name not in a.fixture: continue
            print('benchmark '+name,file=sys.stderr,flush=True); src=root/(name+'.sl5'); src.write_bytes(raw); core,blob,r=e.compile_source(raw); bp=root/(name+'.sld'); bp.write_bytes(blob)
            pins={x['name']:x['statement_sha256'] for x in r['records'] if 'statement_sha256' in x}
            for mode in ('full','disk'): assert m.verify(bp,mode=mode,pins=pins)['fingerprints']==pins
            methods={'compile':lambda:run('compile',src),'replay_prebuilt':lambda:e.verify_bundle(raw,None,e.Limits(),core,blob,r),'dag_verify':lambda:run('dag',bp),'disk_verify':lambda:run('disk',bp)}
            row={'declarations':len(r['records']),'theorems':len(pins),'surface_bytes':len(raw),'canonical_core_bytes':len(core),'dag_bytes':len(blob),'receipt_bytes':len(e.canonical(r))+1,'kernel_work':sum(x['kernel_work'] for x in r['records']),'elaboration_work':sum(x['elaboration_work'] for x in r['records']),'dag_sha256':e.digest(blob),'measurements':{key:measure(fn,a.repeats,a.memory_repeats) for key,fn in methods.items()},'process_trials':{mode:[json.loads(subprocess.check_output([sys.executable,str(HERE/'benchmark_elab.py'),'--worker',mode,str(path)],text=True,timeout=90)) for _ in range(a.process_repeats)] for mode,path in [('compile',src),('dag',bp),('disk',bp)]}}
            out['fixtures'][name]=row
    print(json.dumps(out,indent=2))
if __name__=='__main__': main()
