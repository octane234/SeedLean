"""Matched end-to-end, stage, process and normalization-proxy benchmarks."""
import argparse, json, platform, subprocess, sys, tempfile, hashlib
from pathlib import Path
from dataclasses import replace
import seedlean as s
import seedlean_dag as d
import seedlean_stream as m
import seedlean_meta as a
from benchmark_stream import source_for,rss
from benchmark_dag import measure
HERE=Path(__file__).resolve().parent

def dag_summary(path):
    k=d.load(path); return {'declarations':len(k.env),'theorems':sum(x.kind=='theorem' for x in k.env.values()),'work_units':k.total_steps}
def worker(mode,path):
    start=rss()
    if mode=='dag': result=dag_summary(path)
    elif mode=='v04': result=m.verify(path,fingerprints=False)
    else: result=a.verify(path,mode=mode,fingerprints=False)
    print(json.dumps({'startup_peak_B':start,'process_peak_B':rss(),'declarations':result['declarations']}))
def process(mode,path,repeats):
    return [json.loads(subprocess.check_output([sys.executable,str(HERE/'benchmark_meta.py'),'--worker',mode,str(path)],text=True,timeout=60)) for _ in range(repeats)]

def fixture(src,folder,name,args):
    k=s.load(src); dp=folder/(name+'.sld'); sp=folder/(name+'.sls'); dp.write_bytes(d.encode(k.env))
    payload=m.HEADER+m.u32(len(k.env))+b''.join(m.u32(len(b))+b for n,x in k.env.items() for b in [d.encode({n:x})]); sp.write_bytes(payload+hashlib.sha256(payload).digest())
    cc=a.Contract(); mc=m.Contract(); expected=k.total_steps
    methods={'dag':lambda:dag_summary(dp),'v04':lambda:m.verify(sp,mc,fingerprints=False),'full':lambda:a.verify(dp,cc,mode='full',fingerprints=False),'disk':lambda:a.verify(dp,cc,mode='disk',fingerprints=False),'auto':lambda:a.verify(dp,cc,mode='auto',fingerprints=False)}
    def preflight():
        with a.workspace(dp,cc) as p: return p.metrics()
    def meas(fn): return measure(fn,args.repeats,args.memory_repeats)
    results={key:fn() for key,fn in methods.items()}
    for r in results.values(): assert r['work_units']==expected and r['declarations']==len(k.env)
    old,new=results['v04'],results['disk']
    for key in ('dependency_edges','conservative_live_peak','conservative_live_expanded_peak','reloads','env_cache_peak_entries','env_cache_peak_expanded'): assert old[key]==new[key],(name,key)
    out={'source_bytes':src.stat().st_size,'dag_bytes':dp.stat().st_size,'v04_stream_bytes':sp.stat().st_size,'declarations':len(k.env),'work_units':expected,'theorems':results['dag']['theorems'],'metrics':{key:meas(fn) for key,fn in methods.items()},'preflight_summary':preflight(),'preflight_only':meas(preflight),'disk_counters':new,'auto_selected':results['auto']['mode'],'auto_estimate_B':results['auto']['full_estimate_B']}
    with a.workspace(dp,cc) as p:
        pr,pb=p.node_reads,p.node_read_bytes
        def check_prebuilt():
            p.node_reads,p.node_read_bytes=pr,pb
            return a.check_plan(p,cc,fingerprints=False)
        out['check_with_prebuilt_plan']=meas(check_prebuilt)
    entries=d.read_dag(dp)[0]
    def kernel_only():
        q=d.admit(entries); return {'declarations':len(q.env),'work_units':q.total_steps}
    out['kernel_only_prebuilt_terms']=meas(kernel_only)
    out['process_trials']={} if args.skip_process else {key:process(key,sp if key=='v04' else dp,args.process_repeats) for key in ('dag','v04','disk','auto')}
    if name=='arithmetic':
        out['cache_sweep']=[]
        for cap in (0,4,32,128):
            c=replace(cc,env_entries=cap); fn=lambda:a.verify(dp,c,mode='disk',fingerprints=False); r=fn(); assert r['work_units']==expected
            out['cache_sweep'].append({'capacity':cap,'measurement':meas(fn),'reloads':r['reloads'],'node_reads':r['node_reads'],'reload_bytes':r['reload_bytes'],'peak_entries':r['env_cache_peak_entries']})
        term=s.term(next(s.forms(['(add (Nat.succ (Nat.succ Nat.zero)) (Nat.succ (Nat.succ (Nat.succ Nat.zero))))'])))
        def normalize():
            k.budget=s.Budget(); v=k.whnf(term); return v,k.budget.used
        v,units=normalize(); assert v[0]=='a' and v[1]==s.const('Nat.succ')
        out['whnf_probe']={'expression':'add 2 3','head_result':s.pretty(v),'logical_work':units,'measurement':meas(normalize)}
    return out

def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--worker',nargs=2); p.add_argument('--fixture',action='append'); p.add_argument('--skip-process',action='store_true'); p.add_argument('--group',choices=('all','library','scale'),default='all'); p.add_argument('--max-scale',type=int,default=512); p.add_argument('--min-scale',type=int,default=128); p.add_argument('--repeats',type=int,default=3); p.add_argument('--memory-repeats',type=int,default=2); p.add_argument('--process-repeats',type=int,default=1); args=p.parse_args()
    if args.worker: worker(*args.worker); return
    if min(args.repeats,args.memory_repeats,args.process_repeats)<1: p.error('positive repeat counts required')
    out={'python':platform.python_version(),'platform':platform.platform(),'timing_repeats':args.repeats,'memory_repeats':args.memory_repeats,'process_repeats':0 if args.skip_process else args.process_repeats,'method':'matched summary outputs, no fingerprints in timed trials; separate timing/tracemalloc; preflight includes SQLite/snapshot setup and cleanup, returns summary; prebuilt-plan checking excludes already allocated metadata; kernel-only excludes prebuilt terms; isolated WHNF is a proxy, not an additive breakdown; process high-water includes interpreter/imports and SQLite native buffers, all paths use same benchmark driver; node reads count logical records not physical I/O','fixtures':{}}
    with tempfile.TemporaryDirectory() as td:
        folder=Path(td); fixtures={n:HERE/(n+'.sl') for n in ('demo','arithmetic','add_comm')} if args.group!='scale' else {}
        if args.group!='library':
            for n in (128,512,2048):
                if args.min_scale<=n<=args.max_scale:
                    for kind in ('repeat','chain','fanout'):
                        name=f'{kind}_{n}'; path=folder/(name+'.sl'); path.write_bytes(source_for(kind,n).encode()); fixtures[name]=path
        for name,src in fixtures.items():
            if args.fixture and name not in args.fixture: continue
            print('benchmark '+name,file=sys.stderr,flush=True); out['fixtures'][name]=fixture(src,folder,name,args)
    print(json.dumps(out,indent=2))
if __name__=='__main__': main()
