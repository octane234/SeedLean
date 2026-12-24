"""Reproducible staged comparisons; timed checks exclude fingerprints equally."""
import argparse, hashlib, json, platform, subprocess, sys, tempfile
from dataclasses import replace
from pathlib import Path
import seedlean as s
import seedlean_dag as d
import seedlean_stream as m
from benchmark_dag import measure,rss as portable_rss

def rss():
    # Linux ru_maxrss can carry an inherited high-water floor across exec.
    if sys.platform.startswith("linux"):
        with open("/proc/self/status") as f:
            for line in f:
                if line.startswith("VmHWM:"): return int(line.split()[1])*1024
    return portable_rss()
HERE=Path(__file__).resolve().parent

def source_for(kind,n):
    if kind=='repeat': return ''.join(f'(theorem r{i:05} (Pi P Prop (Pi h P P)) (lam P Prop (lam h P h)))\n' for i in range(n))
    if kind=='chain': return '(def T00000 (Sort 1) Nat)\n'+''.join(f'(def T{i:05} (Sort 1) T{i-1:05})\n' for i in range(1,n-1))+f'(def z T{n-2:05} Nat.zero)\n'
    if kind=='fanout':
        w=n//4
        return ''.join(f'(def T{i:05} (Sort 1) Nat)\n' for i in range(w))+''.join(f'(def z{i:05} T{i%w:05} Nat.zero)\n' for i in range(n-w))
    raise ValueError(kind)

def worker(mode,path,cap):
    start=rss()
    if mode=='dag': q=d.load(path); count=len(q.env)
    else: q=m.verify(path,replace(m.Contract(),env_entries=int(cap)),fingerprints=False); count=q['declarations']
    print(json.dumps({'startup_peak_B':start,'process_peak_B':rss(),'declarations':count}))
def process(mode,path,cap):
    return json.loads(subprocess.check_output([sys.executable,str(HERE/'benchmark_stream.py'),'--worker',mode,str(path),str(cap)],text=True))

def evaluate(name,src,folder,args):
    k=s.load(src); dp=folder/(name+'.sld'); sp=folder/(name+'.sls')
    dp.write_bytes(d.encode(k.env)); m.write_stream(k.env,sp)
    c=replace(m.Contract(),env_entries=args.cache)
    expected={n:s.statement_digest(k,n) for n,x in k.env.items() if x.kind=='theorem'}
    r=m.verify(sp,c); assert r['fingerprints']==expected and r['work_units']==k.total_steps
    def preflight():
        with open(sp,'rb') as f,tempfile.TemporaryFile() as tmp: return m.plan_stream(f,tmp,c)
    def meas(fn): return measure(fn,args.repeats,args.memory_repeats)
    with open(sp,'rb') as f,tempfile.TemporaryFile() as tmp:
        plan=m.plan_stream(f,tmp,c)
        raw={'text_bytes':src.stat().st_size,'dag_bytes':dp.stat().st_size,'stream_bytes':sp.stat().st_size,'stream_sha256':hashlib.sha256(sp.read_bytes()).hexdigest(), 'declarations':len(k.env),'theorems':len(expected),'work_units':k.total_steps,'max_frame_bytes':max(f.length for f in plan.frames),'max_frame_unique_nodes':max(f.nodes for f in plan.frames), 'plan':{'edges':plan.direct_edges,'live_peak':plan.max_live,'live_expanded_peak':plan.max_live_expanded}, 'source':meas(lambda:s.load(src)), 'dag':meas(lambda:d.load(dp)), 'stream':meas(lambda:m.verify(sp,c,fingerprints=False)), 'preflight_only':meas(preflight), 'check_with_prebuilt_plan':meas(lambda:m.verify_plan(tmp,plan,c,fingerprints=False)), 'stream_counters':m.verify(sp,c,fingerprints=False), 'dag_process':process('dag',dp,args.cache),'stream_process':process('stream',sp,args.cache)}
    if name=='arithmetic' or (not args.quick and name in ('fanout_512','chain_512')):
        raw['cache_sweep']=[]
        for cap in (0,4,32,128):
            for policy in ('live','lru'):
                cc=replace(c,env_entries=cap); fn=lambda:m.verify(sp,cc,policy,fingerprints=False)
                z=fn(); assert z['work_units']==k.total_steps
                raw['cache_sweep'].append({'capacity':cap,'policy':policy,'measurement':meas(fn),'reloads':z['reloads'],'reload_bytes':z['reload_bytes'],'cache_peak':z['env_cache_peak_entries'],'dead_evictions':z['dead_evictions']})
    if name=='arithmetic':
        raw['infer_sweep']=[]
        for cap in (0,16,64,256):
            cc=replace(c,infer_entries=cap); fn=lambda:m.verify(sp,cc,fingerprints=False); z=fn(); assert z['work_units']==k.total_steps
            raw['infer_sweep'].append({'capacity':cap,'measurement':meas(fn),'hits':z['infer_cache_hits'],'saved_logical_work':z['saved_infer_work'],'reloads':z['reloads'],'cache_peak_expanded':z['infer_cache_peak_expanded']})
    return raw

def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--worker',nargs=3); p.add_argument('--repeats',type=int,default=3); p.add_argument('--memory-repeats',type=int,default=2); p.add_argument('--cache',type=int,default=32); p.add_argument('--max-scale',type=int,default=2048); p.add_argument('--min-scale',type=int,default=128); p.add_argument('--quick',action='store_true',help='omit synthetic cache sweeps'); p.add_argument('--group',choices=('all','library','scale'),default='all'); a=p.parse_args()
    if a.worker: worker(*a.worker); return
    if min(a.repeats,a.memory_repeats,a.max_scale)<1 or a.cache<0: p.error('invalid benchmark counts')
    with tempfile.TemporaryDirectory() as td:
        folder=Path(td); fixtures={n:HERE/(n+'.sl') for n in ('demo','arithmetic','add_comm')} if a.group!='scale' else {}
        if a.group!='library':
            for n in (128,512,2048):
                if not a.min_scale<=n<=a.max_scale: continue
                for kind in ('repeat','chain','fanout'):
                    name=f'{kind}_{n}'; path=folder/(name+'.sl'); path.write_bytes(source_for(kind,n).encode()); fixtures[name]=path
        out={'python':platform.python_version(),'platform':platform.platform(),'timing_repeats':a.repeats,'memory_repeats':a.memory_repeats,'process_repeats':1,'rss_method':'Linux /proc/self/status VmHWM; Windows PeakWorkingSetSize; other platforms portable ru_maxrss','cache_capacity':a.cache,'method':'separate warm timing and tracemalloc trials; no fingerprints in timed checks; preflight includes disk snapshot and structural decoding; check_with_prebuilt_plan excludes allocation of plan and disk snapshot; RSS fresh child incl imports; peak RSS is a high-water mark, not additive; source and DAG retain environments, stream returns summary only; stage peaks not additive; logical work excludes decoding and cache overhead','fixtures':{}}
        for name,src in fixtures.items():
            print('benchmark '+name,file=sys.stderr,flush=True); out['fixtures'][name]=evaluate(name,src,folder,a)
        print(json.dumps(out,indent=2))
if __name__=='__main__': main()
