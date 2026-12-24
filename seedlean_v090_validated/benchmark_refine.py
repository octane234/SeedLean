"""Reproducible separate timing, traced allocation and storage trials for v0.7.1."""
import argparse,gc,gzip,json,platform,statistics,sys,time,tracemalloc,subprocess
from pathlib import Path
import seedlean_refine as r, seedlean as s, seedlean_dag as dag
H=Path(__file__).resolve().parent

def fixture(name):
    if name=='demo': return (H/'demo.sld').read_bytes(),()
    if name in ('arithmetic','add_comm'): return (H/'arithmetic.sld').read_bytes(),('add_comm',) if name=='add_comm' else ()
    if name=='identity': return (H/'demo.sld').read_bytes(),('identity',)
    n=int(name.split('_')[1]); typ=('p',('s',0),('p',('v',0),('v',1))); val=('l',('s',0),('l',('v',0),('v',0)))
    return dag.encode({f'proof{i}':s.Decl('theorem',typ,val) for i in range(n)}),()

def measure(fn,reps):
    times=[]; peaks=[]
    for _ in range(reps):
        gc.collect(); t=time.perf_counter_ns(); fn(); times.append((time.perf_counter_ns()-t)/1e6)
        gc.collect(); tracemalloc.start()
        try: fn(); _,peak=tracemalloc.get_traced_memory(); peaks.append(peak)
        finally: tracemalloc.stop()
    return {'median_ms':statistics.median(times),'median_peak_B':statistics.median(peaks),'time_trials_ms':times,'peak_trials_B':peaks}

def rss():
    if sys.platform.startswith('linux'):
        data={a.split(':')[0]:a.split(':')[1].strip() for a in Path('/proc/self/status').read_text().splitlines() if ':' in a}
        return {'resident_B':int(data['VmRSS'].split()[0])*1024,'peak_B':int(data['VmHWM'].split()[0])*1024}
    if sys.platform=='win32':
        import ctypes as c
        from ctypes import wintypes as w
        class C(c.Structure): _fields_=[('cb',w.DWORD),('PageFaultCount',w.DWORD)]+[(k,c.c_size_t) for k in ('PeakWorkingSetSize','WorkingSetSize','QuotaPeakPagedPoolUsage','QuotaPagedPoolUsage','QuotaPeakNonPagedPoolUsage','QuotaNonPagedPoolUsage','PagefileUsage','PeakPagefileUsage')]
        v=C(); v.cb=c.sizeof(v); c.windll.kernel32.GetCurrentProcess.restype=w.HANDLE; h=c.windll.kernel32.GetCurrentProcess(); api=c.windll.psapi.GetProcessMemoryInfo; api.argtypes=[w.HANDLE,c.POINTER(C),w.DWORD]
        if not api(h,c.byref(v),v.cb): return None
        return {'resident_B':v.WorkingSetSize,'peak_B':v.PeakWorkingSetSize}
    return None

def run(name,reps,processes):
    p,t=fixture(name); tr=r.generate(p,t); wide=r.generate(p,t,prune=False); b=r.encode(tr); sel=dag.encode(dict(r.selected(p,t))); result=r.verify(p,tr,t,dual=False)
    # Inputs p and b pre-exist for replay; generation includes proof construction, pruning, encoding.
    fns={'kernel':lambda:dag.admit(dag.decode(sel)[0]),'generation':lambda:r.encode(r.generate(p,t)),
         'replay':lambda:r.verify(p,r.decode(b),t,dual=False),'dual':lambda:r.verify(p,r.decode(b),t),
         'compare':lambda:r.compare_operations(p,r.decode(b),t)}
    out={'selected_certificate_bytes':len(sel),'parent_bytes':len(p),'unpruned_rows':sum(len(g[-1]) for g in wide['groups']),'pruned_rows':result['rows'],'unique_terms':result['unique_terms'],'raw_json_bytes':len(r.canonical(tr)),'unpruned_slr_bytes':len(r.encode(wide)),'slr_bytes':len(b),'gzip_json_bytes':len(gzip.compress(r.canonical(tr),mtime=0)),'replay_work':result['replay_work'],'stages':{k:measure(v,reps) for k,v in fns.items()}}
    if name in ('identity','demo','add_comm','arithmetic'):
        src,audits=r.formal_source(p,tr,t); out['lean_source_bytes']=len(src); out['lean_new_source_bytes']=len(src)-(H/'SeedLean07_FormalAudit_v2.lean').stat().st_size; out['formal_source']=measure(lambda:r.formal_source(p,tr,t),reps)
    if processes:
        out['fresh_process']={mode:json.loads(subprocess.check_output([sys.executable,__file__,'--worker',name,mode],timeout=120)) for mode in ('kernel','generation','replay')}
    return out

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--fixture',choices=['identity','demo','add_comm','arithmetic','repeat_128','repeat_512']); ap.add_argument('--repeats',type=int,default=3); ap.add_argument('--skip-process',action='store_true'); ap.add_argument('--worker',nargs=2); a=ap.parse_args()
    if a.worker:
        name,mode=a.worker; before=rss(); p,t=fixture(name)
        if mode=='kernel': fn=lambda:dag.admit(r.selected(p,t))
        elif mode=='generation': fn=lambda:r.encode(r.generate(p,t))
        else:
            b=r.encode(r.generate(p,t)); fn=lambda:r.verify(p,r.decode(b),t,dual=False)
        baseline=rss(); fn(); after=rss(); print(json.dumps({'startup':before,'before_stage':baseline,'after_stage':after,'note':'process high-water includes startup and earlier input preparation'})); return
    if not 1<=a.repeats<=10: ap.error('repeats must be 1..10')
    names=[a.fixture] if a.fixture else ['identity','demo','add_comm','arithmetic','repeat_128','repeat_512']
    print(json.dumps({'python':sys.version.split()[0],'platform':platform.platform(),'repeats':a.repeats,'native':'UNMEASURED','method':'separate untraced timing and tracemalloc trials; prebuilt input bytes excluded; process high-water not stage-exclusive','fixtures':{n:run(n,a.repeats,not a.skip_process) for n in names}},indent=2,sort_keys=True))
if __name__=='__main__': main()
