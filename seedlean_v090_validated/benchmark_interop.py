"""Repeatable bridge stage timing/allocations, with fresh process RSS where available."""
import argparse, json, sys, platform, time, tracemalloc, statistics, subprocess, os
from pathlib import Path
import seedlean as s, seedlean_dag as d, seedlean_interop as b, reference_interop as r
HERE=Path(__file__).resolve().parent

def workload(name):
    if name in ('demo','arithmetic','add_comm'): return (HERE/(name+'.sld')).read_bytes()
    count=int(name.split('_')[1]); k=s.Kernel(); t=s.pi(s.sort(0),s.pi(s.var(0),s.var(1))); v=s.lam(s.sort(0),s.lam(s.var(0),s.var(0)))
    for i in range(count): k.add('repeat_'+str(i),s.Decl('theorem',t,v))
    return d.encode(k.env)

def measure(fn,n):
    ts=[]; ps=[]; retained=[]
    for _ in range(n):
        t=time.perf_counter_ns(); result=fn(); ts.append((time.perf_counter_ns()-t)/1e6); del result
    for _ in range(n):
        tracemalloc.start()
        try:
            result=fn(); cur,peak=tracemalloc.get_traced_memory(); ps.append(peak); retained.append(cur); del result
        finally: tracemalloc.stop()
    return dict(median_ms=statistics.median(ts),median_traced_peak_B=statistics.median(ps),median_traced_retained_B=statistics.median(retained))

def rss():
    if sys.platform=='win32':
        import ctypes
        from ctypes import wintypes
        class PMC(ctypes.Structure):
            _fields_=[('cb',wintypes.DWORD),('PageFaultCount',wintypes.DWORD)]+[(x,ctypes.c_size_t) for x in ('PeakWorkingSetSize','WorkingSetSize','QuotaPeakPagedPoolUsage','QuotaPagedPoolUsage','QuotaPeakNonPagedPoolUsage','QuotaNonPagedPoolUsage','PagefileUsage','PeakPagefileUsage')]
        getproc=ctypes.windll.kernel32.GetCurrentProcess; getproc.restype=wintypes.HANDLE
        query=ctypes.windll.psapi.GetProcessMemoryInfo; query.argtypes=[wintypes.HANDLE,ctypes.POINTER(PMC),wintypes.DWORD]; query.restype=wintypes.BOOL
        v=PMC(); v.cb=ctypes.sizeof(v)
        if not query(getproc(),ctypes.byref(v),v.cb): return None
        return v.PeakWorkingSetSize
    import resource
    x=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return x if sys.platform=='darwin' else x*1024

def run_one(name,repeats,process):
    raw=workload(name); k,nd,lean,receipt=b.prepare(raw); entries=list(k.env.items()); data=dict(dag_bytes=len(raw),ndjson_bytes=len(nd),lean_source_bytes=len(lean),receipt_bytes=len(receipt),theorems=len(b.fingerprints(k)),declarations=len(entries),kernel_work_units=k.total_steps,oracle_units=r.Oracle().check_entries(entries),dag_sha256=b.sha(raw),ndjson_sha256=b.sha(nd),lean_source_sha256=b.sha(lean))
    stages={'dag_check':lambda:d.admit(d.decode(raw)[0]),'ndjson_write_prebuilt':lambda:b.Writer().emit(k),'ndjson_import':lambda:b.Reader(True).parse(nd),'lean_render_prebuilt':lambda:b.lean_source(k),'full_prepare':lambda:b.prepare(raw),'independent_oracle_prebuilt':lambda:r.Oracle().check_entries(entries)}
    for stage,fn in stages.items(): data[stage]=measure(fn,repeats)
    if process:
        for stage in ('dag_check','full_prepare'):
            out=subprocess.check_output([sys.executable,__file__,'--child',name,stage],text=True); data[stage+'_process']=json.loads(out)
    return data

def main():
    p=argparse.ArgumentParser(); p.add_argument('--repeats',type=int,default=3); p.add_argument('--fixture',choices=['demo','arithmetic','add_comm','repeat_128','repeat_512']); p.add_argument('--skip-process',action='store_true'); p.add_argument('--child',nargs=2); a=p.parse_args()
    if a.child:
        raw=workload(a.child[0]); start=rss(); result=d.admit(d.decode(raw)[0]) if a.child[1]=='dag_check' else b.prepare(raw); print(json.dumps({'pre_stage_peak_B':start,'process_peak_B':rss()})); return
    assert a.repeats>0
    names=[a.fixture] if a.fixture else ['demo','arithmetic','add_comm','repeat_128','repeat_512']
    print(json.dumps({'platform':platform.platform(),'python':sys.version.split()[0],'repeats':a.repeats,'method':'Separate warm timing and tracemalloc trials. Prebuilt stages exclude input environment allocations. RSS fresh-process high-water includes interpreter and fixture loading; one trial. No Lean timings: native execution unverified.','fixtures':{n:run_one(n,a.repeats,not a.skip_process) for n in names}},indent=2,sort_keys=True))
if __name__=='__main__': main()
