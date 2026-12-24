"""Portable deterministic fixtures, separate timing / allocation / process-peak trials."""
import argparse
import gc
import gzip
import hashlib
import json
import platform
import statistics
import subprocess
import sys
import tempfile
import time
import tracemalloc
from pathlib import Path
import seedlean as s
import seedlean_dag as d
HERE=Path(__file__).resolve().parent

def rss():
    if sys.platform=='win32':
        import ctypes as c
        from ctypes import wintypes as w
        class Counters(c.Structure):
            _fields_=[('cb',w.DWORD),('PageFaultCount',w.DWORD)]+[(n,c.c_size_t) for n in ('PeakWorkingSetSize','WorkingSetSize','QuotaPeakPagedPoolUsage','QuotaPagedPoolUsage','QuotaPeakNonPagedPoolUsage','QuotaNonPagedPoolUsage','PagefileUsage','PeakPagefileUsage')]
        kernel=c.WinDLL('kernel32'); psapi=c.WinDLL('psapi'); kernel.GetCurrentProcess.restype=w.HANDLE
        psapi.GetProcessMemoryInfo.argtypes=[w.HANDLE,c.POINTER(Counters),w.DWORD]; psapi.GetProcessMemoryInfo.restype=w.BOOL
        x=Counters(); x.cb=c.sizeof(x)
        if not psapi.GetProcessMemoryInfo(kernel.GetCurrentProcess(),c.byref(x),x.cb): return None
        return int(x.PeakWorkingSetSize)
    try:
        import resource
        n=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        return n if sys.platform=='darwin' else n*1024
    except ImportError: return None

def parse_source(path):
    with open(path,encoding='utf-8') as f: return [s.declaration(x) for x in s.forms(f)]

def measure(fn,repeats,mem_repeats):
    q=fn(); del q; times=[]; peaks=[]; retained=[]
    for _ in range(repeats):
        gc.collect(); t=time.perf_counter_ns(); q=fn(); times.append((time.perf_counter_ns()-t)/1e6); del q
    for _ in range(mem_repeats):
        gc.collect(); tracemalloc.start()
        try:
            q=fn(); cur,peak=tracemalloc.get_traced_memory(); retained.append(cur); peaks.append(peak)
        finally: tracemalloc.stop()
        del q
    return {'median_ms':round(statistics.median(times),3),'median_traced_peak_B':int(statistics.median(peaks)),'median_traced_retained_B':int(statistics.median(retained))}

def worker(mode,path):
    baseline=rss()
    if mode=='source': q=s.load(path)
    elif mode=='dag': q=d.load(path)
    else: raise ValueError(mode)
    print(json.dumps({'startup_peak_B':baseline,'process_peak_B':rss(),'declarations':len(q.env)}))

def process_trials(mode,path,count):
    return [json.loads(subprocess.check_output([sys.executable,str(HERE/'benchmark_dag.py'),'--worker',mode,str(path)],text=True)) for _ in range(count)]

def fixture(src,path,repeats,mem_repeats):
    k=s.load(src); blob,q=d.pack(k); path.write_bytes(blob)
    assert k.env==q.env and k.total_steps==q.total_steps
    source_entries=parse_source(src); dag_entries,stats=d.read_dag(path)
    assert source_entries==dag_entries
    results={'source_bytes':src.stat().st_size,'dag_bytes':len(blob),'gzip_source_bytes':len(gzip.compress(src.read_bytes(),mtime=0)), 'gzip_dag_bytes':len(gzip.compress(blob,mtime=0)),**stats,'work_units_each':k.total_steps,'theorems':sum(x.kind=='theorem' for x in k.env.values()),'sha256':hashlib.sha256(blob).hexdigest(), 'source_stream_check':measure(lambda:s.load(src),repeats,mem_repeats),'dag_check':measure(lambda:d.load(path),repeats,mem_repeats),'source_parse_only':measure(lambda:parse_source(src),repeats,mem_repeats),'dag_decode_only':measure(lambda:d.read_dag(path),repeats,mem_repeats),'kernel_only_source_terms':measure(lambda:d.admit(source_entries),repeats,mem_repeats),'kernel_only_shared_terms':measure(lambda:d.admit(dag_entries),repeats,mem_repeats),'source_process_trials':process_trials('source',src,1),'dag_process_trials':process_trials('dag',path,1)}
    return results

def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--repeats',type=int,default=3); p.add_argument('--memory-repeats',type=int,default=3); p.add_argument('--worker',nargs=2); a=p.parse_args()
    if a.worker: worker(*a.worker); return
    if a.repeats<1 or a.memory_repeats<1: p.error('positive repeat counts required')
    with tempfile.TemporaryDirectory() as td:
        t=Path(td); tiny=t/'tiny.sl'; tiny.write_bytes(b'(def z Nat Nat.zero)\n')
        repeat=t/'repeated.sl'; repeat.write_bytes(''.join(f'(theorem repeat{i:04} (Pi P Prop (Pi h P P)) (lam P Prop (lam h P h)))\n' for i in range(512)).encode())
        chain=t/'chain.sl'; chain.write_bytes(('(def n0000 Nat Nat.zero)\n'+''.join(f'(def n{i:04} Nat (Nat.succ n{i-1:04}))\n' for i in range(1,512))).encode())
        files={'tiny':tiny,'demo':HERE/'demo.sl','arithmetic':HERE/'arithmetic.sl','add_comm':HERE/'add_comm.sl','repeated_512':repeat,'chain_512':chain}
        out={'python':platform.python_version(),'platform':platform.platform(),'timing_repeats':a.repeats,'memory_repeats':a.memory_repeats,'process_repeats':1,'method':'warm in-process timing; separate tracemalloc trials; kernel-only excludes prebuilt input terms; fresh child process peak includes interpreter/imports; no fingerprint reporting in timed checks; gzip is storage-only comparison','fixtures':{n:fixture(f,t/(n+'.sld'),a.repeats,a.memory_repeats) for n,f in files.items()}}
        print(json.dumps(out,indent=2))
if __name__=='__main__': main()
