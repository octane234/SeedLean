"""Separate end-to-end, stage-inclusive, native source and process measurements.
Inputs are pre-existing files. Native Lean execution is not part of Python trials.
"""
import argparse,gc,json,os,platform,statistics,subprocess,sys,tempfile,time,tracemalloc,zlib
from pathlib import Path
import seedlean_refine_stream as x, seedlean_refine as r, benchmark_refine as old, seedlean_dag as dag

def measure(fn,reps):
    times=[]; peaks=[]
    for _ in range(reps):
        gc.collect(); t=time.perf_counter_ns(); fn(); times.append((time.perf_counter_ns()-t)/1e6)
        gc.collect(); tracemalloc.start()
        try: fn(); peaks.append(tracemalloc.get_traced_memory()[1])
        finally: tracemalloc.stop()
    return {'median_ms':statistics.median(times),'median_peak_B':statistics.median(peaks),'time_trials_ms':times,'peak_trials_B':peaks}

def run(name,reps,processes=True,cache_sweep=True):
    p,t=old.fixture(name)
    with tempfile.TemporaryDirectory() as td:
        td=Path(td); legacy=td/'trace.slr'; wire=td/'trace.srx'; parent=td/'parent.sld'; parent.write_bytes(p)
        tr=r.generate(p,t); legacy.write_bytes(r.encode(tr)); x.pack(p,tr,wire,t); del tr; gc.collect()
        stats=x.verify(p,wire,t); base=r.verify(p,r.decode(legacy.read_bytes()),t,dual=False)
        assert (stats['rules'],stats['fingerprints'],stats['replay_work'])==(base['rules'],base['fingerprints'],base['replay_work'])
        def full(): return r.verify(parent.read_bytes(),r.decode(legacy.read_bytes()),t,dual=False)
        def stream(): return x.verify(parent.read_bytes(),wire,t)
        def oldsource():
            b,_=r.formal_source(parent.read_bytes(),r.decode(legacy.read_bytes()),t); (td/'old.lean').write_bytes(b); (td/'old.lean').unlink()
        def newsource():
            a=x.source(parent.read_bytes(),wire,td/'new.lean',t); (td/'new.lean').unlink(); return a
        def pack():
            x.pack(parent.read_bytes(),r.decode(legacy.read_bytes()),td/'pack.srx',t); (td/'pack.srx').unlink()
        stages={'full_replay':measure(full,reps),'stream_replay':measure(stream,reps),'pack_legacy_to_stream':measure(pack,reps)}
        src=newsource(); stages['full_source']=measure(oldsource,reps); stages['stream_source']=measure(newsource,reps)
        # Trace starts before opening index, then reset_peak retains the live plan in measurement.
        gc.collect(); tracemalloc.start()
        try:
            idx=x.open_index(wire,td/'stage.db'); resident,prepeak=tracemalloc.get_traced_memory(); tracemalloc.reset_peak()
            try: x.replay_index(p,idx,t); checked,checkpeak=tracemalloc.get_traced_memory(); tracemalloc.reset_peak();
            finally: idx.close()
        finally: tracemalloc.stop()
        sweeps=[]
        if cache_sweep:
            for c in (0,4,16,32,64):
                a=x.verify(p,wire,t,capacity=c); m=measure(lambda:x.verify(parent.read_bytes(),wire,t,capacity=c),1); sweeps.append({'capacity':c,'stats':a['premise_cache'],'peak_entries':a['premise_cache_peak'],**m})
        result={'legacy_bytes':legacy.stat().st_size,'stream_bytes':wire.stat().st_size,'legacy_raw_bytes':len(zlib.decompress(legacy.read_bytes()[4:-32])),'stream_raw_bytes':len(zlib.decompress(wire.read_bytes()[4:-32])),'selected_bytes':len(dag.encode(dict(r.selected(p,t)))),'lean_source_bytes':src['source_bytes'],'lean_source_sha256':src['source_sha256'],'stats':{k:v for k,v in stats.items() if k not in ('fingerprints','rules')},'stages':stages,'plan_profile':{'resident_after_index_B':resident,'preflight_peak_B':prepeak,'checking_peak_including_index_B':checkpeak,'resident_after_check_B':checked},'cache_sweep':sweeps}
        if processes:
            result['fresh_process']={mode:json.loads(subprocess.check_output([sys.executable,__file__,'--worker',mode,str(parent),str(legacy if mode=='full' else wire),json.dumps(t)],timeout=120)) for mode in ('full','stream')}
        return result

def main():
    a=argparse.ArgumentParser(); a.add_argument('--fixture',choices=['identity','demo','add_comm','arithmetic','repeat_128','repeat_512'],default='arithmetic'); a.add_argument('--repeats',type=int,default=3); a.add_argument('--skip-process',action='store_true'); a.add_argument('--skip-cache-sweep',action='store_true'); a.add_argument('--worker',nargs=4); a=a.parse_args()
    if a.worker:
        mode,parent,trace,targets=a.worker; baseline=old.rss(); p=Path(parent).read_bytes(); t=json.loads(targets)
        if mode=='full': r.verify(p,r.decode(Path(trace).read_bytes()),t,dual=False)
        else: x.verify(p,trace,t)
        print(json.dumps({'before':baseline,'after':old.rss(),'note':'process high-water includes imports and allocator overhead'})); return
    if not 1<=a.repeats<=10: raise SystemExit('repeats must be 1..10')
    print(json.dumps({'version':x.VERSION,'fixture':a.fixture,'python':platform.python_version(),'platform':platform.platform(),'repeats':a.repeats,'native_lean':'UNMEASURED','method':'separate timing and tracemalloc trials, include file read/index/replay; SQLite native allocations not traced; stage profile retains index; cache sweeps single trial','result':run(a.fixture,a.repeats,not a.skip_process,not a.skip_cache_sweep)},indent=2,sort_keys=True))
if __name__=='__main__': main()
