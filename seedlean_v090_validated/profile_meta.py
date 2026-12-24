"""Plan residency and targeted 2,048-declaration scaling, separate from timed trials."""
import argparse, gc, json, platform, tempfile, tracemalloc
from pathlib import Path
import seedlean as s
import seedlean_dag as d
import seedlean_meta as a
from benchmark_stream import source_for
from benchmark_dag import measure
HERE=Path(__file__).resolve().parent

def profile(path,c):
    gc.collect(); tracemalloc.start()
    try:
        with a.workspace(path,c) as p:
            live,prepeak=tracemalloc.get_traced_memory(); pm=p.metrics(); tracemalloc.reset_peak()
            r=a.check_plan(p,c,fingerprints=False); checklive,checkpeak=tracemalloc.get_traced_memory()
        del p # context manager closes disk state; this removes caller's plan reference
        gc.collect(); final,_=tracemalloc.get_traced_memory()
    finally: tracemalloc.stop()
    return {'plan_live_traced_B':live,'preflight_peak_B':prepeak,'check_peak_including_plan_B':checkpeak,'check_end_including_plan_B':checklive,'post_cleanup_traced_B':final,'plan_payload':pm,'work_units':r['work_units'],'reloads':r['reloads']}

def main():
    ap=argparse.ArgumentParser(description=__doc__); ap.add_argument('--max-scale',type=int,default=2048); ap.add_argument('--large-only',action='store_true'); args=ap.parse_args(); c=a.Contract()
    out={'python':platform.python_version(),'platform':platform.platform(),'method':'single trial; trace starts before workspace; check peak after reset includes allocated plan, not incremental allocations; disk/native buffers not included; targeted 2048 timing and peak separate trials; all outputs summaries','fixtures':{}}
    with tempfile.TemporaryDirectory() as td:
        root=Path(td); fixtures={} if args.large_only else {n:HERE/(n+'.sld') for n in ('demo','arithmetic','add_comm')}
        for n in (128,512,2048):
            if n>args.max_scale or (args.large_only and n!=2048): continue
            for kind in ('repeat','chain','fanout'):
                name=f'{kind}_{n}'; path=root/(name+'.sld'); env=dict(s.declaration(x) for x in s.forms(source_for(kind,n).splitlines())); path.write_bytes(d.encode(env)); fixtures[name]=path
        for name,path in fixtures.items():
            print('profile '+name,flush=True,file=__import__('sys').stderr); row=profile(path,c); row['dag_bytes']=path.stat().st_size; row['auto_route'],row['auto_estimate_B']=a.select_mode(path,c)
            if name.endswith('_2048'):
                for mode in ('full','disk','auto'):
                    fn=lambda:a.verify(path,c,mode=mode,fingerprints=False); q=fn(); assert q['work_units']==row['work_units']; row[mode]=measure(fn,1,1)
            out['fixtures'][name]=row
    print(json.dumps(out,indent=2))
if __name__=='__main__': main()
