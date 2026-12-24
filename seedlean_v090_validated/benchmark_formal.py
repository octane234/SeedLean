"""Reproduce v0.7 Python measurements. Native Lean is not timed here."""
import gc,json,platform,statistics,sys,time,tracemalloc,argparse
from pathlib import Path
import seedlean as s, reference_dag as rd, reference_interop as ref, formal_model as m, formal_audit as f
HERE=Path(__file__).resolve().parent

def measure(fn,reps):
    times=[]; peaks=[]
    for _ in range(reps):
        gc.collect(); t=time.perf_counter_ns(); fn(); times.append((time.perf_counter_ns()-t)/1e6)
        gc.collect(); tracemalloc.start(); fn(); _,peak=tracemalloc.get_traced_memory(); tracemalloc.stop(); peaks.append(peak)
    return {'median_ms':statistics.median(times),'median_traced_peak_B':statistics.median(peaks),'timing_ms':times,'peak_trials_B':peaks}

def main():
    p=argparse.ArgumentParser(); p.add_argument('--repeats',type=int,default=3); a=p.parse_args()
    if not 1<=a.repeats<=20: raise SystemExit('repeats must be 1..20')
    entries=rd.read_fixture((HERE/'arithmetic.sld').read_bytes()); vectors=list(m.vectors())
    def kernel():
        k=s.Kernel()
        for n,d in entries: k.add(n,d)
        return k.total_steps
    def oracle(): return ref.Oracle().check_entries(entries)
    def db():
        for _,_,n,dep,a,c,b,x in vectors: s.shift(b,a,c,s.Budget()); s.instantiate(b,x,s.Budget(),dep)
    def names():
        for _,_,n,dep,a,c,b,x in vectors: m.named_lift(b,n+dep+1,a,c); m.named_subst(b,x,n,dep)
    out={'python':sys.version.split()[0],'platform':platform.platform(),'repeats':a.repeats,'scope_vectors':len(vectors),'method':'warm separate timings and tracemalloc trials; prebuilt input terms and vectors excluded; no native Lean execution; process memory not measured','kernel_work':kernel(),'oracle_work':oracle(),'fixtures':{'kernel_arithmetic':measure(kernel,a.repeats),'oracle_arithmetic':measure(oracle,a.repeats),'de_bruijn_operations':measure(db,a.repeats),'named_reference_operations':measure(names,a.repeats),'formal_fixture_generation':measure(f.fixture_source,a.repeats)},'formal_spec_bytes':(HERE/'SeedLeanFormal.lean').stat().st_size,'formal_audit_bytes':len(f.fixture_source())}
    print(json.dumps(out,sort_keys=True,indent=2))
if __name__=='__main__': main()
