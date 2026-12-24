"""Bounded arithmetic evaluator and independently replayed trace: separate timing/alloc trials."""
import argparse,json,platform
import benchmark_refine as b
import seedlean_canonical as c
import canonical_formal_fixtures as f
import seedlean_refine as r

CASES=(1,3,6,9)
def run(n,repeats):
    x=('add',f.num(n),f.num(n))
    # Benchmark prebuilt trusted grammar, not JSON parsing.
    out=c.normalize(x)
    return {'value':out['value'],'trace_steps':out['trace_steps'],'input_sha256':r.sha(r.canonical(x)),
        'normal_form_sha256':r.sha(r.canonical(out['normal_form'])),
        'dual_eval':b.measure(lambda:c.normalize(x,trace=False),repeats),
        'dual_eval_trace':b.measure(lambda:c.normalize(x),repeats)}
def main():
    p=argparse.ArgumentParser();p.add_argument('--repeats',type=int,default=3);a=p.parse_args()
    if not 1<=a.repeats<=5:p.error('repeats 1..5')
    print(json.dumps(dict(version=c.VERSION,platform=platform.platform(),python=platform.python_version(),
        repeats=a.repeats,native='UNMEASURED',fixtures={str(n):run(n,a.repeats) for n in CASES}),sort_keys=True,indent=2))
if __name__=='__main__':main()
