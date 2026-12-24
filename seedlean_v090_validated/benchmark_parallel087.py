"""Bounded complete-development and finite triangle benchmark.
Separate timing and traced allocation; no claims about native Lean costs.
"""
import argparse,json,platform
import benchmark_refine as m
import seedlean_parallel as s
import parallel_fixtures as f
import seedlean_refine as r
def fixture(n,mode):
    t=f.P(f.G,f.V(0))
    for i in range(n):t=f.P(f.redex(f.S(i)),t)
    return r.canonical(f.req(t,0,{'g.id':f.I},mode))
def run(n,mode,repeats):
    data=fixture(n,mode);full=s.verify(data);compact=s.verify(data,compact=True)
    assert compact=={k:v for k,v in full.items() if k!='developed'}
    return dict(input_bytes=len(data),full_report_bytes=len(r.canonical(full)),compact_report_bytes=len(r.canonical(compact)),
        deterministic={k:full[k] for k in ('logical_work','result_bytes','result_sha256','outcomes','finite_triangle')},
        full=m.measure(lambda:s.verify(data),repeats),compact=m.measure(lambda:s.verify(data,compact=True),repeats))
def main():
    p=argparse.ArgumentParser();p.add_argument('--repeats',type=int,default=3);a=p.parse_args()
    if not 1<=a.repeats<=5:p.error('repeats must be 1..5')
    print(json.dumps(dict(version=s.VERSION,platform=platform.platform(),python=platform.python_version(),repeats=a.repeats,native='UNMEASURED',
        method='Separate timing/allocation trials; prebuilt inputs excluded. Full and compact use the same checks; compact drops output term, not proof compression or hard RSS improvement. Triangle separately enumerates one parallel-step outcome set and all its successors, bounded by the work and per-set outcome caps.',
        fixtures={f'{mode}_{n}':run(n,mode,a.repeats) for mode,scales in [('develop',(4,16,32)),('triangle',(1,3,5))] for n in scales}),sort_keys=True,indent=2))
if __name__=='__main__':main()
