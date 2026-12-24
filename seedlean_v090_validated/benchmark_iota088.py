"""Reproducible full/compact report timing and traced allocation; not native."""
import argparse,json,platform
import benchmark_refine as b
import seedlean_iota as s
import seedlean_refine as r
import iota_fixtures as f
def fixture(n,mode):
    t=f.rec(1,f.N,f.Z,f.I,f.succ(f.Z))
    for i in range(n):t=f.P(f.rec(i%3,f.N,f.Z,f.I,f.Z),t)
    return r.canonical(f.req(t,mode=mode))
def run(n,mode,repeats):
    data=fixture(n,mode);full=s.verify(data);compact=s.verify(data,compact=True)
    assert compact=={k:v for k,v in full.items() if k!='developed'}
    return dict(input_bytes=len(data),full_report_bytes=len(r.canonical(full)),compact_report_bytes=len(r.canonical(compact)),
        deterministic={k:full[k] for k in ('logical_work','result_bytes','result_sha256','outcomes','finite_triangle')},
        full=b.measure(lambda:s.verify(data),repeats),compact=b.measure(lambda:s.verify(data,compact=True),repeats))
def main():
    p=argparse.ArgumentParser();p.add_argument('--repeats',type=int,default=3);a=p.parse_args()
    if not 1<=a.repeats<=5:p.error('repeats must be 1..5')
    print(json.dumps(dict(version=s.VERSION,platform=platform.platform(),python=platform.python_version(),repeats=a.repeats,native='UNMEASURED',
        method='Prebuilt input; separate timing/allocation; compact omits output only; identical checks; not hard RSS or native timing.',
        fixtures={f'{mode}_{n}':run(n,mode,a.repeats) for mode,scales in [('develop',(4,16,32)),('triangle',(1,3,5))] for n in scales}),sort_keys=True,indent=2))
if __name__=='__main__':main()
