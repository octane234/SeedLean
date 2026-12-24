"""Full/compact receipt measurements; dual replays identical."""
import argparse,json,platform
import benchmark_refine as m
import seedlean_rigidity as s
import rigidity_fixtures as f
import seedlean_refine as r
def fixture(n):
    # Deep body prefix, with repeated independent redex contractions beneath it.
    x=f.V(0)
    for _ in range(n):x=f.redex(x)
    a=f.P(f.N,x);b=f.P(f.N,f.V(0))
    return r.canonical(f.req(0,a,b,[[1]]*n,[]))
def run(n,repeats):
    data=fixture(n);full=s.verify(data);compact=s.verify(data,compact=True)
    assert compact=={k:v for k,v in full.items() if k not in ('common','components')}
    return dict(input_bytes=len(data),full_report_bytes=len(r.canonical(full)),compact_report_bytes=len(r.canonical(compact)),
        deterministic={k:full[k] for k in ('logical_work','common_bytes','common_sha256','witness_sha256','steps','pi_projection')},
        full=m.measure(lambda:s.verify(data),repeats),compact=m.measure(lambda:s.verify(data,compact=True),repeats))
def main():
    p=argparse.ArgumentParser();p.add_argument('--repeats',type=int,default=3);a=p.parse_args()
    if not 1<=a.repeats<=5:p.error('repeats must be 1..5')
    print(json.dumps(dict(version=s.VERSION,platform=platform.platform(),python=platform.python_version(),repeats=a.repeats,native='UNMEASURED',
        method='Separate untraced timing and tracemalloc trials; prebuilt input excluded. Both variants replay identical beta and projected witnesses. Compact drops common term and projection paths; not proof compression or hard RSS bound.',
        fixtures={str(n):run(n,a.repeats) for n in (4,16,32)}),sort_keys=True,indent=2))
if __name__=='__main__':main()
