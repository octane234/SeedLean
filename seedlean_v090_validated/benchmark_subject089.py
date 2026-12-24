"""Reproducible finite certificates: separate timing and tracemalloc trials."""
import argparse,json,platform
import benchmark_refine as b
import seedlean_subject as s
import seedlean_refine as r
import subject_fixtures as f
def fixture(mode,n):
    if mode=='context':
        g=(f.ALIAS,)*n;h=(f.N,)*n
        return r.canonical(f.cq(g,h,f.V(n-1),f.N))
    # Nested typed identity beta contexts around one closed iota redex.
    p=f.L(f.N,f.N);step=f.L(f.N,f.L(f.N,f.V(0)))
    t=f.rec(1,p,f.Z,step,f.Z)
    for _ in range(n):t=f.A(f.L(f.N,f.V(0)),t)
    return r.canonical(f.q((),t,f.N,((),)*(n+1)))
CASES=[(m,n) for m in ('reduce','context') for n in (2,8,16)]
def run(m,n,repeats):
    q=fixture(m,n);full=s.verify(q);compact=s.verify(q,compact=True)
    assert compact=={k:v for k,v in full.items() if k not in ('term','type')}
    return dict(input_bytes=len(q),full_report_bytes=len(r.canonical(full)),compact_report_bytes=len(r.canonical(compact)),
      deterministic={k:full[k] for k in ('steps','checked_context_entries','logical_work','kernel_work','oracle_work','result_sha256','chain_sha256')},
      full=b.measure(lambda:s.verify(q),repeats),compact=b.measure(lambda:s.verify(q,compact=True),repeats))
def main():
    p=argparse.ArgumentParser();p.add_argument('--repeats',type=int,default=3);a=p.parse_args()
    if not 1<=a.repeats<=5:p.error('repeats 1..5')
    print(json.dumps(dict(version=s.VERSION,platform=platform.platform(),python=platform.python_version(),repeats=a.repeats,
      native='UNMEASURED',method='Prebuilt inputs; separate untraced time and tracemalloc; endpoint checks in both modes; no hard RSS claim.',
      fixtures={f'{m}_{n}':run(m,n,a.repeats) for m,n in CASES}),sort_keys=True,indent=2))
if __name__=='__main__':main()
