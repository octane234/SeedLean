"""Reproducible full/compact receipt comparison with identical checks."""
import argparse,json,platform
import benchmark_refine as measure
import seedlean_inversion as inv
import seedlean_refine as r
import inversion_fixtures as fx
from dependent_fixtures import N,Z,PI,LAM
SCALES=(4,16,40)

def fixture(n):
    t,a=Z,N
    for _ in range(n):t,a=LAM(N,t),PI(N,a)
    return r.canonical(fx.request((),t,a))

def run(n,repeats):
    data=fixture(n);full=inv.verify(data);compact=inv.verify(data,compact=True)
    assert compact=={k:v for k,v in full.items() if k not in ('head_type','claimed_type')}
    return dict(input_bytes=len(data),full_report_bytes=len(r.canonical(full)),compact_report_bytes=len(r.canonical(compact)),
                deterministic={k:full[k] for k in ('type_pair_sha256','type_pair_bytes','logical_work','kernel_work','oracle_work','head_type_sort','claimed_type_sort','premises')},
                full=measure.measure(lambda:inv.verify(data),repeats),
                compact=measure.measure(lambda:inv.verify(data,compact=True),repeats))

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--repeats',type=int,default=3);a=p.parse_args()
    if not 1<=a.repeats<=5:p.error('repeats must be 1..5')
    print(json.dumps(dict(version=inv.VERSION,repeats=a.repeats,platform=platform.platform(),python=platform.python_version(),native='UNMEASURED',
        method='Separate untraced timing and tracemalloc trials; prebuilt inputs excluded. Verification includes exact and independent semantic checks. Compact removes output type trees only; not proof compression, not an RSS bound. Actual JSON byte sizes measured by canonical serialization.',
        fixtures={str(n):run(n,a.repeats) for n in SCALES}),indent=2,sort_keys=True))
if __name__=='__main__':main()
