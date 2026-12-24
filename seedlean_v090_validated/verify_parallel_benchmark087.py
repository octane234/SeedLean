"""Recompute deterministic benchmark fields and check reported medians."""
import math,statistics,sys,json
from pathlib import Path
import benchmark_parallel087 as b
import seedlean_parallel as s
import seedlean_refine as r
import parallel_audit as a
def verify(path):
    x=a.jsonload(path);r.need(x['version']==s.VERSION and x['native']=='UNMEASURED','benchmark version')
    n=x['repeats'];r.need(type(n) is int and 1<=n<=5,'repeats')
    cases=[(mode,k) for mode,scales in [('develop',(4,16,32)),('triangle',(1,3,5))] for k in scales]
    r.need(set(x['fixtures'])=={f'{mode}_{k}' for mode,k in cases},'benchmark fixtures')
    out={}
    for mode,k in cases:
        name=f'{mode}_{k}';q=b.fixture(k,mode);full=s.verify(q);compact=s.verify(q,compact=True);row=x['fixtures'][name]
        for key,val in [('input_bytes',len(q)),('full_report_bytes',len(r.canonical(full))),('compact_report_bytes',len(r.canonical(compact)))]:r.need(row[key]==val,key)
        expected={key:full[key] for key in ('logical_work','result_bytes','result_sha256','outcomes','finite_triangle')}
        r.need(row['deterministic']==expected,'deterministic fields')
        for m in ('full','compact'):
            y=row[m];ts=y['time_trials_ms'];ps=y['peak_trials_B']
            r.need(len(ts)==len(ps)==n and all(type(t) in (int,float) and math.isfinite(t) and t>0 for t in ts) and all(type(p) is int and p>0 for p in ps),'trial consistency')
            r.need(y['median_ms']==statistics.median(ts) and y['median_peak_B']==statistics.median(ps),'median consistency')
        out[name]={k:row[k] for k in ('input_bytes','full_report_bytes','compact_report_bytes','deterministic')}
    return dict(version=s.VERSION,consistency='ACCEPT',measurement_repeated_here=False,fixtures=out,note='Reported times and allocations are not attested.')
if __name__=='__main__':
    try:print(json.dumps(verify(Path(sys.argv[1])),sort_keys=True,indent=2))
    except (r.Failure,ValueError,OSError,KeyError,TypeError) as ex:print('REJECT:',ex);raise SystemExit(1)
