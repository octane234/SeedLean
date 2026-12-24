"""Verify deterministic fields and reported trial medians; not timing attestation."""
import sys,statistics,math,json
from pathlib import Path
import benchmark_subject089 as b
import seedlean_subject as s
import seedlean_refine as r
import iota_audit as a
def verify(path):
    x=a.jsonload(path);r.need(x['version']==s.VERSION and x['native']=='UNMEASURED','identity')
    n=x['repeats'];r.need(type(n) is int and 1<=n<=5,'repeats')
    r.need(set(x['fixtures'])=={f'{m}_{k}' for m,k in b.CASES},'fixture inventory')
    out={}
    for m,k in b.CASES:
        name=f'{m}_{k}';q=b.fixture(m,k);f=s.verify(q);c=s.verify(q,compact=True);row=x['fixtures'][name]
        for key,v in [('input_bytes',len(q)),('full_report_bytes',len(r.canonical(f))),('compact_report_bytes',len(r.canonical(c)))]:r.need(row[key]==v,key)
        expected={key:f[key] for key in ('steps','checked_context_entries','logical_work','kernel_work','oracle_work','result_sha256','chain_sha256')}
        r.need(row['deterministic']==expected,'deterministic fields')
        for mode in ('full','compact'):
            y=row[mode];ts=y['time_trials_ms'];ps=y['peak_trials_B']
            r.need(len(ts)==len(ps)==n and all(type(t) in (int,float) and math.isfinite(t) and t>0 for t in ts) and all(type(p) is int and p>0 for p in ps),'trials')
            r.need(y['median_ms']==statistics.median(ts) and y['median_peak_B']==statistics.median(ps),'medians')
        out[name]=expected
    return dict(version=s.VERSION,consistency='ACCEPT',measurement_repeated_here=False,fixtures=out)
if __name__=='__main__':
    try:print(json.dumps(verify(Path(sys.argv[1])),sort_keys=True,indent=2))
    except (r.Failure,ValueError,TypeError,KeyError,OSError) as ex:print('REJECT:',ex);raise SystemExit(1)
