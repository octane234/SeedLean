"""Check deterministic benchmark fields and reported medians, not timing attestation."""
import math,statistics,sys
from pathlib import Path
import benchmark_inversion085 as b
import seedlean_inversion as inv
import seedlean_refine as r
import inversion_audit as a

def verify(path):
    x=a.jsonload(path)
    r.need(x['version']==inv.VERSION and x['native']=='UNMEASURED','benchmark version')
    n=x['repeats'];r.need(type(n) is int and 1<=n<=5,'repeats')
    r.need(set(x['fixtures'])=={str(k) for k in b.SCALES},'benchmark fixtures')
    out={}
    for k in b.SCALES:
        q=b.fixture(k);full=inv.verify(q);compact=inv.verify(q,compact=True)
        row=x['fixtures'][str(k)]
        for name,val in [('input_bytes',len(q)),('full_report_bytes',len(r.canonical(full))),('compact_report_bytes',len(r.canonical(compact)))]:
            r.need(row[name]==val,name)
        expected={key:full[key] for key in ('type_pair_sha256','type_pair_bytes','logical_work','kernel_work','oracle_work','head_type_sort','claimed_type_sort','premises')}
        r.need(row['deterministic']==expected,'deterministic benchmark fields')
        for mode in ('full','compact'):
            y=row[mode];ts=y['time_trials_ms'];ps=y['peak_trials_B']
            r.need(len(ts)==len(ps)==n and all(type(t) in (int,float) and math.isfinite(t) and t>0 for t in ts) and all(type(p) is int and p>0 for p in ps),'trial consistency')
            r.need(y['median_ms']==statistics.median(ts) and y['median_peak_B']==statistics.median(ps),'median consistency')
        out[str(k)]={name:row[name] for name in ('input_bytes','full_report_bytes','compact_report_bytes','deterministic')}
    return dict(version=inv.VERSION,consistency='ACCEPT',measurement_repeated_here=False,fixtures=out,note='Recomputed deterministic fields; reported times/allocations are not attested.')
if __name__=='__main__':
    import json
    try: print(json.dumps(verify(Path(sys.argv[1])),sort_keys=True,indent=2))
    except (r.Failure,ValueError,OSError,KeyError,TypeError) as ex:print('REJECT:',ex);raise SystemExit(1)
