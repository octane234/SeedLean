"""Regenerate the deterministic arithmetic fields and verify recorded medians.
Does not repeat timing/allocations or attest the measuring machine."""
import json,math,statistics,sys
from pathlib import Path
import benchmark_canonical090 as b
import seedlean_canonical as c
import canonical_formal_fixtures as f
import seedlean_refine as r
import iota_audit as a

def verify(path):
    q=a.jsonload(path)
    r.exact_keys(q,('version','platform','python','repeats','native','fixtures'))
    n=q['repeats'];r.need(q['version']==c.VERSION and q['native']=='UNMEASURED','benchmark identity')
    r.need(type(n) is int and 1<=n<=5,'repeats')
    r.need(set(q['fixtures'])=={str(k) for k in b.CASES},'fixture inventory')
    out={}
    for k in b.CASES:
        expr=('add',f.num(k),f.num(k));result=c.normalize(expr)
        expected=dict(value=result['value'],trace_steps=result['trace_steps'],
            input_sha256=r.sha(r.canonical(expr)),normal_form_sha256=r.sha(r.canonical(result['normal_form'])))
        row=q['fixtures'][str(k)]
        r.exact_keys(row,(*expected,'dual_eval','dual_eval_trace'))
        r.need(all(row[key]==v for key,v in expected.items()),'deterministic fields')
        for mode in ('dual_eval','dual_eval_trace'):
            y=row[mode];r.exact_keys(y,('median_ms','median_peak_B','time_trials_ms','peak_trials_B'))
            ts=y['time_trials_ms'];ps=y['peak_trials_B']
            r.need(len(ts)==len(ps)==n and all(type(t) in (int,float) and math.isfinite(t) and t>0 for t in ts)
                and all(type(p) is int and p>0 for p in ps),'trials')
            r.need(y['median_ms']==statistics.median(ts) and y['median_peak_B']==statistics.median(ps),'medians')
        out[str(k)]=expected
    return dict(version=c.VERSION,consistency='ACCEPT',measurement_repeated_here=False,fixtures=out)
if __name__=='__main__':
    try: print(json.dumps(verify(Path(sys.argv[1])),sort_keys=True,indent=2))
    except (r.Failure,r.Abstain,ValueError,TypeError,KeyError,OSError) as ex:print('REJECT:',ex);raise SystemExit(1)
