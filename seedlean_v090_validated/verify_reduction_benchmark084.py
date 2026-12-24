"""Independently regenerate deterministic benchmark fields, check reported medians."""
import argparse,json
from pathlib import Path
import benchmark_reduction084 as b
import seedlean_refine as r
import seedlean_reduction as red
import verify_windows_evidence_v082 as old
H=Path(__file__).resolve().parent
def verify(path):
    data=json.loads(Path(path).read_text(encoding='utf-8-sig'),object_pairs_hook=r.no_duplicates)
    local=json.loads((H/'reduction_benchmark_v084.json').read_bytes())
    r.need(data['version']=='0.8.4' and data['native']=='UNMEASURED' and data['method']==local['method'],'benchmark metadata')
    nr=data['repeats'];r.need(type(nr) is int and 1<=nr<=5,'repeats')
    r.need(set(data['fixtures'])=={str(x) for x in b.SCALES},'fixture inventory')
    result={}
    for n in b.SCALES:
        q=b.request(n);raw=r.canonical(q);a=red.verify(raw);c=red.verify(raw,compact=True)
        expected=dict(input_bytes=len(raw),full_report_bytes=len(r.canonical(a)),compact_report_bytes=len(r.canonical(c)),
            syntax_stream=b.syntax_stage(q),syntax_retained=b.syntax_stage(q,True),
            typed={k:a[k] for k in ('result_sha256','chain_sha256','logical_work','kernel_work','oracle_work','steps')})
        f=data['fixtures'][str(n)]
        for z in (f,local['fixtures'][str(n)]):
            r.need(r.canonical({k:z[k] for k in expected})==r.canonical(expected),'deterministic mismatch '+str(n))
        r.need(set(f['stages'])=={'syntax_stream','syntax_retained','typed_compact'},'stage names')
        for stage in f['stages'].values():old.trial(stage,nr)
        result[str(n)]={'deterministic_fields_matched':True,'median_ms_reported':{k:v['median_ms'] for k,v in f['stages'].items()},
          'median_peak_B_reported':{k:v['median_peak_B'] for k,v in f['stages'].items()}}
    return dict(version='0.8.4',benchmark_consistency='ACCEPT',measurement_repeated_here=False,platform_reported=data['platform'],fixtures=result)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('path',nargs='?',default=str(H/'reduction_benchmark_v084.json'));a=p.parse_args()
    try:print(json.dumps(verify(a.path),sort_keys=True,indent=2))
    except (r.Failure,r.Abstain,ValueError,TypeError,KeyError,OSError) as e:
        print('REJECT:',e);raise SystemExit(1)
