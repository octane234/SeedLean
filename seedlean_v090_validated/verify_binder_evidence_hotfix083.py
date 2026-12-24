"""Check uploaded Windows benchmark and failed native probe without promoting either."""
import hashlib,json,re
from pathlib import Path
import binder_audit_hotfix as h
import benchmark_binder083 as b
import seedlean_refine as r
import seedlean_binder as binder
import verify_windows_evidence_v082 as prev
H=Path(__file__).resolve().parent
need=r.need

def verify():
    p=H/'binder_proof_probe.txt';need(h.filehash(p)==h.PROBE_SHA,'probe identity')
    text=p.read_text(encoding='utf-16')
    errors=[line for line in text.splitlines() if re.search(r':\s*error:',line)]
    tainted=[m[1] for m in re.finditer(r"'SeedLeanFormal\.Binder083\.([^']+)' depends on axioms: \[[^\]]*sorryAx[^\]]*\]",text)]
    need(len(errors)==1 and '3339:4' in errors[0] and 'subst x 0 (lift (0 + 1) 0 a)' in text
        and set(tainted)=={'typedSub_head','head_substitution','typed_root_beta'},'probe discrepancy')
    f=H/'windows_binder_benchmark_v083.json';need(h.filehash(f)==h.BENCH_SHA,'benchmark identity')
    win=h.jsonload(f);loc=h.jsonload(H/'binder_benchmark_v083.json')
    need(win['version']=='0.8.3' and win['native']=='UNMEASURED' and win['repeats']==3
        and win['platform'].startswith('Windows-') and win['python']=='3.14.3' and win['method']==loc['method'],'benchmark metadata')
    out={}
    for kind,names in [('syntax_fixtures',b.SCALES),('typed_fixtures',b.TYPED)]:
        need(set(win[kind])==set(loc[kind])==set(names),'fixture names')
        for name in names:
            w=win[kind][name];l=loc[kind][name]
            if kind=='syntax_fixtures':
                q=b.workload(name);d=b.stage(q,'direct',True);i=b.stage(q,'iterated',True)
                need(b.stage(q,'direct')==b.stage(q,'iterated')==b.fx.syntax_one(q[1],q[2],q[3],q[0]),'independent syntax oracle')
                expected=dict(input_bytes=len(r.canonical(q)),depth=q[3],source_entries=q[1],target_entries=q[2],
                    deterministic={'direct':d,'iterated':i})
                modes={'direct','iterated'}
                need(set(w['fresh_process'])==modes,'process modes')
                for pr in w['fresh_process'].values():prev.process(pr)
            else:
                data=b.typed_workload(name);full=binder.verify(data);compact=binder.verify(data,compact=True)
                need(all(full[k]==v for k,v in compact.items()),'compact equality')
                expected=dict(input_bytes=len(data),full_report_bytes=len(r.canonical(full)),compact_report_bytes=len(r.canonical(compact)),
                    **{k:full[k] for k in ('result_sha256','result_bytes','logical_work','kernel_work','oracle_work')})
                modes={'full','compact'}
            for fixture in [w,l]:
                need(r.canonical({k:fixture[k] for k in expected})==r.canonical(expected),'deterministic mismatch '+name)
            need(set(w['stages'])==modes,'stage modes')
            for stage in w['stages'].values():prev.trial(stage,3)
            out[name]=dict(fields=expected,median_ms={k:v['median_ms'] for k,v in w['stages'].items()},
                           median_peak_B={k:v['median_peak_B'] for k,v in w['stages'].items()})
    return dict(probe={'sha256':h.PROBE_SHA,'native_status':'REJECT','errors':errors,'sorryAx_affected':tainted},
                benchmark={'sha256':h.BENCH_SHA,'consistency':'ACCEPT','windows_measurement_repeated_here':False,
                           'native':'UNMEASURED','fixtures':out},native_binder_specification='UNVERIFIED')
if __name__=='__main__':print(json.dumps(verify(),sort_keys=True,indent=2))
