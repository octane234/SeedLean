#!/usr/bin/env python3
"""Check archived Windows receipt and benchmark consistency, not independent native execution."""
import json
import math
import statistics
import sys
from pathlib import Path
import naturality_audit as audit
import benchmark_naturality082 as bench
import seedlean_naturality as nat
import seedlean_refine as r

H=Path(__file__).resolve().parent
RECEIPT='windows_naturality_v082.json'
BENCH='windows_naturality_benchmark_v082.json'
RECEIPT_SHA='a637e5e8f49e4793bf5978a5db9c8ab3ed14e1f5cad6a7ad572e13561eb90cc2'
BENCH_SHA='b740001b5fb3e26e8497a59a7d35b82186d46c09465792af8766804b6b84f173'
SOURCE_BYTES=514777
SOURCE_SHA='7da378c6381744aef771a1885fcd71e397bdcf8d48225ae3e6a7f9506bbc5196'
LEAN='Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)'
need=r.need

def read_pinned(name,digest):
    data=r.read(H/name,8*1024*1024)
    need(r.sha(data)==digest,'evidence bytes '+name)
    return json.loads(data,object_pairs_hook=r.no_duplicates,
        parse_constant=lambda _: (_ for _ in ()).throw(r.Failure('invalid JSON number')))

def check_receipt(rec):
    src=audit.source_bytes()
    need(len(src)==SOURCE_BYTES and r.sha(src)==SOURCE_SHA and src==(H/'SeedLean082_NaturalityAudit.lean').read_bytes(),'source identity')
    need(rec['lean_version']==LEAN,'Windows pinned Lean version')
    out=audit.receipt_consistency(rec)
    need(out['total_axiom_audits']==115 and out['axiom_free_theorems']==8,'audit counts')
    need(out['sorryAx_dependent_theorems']==0,'sorryAx')
    return {**out,'receipt_sha256':RECEIPT_SHA,'source_bytes':SOURCE_BYTES,'lean_version_reported':rec['lean_version'],
        'elapsed_s_reported':rec['elapsed_s'],'new_axiom_free_theorems':sum(not v for k,v in rec['axioms'].items() if k.startswith('SeedLeanFormal.Naturality082.')),
        'external_meaning':'UNVERIFIED'}

def pos(v): return type(v) in (int,float) and math.isfinite(v) and v>0
def trial(stage,reps):
    need(set(stage)=={'median_ms','median_peak_B','peak_trials_B','time_trials_ms'},'trial fields')
    for key,median in [('time_trials_ms','median_ms'),('peak_trials_B','median_peak_B')]:
        vals=stage[key]
        need(type(vals) is list and len(vals)==reps and all(pos(v) for v in vals),'trial values')
        if key=='peak_trials_B': need(all(type(v) is int for v in vals),'allocation units')
        need(pos(stage[median]) and stage[median]==statistics.median(vals),'median mismatch')

def process(p):
    need(set(p)=={'startup','before_stage','after'},'process phases')
    peaks=[]
    for phase in ('startup','before_stage','after'):
        s=p[phase]
        need(set(s)=={'peak_B','resident_B'} and type(s['peak_B']) is int and type(s['resident_B']) is int
             and 0<s['resident_B']<=s['peak_B'],'RSS fields')
        peaks.append(s['peak_B'])
    need(peaks==sorted(peaks),'nonmonotone process peak')

def deterministic(name):
    req=bench.workload(name)
    data=r.canonical(req); full=nat.verify(data); compact=nat.verify(data,compact=True)
    seq=bench.stage(req,'sequential',True); fused=bench.stage(req,'fused',True)
    need(seq['result_sha256']==fused['result_sha256']==full['result_sha256']==compact['result_sha256'],'output digests')
    return dict(input_bytes=len(data),full_report_bytes=len(r.canonical(full)),compact_report_bytes=len(r.canonical(compact)),
        end_to_end_work=full['logical_work'],deterministic={'sequential':seq,'fused':fused})

def check_benchmark(win):
    local=json.loads((H/'naturality_benchmark_v082.json').read_bytes())
    need(win['version']=='0.8.2' and win['platform'].startswith('Windows-') and win['python']=='3.14.3'
         and win['native']=='UNMEASURED' and win['repeats']==3 and win['method']==local['method'],'benchmark metadata')
    need(set(win['fixtures'])==set(bench.SCALES)==set(local['fixtures']),'fixture identity')
    summary={}
    for name,f in win['fixtures'].items():
        expected=deterministic(name)
        need(all(f[k]==v==local['fixtures'][name][k] for k,v in expected.items()),'deterministic fields '+name)
        # Exact canonical JSON equality also distinguishes bool from int.
        need(r.canonical({k:f[k] for k in expected})==r.canonical(expected),'deterministic field types')
        need(set(f['stages'])==set(f['fresh_process'])=={'sequential','fused'},'syntax stage identity')
        need(set(f['certificate_stages'])=={'full','compact'},'certificate stage identity')
        for s in list(f['stages'].values())+list(f['certificate_stages'].values()): trial(s,win['repeats'])
        for p in f['fresh_process'].values(): process(p)
        summary[name]={'deterministic_leaf_fields_matched':12,'fields':expected,
            'stage_median_ms_reported':{k:v['median_ms'] for k,v in f['stages'].items()},
            'stage_median_peak_B_reported':{k:v['median_peak_B'] for k,v in f['stages'].items()},
            'certificate_median_ms_reported':{k:v['median_ms'] for k,v in f['certificate_stages'].items()},
            'certificate_median_peak_B_reported':{k:v['median_peak_B'] for k,v in f['certificate_stages'].items()},
            'process_peak_B_reported':{k:v['after']['peak_B'] for k,v in f['fresh_process'].items()}}
    return dict(benchmark_consistency='ACCEPT',benchmark_sha256=BENCH_SHA,platform_reported=win['platform'],
        python_reported=win['python'],repeats_reported=win['repeats'],windows_measurement_repeated_here=False,fixtures=summary,
        note='Regenerated deterministic fields, compared frozen local output, checked timing/allocation medians and process memory consistency. Not independent Windows timing/RSS attestation.')

def verify():
    # Frozen predecessor evidence must still match; source is regenerated.
    audit.historical.verify()
    rec=read_pinned(RECEIPT,RECEIPT_SHA); win=read_pinned(BENCH,BENCH_SHA)
    return dict(version='0.8.2',native_evidence=check_receipt(rec),benchmark_evidence=check_benchmark(win))

if __name__=='__main__':
    try: print(json.dumps(verify(),sort_keys=True,indent=2))
    except (r.Failure,r.Abstain,ValueError,KeyError,TypeError,AttributeError,OSError) as e:
        print('NO ACCEPT:',e,file=sys.stderr); sys.exit(1)
