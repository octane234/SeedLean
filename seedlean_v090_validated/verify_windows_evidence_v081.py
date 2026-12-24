#!/usr/bin/env python3
"""Consistency of archived Windows evidence, not a native execution attestation."""
import json
import math
import statistics
import sys
from pathlib import Path
import context_audit as audit
import benchmark_context081 as bench
import seedlean_context as c
import seedlean_refine as r

H=Path(__file__).resolve().parent
RECEIPT='windows_context_v081_probe.json'
RECEIPT_SHA='eed351d31723cdfdd9986ce2724a0f9e63d1f1638d265bc9e54d64f3cc2dfa3d'
BENCH='windows_context_benchmark_v081.json'
BENCH_SHA='4154e088040550ba0c4f41ab84ca766e948d6f40e24f69a7d2e1a9289af43dc3'
SOURCE_SHA='ecb66f8a594f2eb28de25bc477f291fe59f86fad0d804eb8c3a313dd4965415c'
SOURCE_BYTES=266527
LEAN='Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)'
need=r.need

def read_pinned(name,digest):
    data=r.read(H/name,65536)
    need(r.sha(data)==digest,'evidence identity: '+name)
    return json.loads(data,object_pairs_hook=r.no_duplicates,
                      parse_constant=lambda _: (_ for _ in ()).throw(r.Failure('invalid JSON number')))

def check_receipt(rec,src):
    need(len(src)==SOURCE_BYTES and r.sha(src)==SOURCE_SHA,'corrected source identity')
    need(rec['source_sha256']==SOURCE_SHA and rec['source_bytes']==SOURCE_BYTES,'receipt source identity')
    need(rec['version']=='0.8.1' and rec['lean_version']==LEAN,'version identity')
    need(rec['native_context_specification']=='ACCEPT' and
         rec['general_typed_substitution']=='UNPROVEN' and
         rec['python_implementation_soundness']=='UNPROVEN' and
         rec['external_meaning']=='UNVERIFIED','status contract')
    need(type(rec['elapsed_s']) in (int,float) and math.isfinite(rec['elapsed_s']) and
         0<rec['elapsed_s']<=420,'native time contract')
    need(rec['counts']==audit.counts() and rec['new_theorems']==list(audit.THEOREMS),'theorem/example identities')
    need(rec['historical_v080_receipt_sha256']==audit.historical.RECEIPT_SHA256,'historical receipt binding')
    out,err=(rec[k+'_utf8'].encode('utf8') for k in ('stdout','stderr'))
    need(r.sha(out)==rec['stdout_sha256'] and r.sha(err)==rec['stderr_sha256'],'transcript digest')
    # The recorded successful exit is not independently observed in this replay.
    amap=audit.validate_native(0,out,err)
    need(amap==rec['axioms'] and len(amap)==79,'axiom map')
    need(all('sorryAx' not in v for v in amap.values()),'sorryAx')
    return {'receipt_consistency':'ACCEPT','historical_native_context_specification':'ACCEPT',
            'native_execution_repeated_here':False,'receipt_is_cryptographic_attestation':False,
            'source_bytes':len(src),'source_sha256':r.sha(src),'receipt_sha256':RECEIPT_SHA,
            'lean_version_reported':rec['lean_version'],'elapsed_s_reported':rec['elapsed_s'],
            'counts':rec['counts'],'total_axiom_audits':len(amap),
            'axiom_free_theorems':sum(not v for v in amap.values()),
            'new_axiom_free_theorems':sum(not v for k,v in amap.items() if k.startswith('SeedLeanFormal.Context081.')),
            'sorryAx_dependent_theorems':sum('sorryAx' in v for v in amap.values()),
            'general_typed_substitution':'UNPROVEN','python_implementation_soundness':'UNPROVEN',
            'external_meaning':'UNVERIFIED'}

def finite_positive(v):
    return type(v) in (int,float) and math.isfinite(v) and v>0

def check_benchmark(win):
    local=json.loads((H/'context_benchmark_v081.json').read_bytes())
    need(win['version']=='0.8.1' and win['platform'].startswith('Windows-') and
         win['repeats']==2 and win['native']=='UNMEASURED' and win['method']==local['method'],'benchmark metadata')
    need(set(win['fixtures'])==set(bench.SCALES)==set(local['fixtures']),'fixture identities')
    summary={}
    for name,f in win['fixtures'].items():
        data=bench.workload(name); full=c.verify(data); compact=c.verify(data,compact=True)
        expected={'source_requests_bytes':len(data),'mapped_output_pair_bytes':full['mapped_output_bytes'],
          'full_report_bytes':len(r.canonical(full)),'compact_report_bytes':len(r.canonical(compact)),
          'logical_work':full['logical_work'],'kernel_work':full['kernel_work'],'oracle_work':full['oracle_work'],
          'hole_occurrences':2**bench.SCALES[name][0]}
        need(full['mapped_sha256']==compact['mapped_sha256'],'full/compact digest')
        need(all(type(f[k]) is int and f[k]==v==local['fixtures'][name][k] for k,v in expected.items()),'deterministic benchmark fields '+name)
        need(set(f['stages'])==set(f['fresh_process'])=={'full_report','compact_report'},'benchmark modes')
        for mode,s in f['stages'].items():
            for trials,median in [('time_trials_ms','median_ms'),('peak_trials_B','median_peak_B')]:
                vals=s[trials]
                need(len(vals)==win['repeats'] and all(finite_positive(v) for v in vals),'benchmark trial values')
                need(finite_positive(s[median]) and s[median]==statistics.median(vals),'benchmark median')
            fp=f['fresh_process'][mode]
            need(fp['report_bytes']==expected[mode+'_bytes'],'fresh process report bytes')
            peaks=[]
            for phase in ('startup','before_stage','after'):
                p=fp[phase]
                need(type(p['peak_B']) is int and type(p['resident_B']) is int and
                     0<p['resident_B']<=p['peak_B'],'process memory values')
                peaks.append(p['peak_B'])
            need(peaks==sorted(peaks),'process peak nondecreasing')
        summary[name]={'deterministic_fields_matched':len(expected),'fields':expected,
                       'median_ms_reported':{m:s['median_ms'] for m,s in f['stages'].items()},
                       'median_peak_B_reported':{m:s['median_peak_B'] for m,s in f['stages'].items()},
                       'process_peak_B_reported':{m:s['after']['peak_B'] for m,s in f['fresh_process'].items()}}
    return {'benchmark_consistency':'ACCEPT','benchmark_sha256':BENCH_SHA,'platform_reported':win['platform'],
            'python_reported':win['python'],'repeats_reported':win['repeats'],
            'windows_measurement_repeated_here':False,'fixtures':summary,
            'note':'Deterministic counters and byte sizes regenerated; trial medians checked. No independent Windows timing or RSS attestation.'}

def verify():
    audit.historical.verify()
    src=audit.source_bytes()
    need(src==(H/'SeedLean081_ContextAudit.lean').read_bytes(),'combined source')
    rec=read_pinned(RECEIPT,RECEIPT_SHA); win=read_pinned(BENCH,BENCH_SHA)
    return {'version':'0.8.1','native_evidence':check_receipt(rec,src),
            'benchmark_evidence':check_benchmark(win)}

if __name__=='__main__':
    try: print(json.dumps(verify(),sort_keys=True,indent=2))
    except (r.Failure,r.Abstain,ValueError,KeyError,TypeError,AttributeError,OSError) as e:
        print('NO ACCEPT:',e,file=sys.stderr); sys.exit(1)
