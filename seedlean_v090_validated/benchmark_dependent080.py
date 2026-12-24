#!/usr/bin/env python3
"""Replay versus additional dependent scope audit, with separate timing/allocation
trials and process high-water observations. No native Lean execution here."""
import argparse
import gc
import json
import platform
import subprocess
import sys
import tempfile
from pathlib import Path
import benchmark_refine as b
import seedlean_refine as r
import seedlean_refine_stream as stream
import seedlean_dependent as d
import dependent_audit as audit

H=Path(__file__).resolve().parent

def run_fixture(name,repeats,processes):
    parent,targets=b.fixture(name)
    with tempfile.TemporaryDirectory(prefix='seedlean080_bench_') as td:
        td=Path(td); p=td/'parent.sld'; p.write_bytes(parent); wire=td/'trace.srx'
        if name in ('identity','add_comm','arithmetic'):
            wire.write_bytes((H/(name+'_refinement.srx')).read_bytes())
        else:
            tr=r.generate(parent,targets); stream.pack(parent,tr,wire,targets); del tr
        del parent
        gc.collect()
        baseline=lambda:stream.verify(p.read_bytes(),wire,targets)
        added=lambda:d.verify(p.read_bytes(),wire,targets,dual=False)
        ref=baseline(); new=added()
        assert new['refinement']['fingerprints']==ref['fingerprints']
        assert new['refinement']['stream_sha256']==ref['stream_sha256']
        assert new['refinement']['replay_work']==ref['replay_work']
        modes={'frozen_replay':baseline,'dependent_audit':added}
        if name in ('identity','repeat_512'):
            modes['exact_fragment']=lambda:d.exact_verify(p.read_bytes(),targets,dual=False)
            exact=modes['exact_fragment']()
            assert exact['fingerprints']==ref['fingerprints']
        result={'parent_bytes':p.stat().st_size,'certificate_bytes':wire.stat().st_size,
            'canonical_report_bytes':len(r.canonical(new)),'baseline_report_bytes':len(r.canonical(ref)),
            'scope_counts':new['counts'],'scope_work':new['scope_audit_work'],'refinement_work':ref['replay_work'],
            'index_bytes':ref['index_bytes'],'syntactic_live_peak':ref['syntactic_live_peak'],
            'rows':ref['rows'],'theorems':ref['theorems'],'stages':{n:b.measure(f,repeats) for n,f in modes.items()}}
        if processes:
            result['fresh_process']={n:json.loads(subprocess.check_output([sys.executable,__file__,'--worker',n,str(p),str(wire),json.dumps(targets)],timeout=90)) for n in modes}
        return result

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--fixture',choices=('identity','add_comm','arithmetic','repeat_512'))
    p.add_argument('--repeats',type=int,default=3)
    p.add_argument('--skip-process',action='store_true'); p.add_argument('--worker',nargs=4)
    args=p.parse_args()
    if args.worker:
        mode,cert,wire,targets=args.worker
        before=b.rss(); parent=Path(cert).read_bytes(); targets=json.loads(targets)
        if mode=='frozen_replay': stream.verify(parent,wire,targets)
        elif mode=='dependent_audit': d.verify(parent,wire,targets,dual=False)
        elif mode=='exact_fragment': d.exact_verify(parent,targets,dual=False)
        else: raise SystemExit('invalid benchmark mode')
        print(json.dumps({'before':before,'after':b.rss(),'note':'process high water includes imports, input and allocator; not stage exclusive'})); return
    if not 1<=args.repeats<=5: p.error('repeats must be 1..5')
    fixtures=[args.fixture] if args.fixture else ['identity','add_comm','arithmetic','repeat_512']
    result={'version':d.VERSION,'platform':platform.platform(),'python':platform.python_version(),'repeats':args.repeats,
        'method':'Separate untraced timing and tracemalloc trials including file reads, index planning and replay. Parent/trace file generation excluded. Tracemalloc excludes SQLite native allocations. Additional scope checker does not change certificate bytes. Exact fragment is a restricted alternative, not general replacement.',
        'native_lean':'UNMEASURED','fixtures':{n:run_fixture(n,args.repeats,not args.skip_process) for n in fixtures},
        'formal_source':{'bytes':len(audit.source_bytes()),**b.measure(audit.source_bytes,args.repeats)}}
    print(json.dumps(result,sort_keys=True,indent=2))

if __name__=='__main__': main()
