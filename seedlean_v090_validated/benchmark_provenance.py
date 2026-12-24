"""Reproducible storage, replay and revision benchmarks, with separate traced/RSS trials."""
import argparse,gc,gzip,json,platform,subprocess,sys,tracemalloc
from pathlib import Path
from benchmark_dag import measure
from benchmark_stream import rss
import seedlean_elab as e
import seedlean_provenance as p
HERE=Path(__file__).resolve().parent

def fixtures(n):
    a=(HERE/'arithmetic.sl5').read_bytes(); demo=(HERE/'semantic_demo.sl5').read_bytes()
    out={'arithmetic':(a,a+b'\ndef extra : Nat := 0\n'), 'semantic_demo':(demo,demo.replace(b'def explicit_three : Nat := @sid Nat 3',b'def explicit_three : Nat := @sid Nat 4'))}
    for count in (128,512):
        if count<=n:
            raw=''.join(f'theorem r{i:05} (P : Prop) (h : P) : P := by exact h\n' for i in range(count)).encode(); new=raw.replace(b'r00000 (P : Prop) (h : P) : P := by exact h',b'r00000 (P : Prop) (h : P) : P := h'); out[f'repeat_{count}']=(raw,new)
    return out

def worker(name,mode):
    raw,new=fixtures(512)[name]; before=rss()
    if mode=='fresh': q=e.compile_source(new)
    elif mode=='cold_revision': q=p.Session(raw).revise(new)
    elif mode=='compact_compile':
        b=e.compile_source(raw); q=p.pack_receipt(b[2])
    else: raise ValueError(mode)
    return {'startup_peak_B':before,'process_peak_B':rss()}

def main():
    a=argparse.ArgumentParser(description=__doc__); a.add_argument('--worker',nargs=2); a.add_argument('--max-scale',type=int,default=128); a.add_argument('--fixture',action='append'); a.add_argument('--repeats',type=int,default=3); a.add_argument('--memory-repeats',type=int,default=2); a.add_argument('--process-repeats',type=int,default=1); opt=a.parse_args()
    if opt.worker: print(json.dumps(worker(*opt.worker))); return
    if min(opt.repeats,opt.memory_repeats)<1 or opt.process_repeats<0: a.error('invalid repeat count')
    output={'python':platform.python_version(),'platform':platform.platform(),'timing_repeats':opt.repeats,'memory_repeats':opt.memory_repeats,'process_repeats':opt.process_repeats,'method':'Separate warm timing and tracemalloc trials; receipt compression excludes prebuilt legacy receipt; warm revision excludes resident parent allocation unless explicitly labeled including parent; cold revision includes parent compilation/replay and all new admissions; process peaks include interpreter/imports; native allocations not traced; gzip is storage-only comparator; canonical JSON excludes final newline; no stage peaks are additive.','fixtures':{}}
    for name,(raw,new) in fixtures(opt.max_scale).items():
        if opt.fixture and name not in opt.fixture: continue
        print('benchmark '+name,file=sys.stderr,flush=True); b=e.compile_source(raw); r=b[2]; c=p.pack_receipt(r); canonical=e.canonical(r); session=p.Session(raw,bundle=b); revised,report=session.revise(new); fresh=e.compile_source(new); assert revised[:2]==fresh[:2] and e.canonical(revised[2])==e.canonical(fresh[2]); assert e.canonical(p.unpack_receipt(c))==canonical
        def cold(): return p.Session(raw,bundle=b).revise(new)
        def compact_compile():
            q=e.compile_source(raw); return q[:2]+(p.pack_receipt(q[2]),)
        methods={'encode_prebuilt':lambda:p.pack_receipt(r),'decode':lambda:p.unpack_receipt(c),'legacy_json_parse':lambda:e.parse_json(canonical),'fresh_revision':lambda:e.compile_source(new),'warm_revision':lambda:session.revise(new),'cold_revision_parent_replay':cold,'compact_compile':compact_compile,'compact_verify_replay':lambda:e.verify_bundle(raw,None,e.Limits(),b[0],b[1],p.unpack_receipt(c))}
        measured={key:measure(fn,opt.repeats,opt.memory_repeats) for key,fn in methods.items()}
        gc.collect(); tracemalloc.start()
        try:
            parent=p.Session(raw); parent_resident,parent_peak=tracemalloc.get_traced_memory(); tracemalloc.reset_peak(); result=parent.revise(new); resident,peak=tracemalloc.get_traced_memory()
        finally: tracemalloc.stop()
        del parent,result
        output['fixtures'][name]={'declarations':len(r['records']),'dag_bytes':len(b[1]),'canonical_receipt_bytes':len(canonical),'gzip_legacy_bytes':len(gzip.compress(canonical,mtime=0)),'compact_uncompressed_bytes':len(e.canonical(p.compact_object(r))),'compact_receipt_bytes':len(c),'decision_blocks':len(p.compact_object(r)[3]),'revision':{k:v for k,v in report.items() if k!='records'},'measurements':measured,'live_parent_profile':{'parent_traced_resident_B':parent_resident,'parent_construction_peak_B':parent_peak,'revision_peak_including_parent_B':peak,'revision_retained_including_parent_B':resident},'process_trials':{mode:[json.loads(subprocess.check_output([sys.executable,str(HERE/'benchmark_provenance.py'),'--worker',name,mode],text=True,timeout=90)) for _ in range(opt.process_repeats)] for mode in ('fresh','cold_revision','compact_compile')}}
    print(json.dumps(output,indent=2))
if __name__=='__main__': main()
