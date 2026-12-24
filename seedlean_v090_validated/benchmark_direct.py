"""Reproducible comparison of expanded versus shared direct audits; native optional."""
import argparse, json, platform, sys, subprocess, gzip
from pathlib import Path
import seedlean_direct as x, seedlean_interop as old, seedlean_dag as d, seedlean as s
from benchmark_interop import workload, measure, rss
from reference_direct import compare
HERE=Path(__file__).resolve().parent
NAMES=['demo','arithmetic','add_comm','arithmetic_target','repeat_128','repeat_512']
def fixture(name): return (workload('arithmetic'),['add_comm']) if name=='arithmetic_target' else (workload(name),[])
def run_one(name,repeats,process,native=False,timeout=420):
    parent,targets=fixture(name); k,selected,raw,rr,rm=x.prepare(parent,targets,'raw'); _,_,shared,sr,sm=x.prepare(parent,targets,'shared')
    _,nd,legacy,lr=old.prepare(selected); count=compare(shared,selected)
    data=dict(parent_bytes=len(parent),selected_bytes=len(selected),raw_source_bytes=len(raw),shared_source_bytes=len(shared),legacy_source_bytes=len(legacy),legacy_ndjson_bytes=len(nd),legacy_receipt_bytes=len(lr),raw_receipt_bytes=len(rr),shared_receipt_bytes=len(sr),raw_bundle_bytes=len(selected)+len(raw)+len(rr),shared_bundle_bytes=len(selected)+len(shared)+len(sr),legacy_bundle_bytes=len(nd)+len(legacy)+len(lr),gzip_raw_source_bytes=len(gzip.compress(raw,mtime=0)),gzip_shared_source_bytes=len(gzip.compress(shared,mtime=0)),dictionary_nodes=count,expanded_nodes=sm['expanded_nodes'],declarations=len(k.env),theorems=sm['theorems'],parent_work_units=sm['parent_logical_work'],selected_work_units=k.total_steps,prepare_admission_work=sm['prepare_admission_work'],selected_sha256=x.sha(selected),raw_source_sha256=x.sha(raw),shared_source_sha256=x.sha(shared))
    stages={'dag_check_selected':lambda:d.admit(d.decode(selected)[0]),'legacy_prepare_selected':lambda:old.prepare(selected),'raw_render_prebuilt':lambda:x.raw_source(k),'shared_render_prebuilt':lambda:x.shared_source(k,selected),'raw_prepare':lambda:x.prepare(parent,targets,'raw'),'shared_prepare':lambda:x.prepare(parent,targets,'shared')}
    for stage,fn in stages.items(): data[stage]=measure(fn,repeats)
    if process:
        for stage in ('raw_prepare','shared_prepare'):
            o=subprocess.check_output([sys.executable,str(HERE/'benchmark_direct.py'),'--child',name,stage]); data[stage+'_process']=json.loads(o)
    if native:
        for layout,src in [('raw',raw),('shared',shared)]:
            try:
                r=x.run_native(k,selected,src,layout,timeout=timeout)
                data['native_'+layout]={v:r[v] for v in ['native_kernel','elapsed_s','lean_version','audited_declarations','stdout_sha256','stderr_sha256']}
            except x.Abstain as e: data['native_'+layout]={'native_kernel':'UNVERIFIED','status':'ABSTAIN','diagnostic':str(e)}
            except s.Reject as e: data['native_'+layout]={'native_kernel':'UNVERIFIED','status':'REJECT','diagnostic':str(e)}
    return data

def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--fixture',choices=NAMES); p.add_argument('--repeats',type=int,default=3); p.add_argument('--skip-process',action='store_true'); p.add_argument('--native',action='store_true'); p.add_argument('--timeout',type=int,default=420); p.add_argument('--child',nargs=2); a=p.parse_args()
    if a.child:
        parent,targets=fixture(a.child[0]); start=rss(); result=x.prepare(parent,targets,a.child[1].split('_')[0]); print(json.dumps({'pre_stage_peak_B':start,'process_peak_B':rss()})); return
    if a.repeats<1: p.error('positive repetitions required')
    names=[a.fixture] if a.fixture else NAMES
    print(json.dumps({'python':sys.version.split()[0],'platform':platform.platform(),'repeats':a.repeats,'native_attempted':a.native,'method':'Warm median timing; separate tracemalloc peak/retained allocations; process high-water one fresh child including imports and fixture loading. Prebuilt render excludes existing terms. Legacy prepare checks selected input only; direct prepare checks whole parent and re-admits selected scope. Native timing includes version invocation; no native RSS. Bundle byte counts exclude original input for both; raw/shared include selected DAG. Gzip is storage-only comparison.','fixtures':{n:run_one(n,a.repeats,not a.skip_process,a.native,a.timeout) for n in names}},indent=2,sort_keys=True))
if __name__=='__main__': main()
