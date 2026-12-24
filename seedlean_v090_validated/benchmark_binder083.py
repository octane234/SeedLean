#!/usr/bin/env python3
"""Syntax extension strategy comparison and checked typed certificate measurements."""
import argparse,json,platform,sys,subprocess
import benchmark_refine as measure
import seedlean_context as c
import seedlean_binder as b
import seedlean_dependent as d
import seedlean_naturality as n
import seedlean_refine as r
import binder_fixtures as fx
from dependent_fixtures import V,N,S,APP,LAM
SCALES={'depth_1':(8,1,24,1),'depth_8':(8,1,24,8),'depth_24':(8,1,24,24),'empty_24':(0,1,0,24)}
TYPED={'typed_8':(3,6),'typed_64':(6,12)}

def workload(name):
    ns,nt,steps,depth=SCALES[name]; t=V(0)
    for _ in range(steps): t=APP(S,t)
    return (t,)*ns,ns,nt,depth

def stage(req,mode,stats=False):
    images,ns,nt,depth=req; w=d.Work()
    if mode=='iterated':
        out=images
        for i in range(depth): out=n.extend(out,ns+i,nt+i,w)
    elif mode=='direct': out=b.extend_direct(images,ns,nt,depth,w)
    else: raise ValueError('mode')
    if not stats: return out
    work=w.used; digest,size=c.output_digest(out,None,w)
    return dict(image_table_sha256=digest,image_table_bytes=size,logical_work=work)

def typed_workload(name):
    copies,steps=TYPED[name]
    x=V(0)
    for _ in range(steps): x=APP(S,x)
    join=LAM(N,LAM(N,V(1))); t=V(1)
    for _ in range(copies): t=APP(APP(join,t),t)
    return r.canonical(fx.extend((N,),(N,),(x,),N,t,N))

def run(name,reps,processes):
    req=workload(name)
    direct=stage(req,'direct',True); it=stage(req,'iterated',True)
    assert stage(req,'direct')==stage(req,'iterated')==fx.syntax_one(req[1],req[2],req[3],req[0])
    assert direct['image_table_sha256']==it['image_table_sha256'] and direct['image_table_bytes']==it['image_table_bytes']
    out=dict(input_bytes=len(r.canonical(req)),depth=req[3],source_entries=req[1],target_entries=req[2],
        deterministic={'iterated':it,'direct':direct},stages={m:measure.measure(lambda:stage(req,m),reps) for m in ('iterated','direct')})
    if processes:
        out['fresh_process']={m:json.loads(subprocess.check_output([sys.executable,__file__,'--worker',name,m],timeout=90)) for m in ('iterated','direct')}
    return out

def typed_run(name,reps):
    data=typed_workload(name); full=b.verify(data); compact=b.verify(data,compact=True)
    assert all(full[k]==v for k,v in compact.items())
    return dict(input_bytes=len(data),full_report_bytes=len(r.canonical(full)),compact_report_bytes=len(r.canonical(compact)),
        result_sha256=full['result_sha256'],result_bytes=full['result_bytes'],logical_work=full['logical_work'],
        kernel_work=full['kernel_work'],oracle_work=full['oracle_work'],
        stages={m:measure.measure(lambda:r.canonical(b.verify(data,compact=m=='compact')),reps) for m in ('full','compact')})

def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--repeats',type=int,default=3); p.add_argument('--skip-process',action='store_true'); p.add_argument('--worker',nargs=2)
    a=p.parse_args()
    if a.worker:
        name,mode=a.worker; before=measure.rss(); req=workload(name); baseline=measure.rss(); out=stage(req,mode); after=measure.rss()
        print(json.dumps(dict(startup=before,before_stage=baseline,after=after))); return
    if not 1<=a.repeats<=5: p.error('repeats 1..5')
    print(json.dumps(dict(version=b.VERSION,platform=platform.platform(),python=platform.python_version(),repeats=a.repeats,native='UNMEASURED',
        method='Separate untraced timing and tracemalloc trials. Prebuilt inputs excluded. Iterated path validates every intermediate vector; direct path validates input and final vector and paired lift replay. Equal final expanded output via named oracle. Syntax stages do not check typing. Typed stages independently check base and extended contexts and endpoints, hash and serialize. RSS is process high-water including interpreter and input, not stage-specific, no hard memory guarantee.',
        syntax_fixtures={k:run(k,a.repeats,not a.skip_process) for k in SCALES},
        typed_fixtures={k:typed_run(k,a.repeats) for k in TYPED}),sort_keys=True,indent=2))
if __name__=='__main__': main()
