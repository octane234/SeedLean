#!/usr/bin/env python3
"""Compare checked sequential and fused syntax paths on fixed workloads.
No claim that fusion is universally faster, or that syntax equality admits terms.
"""
import argparse,json,platform,sys,subprocess
import benchmark_refine as b
import seedlean_context as c
import seedlean_naturality as n
import seedlean_refine as r
import seedlean_dependent as d
import naturality_fixtures as fx
from dependent_fixtures import V,N,Z,S,APP,LAM
SCALES={'repeated_32':(5,12,1,False),'repeated_256':(8,20,1,False),
        'under_binder_64':(6,12,1,True),'unused_32':(0,20,32,False)}

def workload(name):
    copies,steps,entries,binder=SCALES[name]
    t=V(1 if binder else 0) if name!='unused_32' else Z
    for _ in range(copies): t=APP(t,t)
    if binder: t=LAM(N,t)
    s=V(0); q=V(0)
    for _ in range(steps):
        s=APP(S,s); q=APP(S,q)
    sig=(s,)*entries; tau=(q,)
    return fx.compose(entries,1,1,sig,tau,t)

def stage(ob,mode,stats=False):
    w=d.Work(); t,s,q=ob['term'],ob['sigma'],ob['tau']
    n.vector(s,ob['n'],ob['m'],w); n.vector(q,ob['m'],ob['k'],w)
    if mode=='sequential':
        intermediate=c.mapped(t,s,ob['n'],ob['m'],w)
        result=c.mapped(intermediate,q,ob['m'],ob['k'],w)
    else:
        intermediate=tuple(c.mapped(x,q,ob['m'],ob['k'],w) for x in s)
        result=c.mapped(t,intermediate,ob['n'],ob['k'],w)
    if not stats: return result
    logical=w.used
    digest,size=c.output_digest(result,None,w)
    _,midbytes=c.output_digest(intermediate,None,w)
    return dict(result_sha256=digest,result_bytes=size,intermediate_canonical_pair_bytes=midbytes,logical_work=logical)

def run(name,repeats,process):
    ob=workload(name)
    data=r.canonical(ob); full=n.verify(data); compact=n.verify(data,compact=True)
    seq=stage(ob,'sequential',True); fused=stage(ob,'fused',True)
    assert seq['result_sha256']==fused['result_sha256']==full['result_sha256']==compact['result_sha256']
    res=dict(input_bytes=len(data),full_report_bytes=len(r.canonical(full)),compact_report_bytes=len(r.canonical(compact)),
        deterministic={'sequential':seq,'fused':fused},end_to_end_work=full['logical_work'],
        stages={mode:b.measure(lambda:stage(ob,mode),repeats) for mode in ('sequential','fused')},
        certificate_stages={mode:b.measure(lambda:r.canonical(n.verify(data,compact=mode=='compact')),repeats)
                            for mode in ('full','compact')})
    if process:
        res['fresh_process']={mode:json.loads(subprocess.check_output([sys.executable,__file__,'--worker',name,mode],timeout=90))
                              for mode in ('sequential','fused')}
    return res

def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--repeats',type=int,default=3)
    p.add_argument('--fixture',choices=list(SCALES)); p.add_argument('--skip-process',action='store_true'); p.add_argument('--worker',nargs=2)
    a=p.parse_args()
    if a.worker:
        name,mode=a.worker; before=b.rss(); ob=workload(name); baseline=b.rss(); result=stage(ob,mode); after=b.rss()
        print(json.dumps(dict(startup=before,before_stage=baseline,after=after))); return
    if not 1<=a.repeats<=5: p.error('repeats 1..5')
    print(json.dumps(dict(version=n.VERSION,platform=platform.platform(),python=platform.python_version(),repeats=a.repeats,
        native='UNMEASURED',method='Both syntax paths validate input image vectors and paired structural replay. Stage timing and tracemalloc exclude prebuilt inputs and final serialization; certificate stages include parsing, both paths, digests and report serialization. Intermediate bytes are canonical expanded pair encodings, not live memory. RSS is process high-water and includes interpreter/inputs. No hard RSS bound or universal superiority. Compact output requires original request and verifier.',
        fixtures={name:run(name,a.repeats,not a.skip_process) for name in ([a.fixture] if a.fixture else SCALES)}),sort_keys=True,indent=2))
if __name__=='__main__': main()
