"""Storage versus allocation cost for exact context map certificates."""
import argparse
import json
import platform
import subprocess
import sys
from pathlib import Path
import benchmark_refine as b
import context_fixtures as fx
import seedlean_context as c
import seedlean_refine as r
from dependent_fixtures import N,Z,S,U,V,APP,LAM,PI
H=Path(__file__).resolve().parent
SCALES={'small':(2,4),'medium':(4,12),'large':(6,20)}

def workload(name):
    copies,steps=SCALES[name]
    join=LAM(N,LAM(N,V(1)))
    # Open source term with 2^copies uses of a single hole under a lambda.
    body=V(1)
    for _ in range(copies): body=APP(APP(join,body),body)
    image=V(0)
    for _ in range(steps): image=APP(S,image)
    return r.canonical(fx.mapping((N,),(N,),(image,),LAM(N,body),PI(N,N)))

def run(name,repeats,processes):
    data=workload(name)
    full=c.verify(data); compact=c.verify(data,compact=True)
    if full['mapped_sha256']!=compact['mapped_sha256']: raise RuntimeError('digest disagreement')
    fns={'full_report':lambda:r.canonical(c.verify(data)),
         'compact_report':lambda:r.canonical(c.verify(data,compact=True))}
    x={'source_requests_bytes':len(data),'mapped_output_pair_bytes':full['mapped_output_bytes'],
       'full_report_bytes':len(r.canonical(full)),'compact_report_bytes':len(r.canonical(compact)),
       'logical_work':full['logical_work'],'kernel_work':full['kernel_work'],'oracle_work':full['oracle_work'],
       'hole_occurrences':2**SCALES[name][0],
       'stages':{n:b.measure(f,repeats) for n,f in fns.items()}}
    if processes:
        x['fresh_process']={mode:json.loads(subprocess.check_output(
            [sys.executable,__file__,'--worker',name,mode],timeout=90)) for mode in fns}
    return x

def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--repeats',type=int,default=2)
    p.add_argument('--fixture',choices=list(SCALES)); p.add_argument('--skip-process',action='store_true')
    p.add_argument('--worker',nargs=2)
    a=p.parse_args()
    if a.worker:
        name,mode=a.worker; before=b.rss(); data=workload(name); baseline=b.rss()
        out=r.canonical(c.verify(data,compact=mode=='compact_report'))
        print(json.dumps({'startup':before,'before_stage':baseline,'after':b.rss(),'report_bytes':len(out)})); return
    if not 1<=a.repeats<=5: p.error('repeats 1..5')
    print(json.dumps({'version':c.VERSION,'platform':platform.platform(),'python':platform.python_version(),
        'repeats':a.repeats,'method':'Separate untraced timing and tracemalloc trials; prebuilt input bytes excluded; parsing, type formation, exact checking, two independent checkers, map replay, hashing and report serialization included. Fresh process high-water includes interpreter, imports, input and allocator; no hard RSS guarantee. Compact report drops output terms; reproduction requires input and verifier. Not equivalent to standalone proof data.',
        'native':'UNMEASURED','fixtures':{n:run(n,a.repeats,not a.skip_process) for n in ([a.fixture] if a.fixture else SCALES)}},sort_keys=True,indent=2))
if __name__=='__main__': main()
