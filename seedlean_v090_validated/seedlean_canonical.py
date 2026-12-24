"""Bounded evaluator for the zero/succ/add grammar only.

Returns exact natural values and optionally independently replayed raw traces.
Neither this Python implementation nor arbitrary raw normalization is proved
sound by the native Lean specification. No input is treated as arbitrary Term.
"""
import argparse,json,sys
from pathlib import Path
import seedlean_refine as r
import seedlean_dependent as d
import seedlean_subject as sub
from dependent_fixtures import N,Z,S,V,APP as A,LAM as L
from iota_fixtures import rec

VERSION='0.9.0'
MAX_INPUT=16384
MAX_NODES=64
MAX_DEPTH=12
MAX_VALUE=32
MAX_TRACE=512
need,cap=r.need,r.cap

def freeze(x,depth=1,count=None):
    if count is None:count=[0]
    cap(depth<=MAX_DEPTH,'arithmetic depth')
    count[0]+=1;cap(count[0]<=MAX_NODES,'arithmetic nodes')
    need(type(x) is list and bool(x),'arithmetic expression')
    tag=x[0]
    if tag=='zero':need(len(x)==1,'zero arity');return ('zero',)
    if tag=='succ':need(len(x)==2,'succ arity');return ('succ',freeze(x[1],depth+1,count))
    if tag=='add':need(len(x)==3,'add arity');return ('add',freeze(x[1],depth+1,count),freeze(x[2],depth+1,count))
    raise r.Failure('arithmetic tag')

def compute(x):
    if x[0]=='zero':return 0
    if x[0]=='succ':return 1+compute(x[1])
    return compute(x[1])+compute(x[2])

def oracle(x):
    pending=[x];v=0
    while pending:
        t=pending.pop()
        if t[0]=='succ':v+=1;pending.append(t[1])
        elif t[0]=='add':pending.extend(t[1:])
    return v

def numeral(n):
    t=Z
    for _ in range(n):t=A(S,t)
    return t

def add(a,b):return rec(1,L(N,N),a,L(N,L(N,A(S,V(0)))),b)
def embed(x):
    if x[0]=='zero':return Z
    if x[0]=='succ':return A(S,embed(x[1]))
    return add(embed(x[1]),embed(x[2]))

def paths(x,p=()):
    if x[0]=='succ':yield from paths(x[1],p+(1,))
    elif x[0]=='add':
        yield from paths(x[1],p+(0,0,1))
        yield from paths(x[2],p+(1,))
        for _ in range(compute(x[2])):
            yield p;yield p+(0,);yield p
            p=p+(1,)
        yield p

def normalize(x,trace=True):
    n=compute(x);cap(n<=MAX_VALUE,'numeral bound')
    need(n==oracle(x),'evaluator disagreement')
    t=embed(x);target=numeral(n);steps=[]
    if trace:
        ps=list(paths(x));cap(len(ps)<=MAX_TRACE,'trace bound')
        w=d.Work()
        for p in ps:
            out,kind=sub.reduce_at(t,p,0,w)
            need(sub.replay(t,out,p,0,w)==kind,'independent replay disagreement')
            steps.append(kind);t=out
        need(t==target,'target disagreement')
    return dict(value=n,normal_form=target,trace_steps=len(steps),
      trace_verified=trace,step_kinds=steps)

def verify(data):
    cap(len(data)<=MAX_INPUT,'input bytes')
    q=json.loads(data,object_pairs_hook=r.no_duplicates,
        parse_constant=lambda _: (_ for _ in ()).throw(r.Failure('invalid JSON number')))
    r.exact_keys(q,('version','left','right'))
    need(q['version']==VERSION,'version')
    a,b=(normalize(freeze(q[k])) for k in ('left','right'))
    return dict(version=VERSION,left=a,right=b,equal=a['value']==b['value'],
      restricted_arithmetic='DUAL_EVAL_TRACE_ACCEPT',
      native_canonical_specification='UNVERIFIED',python_implementation_soundness='UNPROVEN',
      general_normalization='UNPROVEN',external_meaning='UNVERIFIED')

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('input',type=Path);a=p.parse_args()
    try: print(json.dumps(verify(a.input.read_bytes()),sort_keys=True,indent=2));return 0
    except (r.Abstain,MemoryError,RecursionError) as ex:print('ABSTAIN:',ex);return 2
    except (r.Failure,ValueError,TypeError,KeyError,OSError) as ex:print('REJECT:',ex);return 1
if __name__=='__main__':sys.exit(main())
