"""Primitive-only, bounded path reduction and context conversion certificates.
Two endpoint checkers + independently reconstructed directed contraction.
No executable-to-declarative soundness theorem; no normalization guarantee.
"""
import argparse,hashlib,json,sys
from pathlib import Path
import seedlean_refine as r
import seedlean_dependent as d
import seedlean_context as c
import seedlean_reduction as red
import seedlean_iota as io
import seedlean as kernel
import formal_model as named
VERSION='0.8.9';MAX_STEPS=64
need,cap=r.need,r.cap
def parse(data,w):
    cap(len(data)<=c.MAX_INPUT,'input bytes')
    o=json.loads(data,object_pairs_hook=r.no_duplicates,
                 parse_constant=lambda _:(_ for _ in ()).throw(r.Failure('invalid JSON number')))
    need(type(o) is dict and o.get('version')==VERSION,'version')
    mode=o.get('mode')
    if mode=='reduce':r.exact_keys(o,('version','mode','context','term','type','paths'))
    elif mode=='context':r.exact_keys(o,('version','mode','context','target','term','type'))
    else:raise r.Failure('mode')
    for key in ('context','target'):
        if key not in o:continue
        need(type(o[key]) is list,'context shape')
        cap(len(o[key])<=c.MAX_CONTEXT,'context length')
        o[key]=tuple(c.freeze(t,w) for t in o[key])
    for key in ('term','type'):o[key]=c.freeze(o[key],w)
    if mode=='reduce':
        ps=o['paths'];need(type(ps) is list and 1<=len(ps)<=MAX_STEPS,'path count')
        for p in ps:
            need(type(p) is list and all(type(i) is int and i in (0,1) for i in p),'path index')
            cap(len(p)<=r.MAX_DEPTH,'path depth')
        o['paths']=tuple(tuple(p) for p in ps)
    return o

def direct(t,n,w):
    w.tick()
    if t[0]=='a' and t[1][0]=='l':
        return red.beta(t,(),n,w),'beta'  # root handled by wrapper
    hit=io.iota(t)
    need(hit is not None,'not a root beta/iota redex')
    u,p,z,s,k=hit
    out=z if k is None else io.A(io.A(s,k),io.rec(u,p,z,s,k))
    red.size_and_uses(out,w);return out,('iota_zero' if k is None else 'iota_succ')

def reduce_at(t,path,n,w):
    # Iterative path rebuilding; direct() is only used at the selected root.
    trail=[];v=t
    for i in path:
        w.tick();need(v[0] in ('a','p','l'),'path enters atom')
        trail.append((v,i));n+=int(i==1 and v[0]!='a');v=v[i+1]
    out,kind=direct(v,n,w)
    for v,i in reversed(trail):out=(v[0],out,v[2]) if i==0 else (v[0],v[1],out)
    red.size_and_uses(out,w)
    return out,kind

def replay(before,after,path,n,w):
    # Check unchanged siblings, then independently reconstruct the root.
    for i in path:
        w.tick();need(before[0]==after[0] and before[0] in ('a','p','l'),'path constructor mismatch')
        need(d.equal(before[2-i],after[2-i],w),'off-path mutation')
        n+=int(i==1 and before[0]!='a')
        before,after=before[i+1],after[i+1]
    if before[0]=='a' and before[1][0]=='l':
        red.replay_pair(before,after,(),n,w);return 'beta'
    h=before;args=[]
    while h[0]=='a':
        w.tick();args.append(h[2]);h=h[1]
    need(len(args)==4 and h[0]=='c' and kernel.REC_NAME.fullmatch(h[1]) is not None,'oracle recursor saturation')
    k,s,z,p=args
    if k==('c','Nat.zero'):
        expected=z;kind='iota_zero'
    else:
        need(k[0]=='a' and k[1]==('c','Nat.succ'),'oracle iota discriminant')
        pred=k[2];spine=h
        for arg in (p,z,s,pred):spine=('a',spine,arg)
        expected=('a',('a',s,pred),spine);kind='iota_succ'
    need(d.equal(expected,after,w),'independent iota mismatch')
    return kind

def scope(g,t,a,w):
    need(d.context_scoped(g,w) and d.scoped(t,len(g),w) and d.scoped(a,len(g),w),'scope')
def verify(data,limit=c.MAX_WORK,compact=False):
    w=d.Work(limit);dual=c.Dual(limit);o=parse(data,w)
    g,t,a=(o[k] for k in ('context','term','type'))
    try:
        scope(g,t,a,w);sem=dual.context(g);dual.form(g,sem,a);dual.at(g,sem,t,a)
        initial,_=c.output_digest(t,a,w)
        chain=hashlib.sha256(b'SeedLean089-subject-v1\0'+bytes.fromhex(initial))
        kinds=[];converted=0;checked_entries=0
        if o['mode']=='reduce':
            for p in o['paths']:
                y,kind=reduce_at(t,p,len(g),w)
                need(replay(t,y,p,len(g),w)==kind,'rule disagreement')
                need(d.scoped(y,len(g),w),'target scope')
                dual.at(g,sem,y,a)
                inferred=dual.k.infer(y,g)
                if not d.equal(inferred,a,w):converted+=1
                digest,_=c.output_digest(y,a,w)
                chain.update(r.canonical([p,kind,digest]));kinds.append(kind);t=y
        else:
            h=o['target'];scope(h,t,a,w);need(len(g)==len(h),'context length mismatch')
            hs=dual.context(h)
            # Compare declaration types in their original tail scope; both
            # contexts are independently formed, in both checkers.
            for i,(x,y) in enumerate(zip(g,h)):
                need(dual.k.equal(x,y),'nonconvertible declaration pair')
                n=len(g)-i-1;env=tuple(('free',j) for j in reversed(range(n)))
                need(dual.o.quote(dual.o.eval(x,env),n)==dual.o.quote(dual.o.eval(y,env),n),'oracle context conversion mismatch')
                checked_entries+=1
            dual.form(h,hs,a);dual.at(h,hs,t,a)
            chain.update(r.canonical(h))
        digest,size=c.output_digest(t,a,w)
    except kernel.Reject as ex:
        if 'budget' in str(ex).lower():raise r.Abstain('checker resource limit') from ex
        raise r.Failure('endpoint checker rejected: '+str(ex)) from ex
    except named.ModelError as ex:raise r.Failure('independent syntax rejected') from ex
    out=dict(version=VERSION,mode=o['mode'],certificate='DUAL_ACCEPT',
      syntax_replay='INDEPENDENT_ACCEPT' if o['mode']=='reduce' else 'NOT_APPLICABLE',
      input_sha256=r.sha(r.canonical(o)),result_sha256=digest,result_bytes=size,
      chain_sha256=chain.hexdigest(),steps=len(kinds),rules=kinds,converted_steps=converted,
      checked_context_entries=checked_entries,logical_work=w.used,kernel_work=dual.k.budget.used,
      oracle_work=dual.o.steps,native_subject_specification='NATIVE_PENDING',
      general_raw_subject_reduction='NATIVE_PENDING_CHECKED_ENV_WF_CONTEXT',
      python_implementation_soundness='UNPROVEN',normalization='UNPROVEN',external_meaning='UNVERIFIED')
    if not compact:out.update(term=t,type=a)
    return out
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('request',type=Path)
    p.add_argument('--work',type=int,default=c.MAX_WORK);p.add_argument('--compact',action='store_true');a=p.parse_args()
    try:print(json.dumps(verify(r.read(a.request,c.MAX_INPUT),a.work,a.compact),sort_keys=True));return 0
    except (r.Abstain,RecursionError,MemoryError) as ex:print('ABSTAIN:',ex);return 2
    except (r.Failure,ValueError,TypeError,KeyError,OSError) as ex:print('REJECT:',ex);return 1
if __name__=='__main__':sys.exit(main())
