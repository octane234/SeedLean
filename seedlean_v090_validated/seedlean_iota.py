#!/usr/bin/env python3
"""Bounded beta/closed-delta/iota complete development and finite triangle checks.
Not normalization, typing, or a decision procedure for conversion.
"""
import argparse,json,sys,re
from pathlib import Path
import seedlean_refine as r
import seedlean_dependent as d
import seedlean_context as c
import seedlean_reduction as red
import formal_model as named
VERSION='0.8.8';MAX_GLOBALS=32;MAX_OUTCOMES=128
need,cap=r.need,r.cap
def freeze(t,w,depth=1):
    w.tick();cap(depth<=r.MAX_DEPTH,'input depth')
    need(type(t) is list and len(t) in (2,3),'term shape')
    k=t[0];need(type(k) is str,'tag')
    if k in ('s','v'):
        need(len(t)==2 and r.integer(t[1],0,9999),'sort/index');return tuple(t)
    if k=='c':
        need(len(t)==2 and type(t[1]) is str and len(t[1])<=128,'constant shape')
        need(d.primitive_type(t[1]) is not None or re.fullmatch(r'g\.[A-Za-z][A-Za-z0-9_.]*',t[1]) is not None,'constant name')
        return tuple(t)
    need(k in ('a','p','l') and len(t)==3,'constructor')
    return k,freeze(t[1],w,depth+1),freeze(t[2],w,depth+1)
def parse(data,w):
    cap(len(data)<=c.MAX_INPUT,'input bytes')
    o=json.loads(data,object_pairs_hook=r.no_duplicates,parse_constant=lambda _:(_ for _ in ()).throw(r.Failure('nonfinite JSON')))
    r.exact_keys(o,('version','ambient','globals','term','mode'))
    need(o['version']==VERSION and r.integer(o['ambient'],0,256) and o['mode'] in ('develop','triangle'),'version/ambient/mode')
    g=o['globals'];need(type(g) is dict,'globals object');cap(len(g)<=MAX_GLOBALS,'globals limit')
    env={}
    for k,t in g.items():
        need(type(k) is str and len(k)<=128 and re.fullmatch(r'g\.[A-Za-z][A-Za-z0-9_.]*',k) is not None,'global name')
        v=freeze(t,w);need(d.scoped(v,0,w) and named.scoped(v,0),'open global value');env[k]=v
    t=freeze(o['term'],w);need(d.scoped(t,o['ambient'],w) and named.scoped(t,o['ambient']),'source scope')
    return dict(o,globals=env,term=t)
def contract(b,x,n,w,oracle=False):
    bs,uses=red.size_and_uses(b,w,True);xs,_=red.size_and_uses(x,w)
    cap(bs+uses*(xs-1)<=r.MAX_EXPANDED,'beta expansion')
    if oracle:
        w.tick(bs+xs+bs+uses*(xs-1));y=named.named_subst(b,x,n,0)
    else:y=d.subst(b,x,0,w)
    need(d.scoped(y,n,w),'contractum scope')
    return y
Z=('c','Nat.zero');SUCC=('c','Nat.succ')
def A(f,x):return ('a',f,x)
def rec(u,p,z,s,n):return A(A(A(A(('c',u),p),z),s),n)
def iota(t):
    # Fixed-depth binary-tree discrimination; exact saturation only.
    match t:
        case ('a',('a',('a',('a',('c',u),p),z),s),x) if d.s.REC_NAME.fullmatch(u):
            if x==Z:return u,p,z,s,None
            if x[0]=='a' and x[1]==SUCC:return u,p,z,s,x[2]
    return None
def develop(t,g,n,w):
    w.tick();k=t[0]
    if k=='c':return g.get(t[1],t)
    if k in ('v','s'):return t
    f,x=t[1:]
    hit=iota(t)
    if hit is not None:
        u,p,z,s,pred=hit
        # Zero erases the motive and step; successor duplicates the reducts.
        dz=develop(z,g,n,w)
        if pred is None:return dz
        dp,ds,dn=(develop(v,g,n,w) for v in (p,s,pred))
        out=A(A(ds,dn),rec(u,dp,dz,ds,dn));red.size_and_uses(out,w)
        return out
    if k=='a' and f[0]=='l':
        b=develop(f[2],g,n+1,w);a=develop(x,g,n,w)
        return contract(b,a,n,w)
    out=(k,develop(f,g,n,w),develop(x,g,n+(k!='a'),w))
    red.size_and_uses(out,w);return out
def oracle_develop(t,g,n,w):
    # Traverse globally freshly named terms. Delta bodies are converted afresh
    # in empty context, not substituted as if they possessed free names.
    import itertools
    ctx=tuple(range(n));names=named.Names(itertools.count(n))
    def walk(x,depth):
        w.tick();cap(depth<=r.MAX_DEPTH,'oracle depth');k=x[0]
        if k=='c' and x[1] in g:
            y=g[x[1]];red.size_and_uses(y,w);return named.to_named(y,(),names)
        if k in ('c','s','n'):return x
        if k in ('l','p'):return (k,x[1],walk(x[2],depth+1),walk(x[3],depth+1))
        f,a=x[1:];df,da=walk(f,depth+1),walk(a,depth+1)
        source_head=x;args=[];dst_head=('a',df,da);dargs=[]
        while source_head[0]=='a':
            args.append(source_head[2]);source_head=source_head[1];w.tick()
        while dst_head[0]=='a':
            dargs.append(dst_head[2]);dst_head=dst_head[1];w.tick()
        # Take the four developed arguments from the same binary spine.
        # Do not inspect newly exposed heads as source redexes.
        if source_head[0]=='c' and d.s.REC_NAME.fullmatch(source_head[1]) and len(args)==4:
            n0=args[0]
            if n0==Z:
                need(len(dargs)==4 and dst_head==source_head,'oracle recursor spine')
                return dargs[2]
            if n0[0]=='a' and n0[1]==SUCC:
                need(len(dargs)==4 and dst_head==source_head and dargs[0][0]=='a' and dargs[0][1]==SUCC,'oracle successor spine')
                dn=dargs[0][2];p,z,s=dargs[3],dargs[2],dargs[1]
                v=A(A(s,dn),rec(source_head[1],p,z,s,dn))
                return v
        if f[0]=='l':
            # Bound expansion before replacing by measuring named bodies.
            def stats(z,target=None):
                todo=[z];count=uses=0
                while todo:
                    v=todo.pop();w.tick();count+=1;cap(count<=r.MAX_EXPANDED,'oracle expansion')
                    if v[0]=='n' and v[1]==target:uses+=1
                    if v[0]=='a':todo.extend(v[1:])
                    elif v[0] in ('p','l'):todo.extend(v[2:])
                return count,uses
            bs,uses=stats(df[3],df[1]);xs,_=stats(da)
            cap(bs+uses*(xs-1)<=r.MAX_EXPANDED,'oracle beta expansion')
            w.tick(bs+uses*(xs-1));return named.replace(df[3],df[1],da)
        return ('a',df,da)
    y=walk(named.to_named(t,ctx,names),1)
    todo=[y];count=0
    while todo:
        v=todo.pop();w.tick();count+=1;cap(count<=r.MAX_EXPANDED,'oracle expansion')
        if v[0]=='a':todo.extend(v[1:])
        elif v[0] in ('p','l'):todo.extend(v[2:])
    out=named.from_named(y,ctx)
    red.size_and_uses(out,w)
    need(d.scoped(out,n,w),'oracle scope');return out
def outcomes(t,g,n,w):
    """Enumerate all distinct immediate Par targets, using named substitution.
    A finite case checker, intentionally abstains on excessive branching.
    """
    w.tick();k=t[0]
    if k=='c':return {t,g.get(t[1],t)}
    if k in ('s','v'):return {t}
    f,x=t[1:];left=outcomes(f,g,n,w);right=outcomes(x,g,n+(k!='a'),w);ans=set()
    def add(y):
        w.tick();red.size_and_uses(y,w);need(d.scoped(y,n,w),'outcome scope');ans.add(y);cap(len(ans)<=MAX_OUTCOMES,'parallel outcome count')
    for a in left:
        for b in right:add((k,a,b))
    if k=='a' and f[0]=='l':
        # Domain development is discarded by beta; reflexivity witnesses it.
        for b in outcomes(f[2],g,n+1,w):
            for a in right:add(contract(b,a,n,w,oracle=True))
    if k=='a':
        head=t;args=[]
        while head[0]=='a':
            args.append(head[2]);head=head[1];w.tick()
        if head[0]=='c' and d.s.REC_NAME.fullmatch(head[1]) and len(args)==4:
            pred,step,base,motive=args
            if pred==Z:
                for z in outcomes(base,g,n,w):add(z)
            elif pred[0]=='a' and pred[1]==SUCC:
                import itertools
                pools=[outcomes(v,g,n,w) for v in (motive,base,step,pred[2])]
                for p,z,s,k0 in itertools.product(*pools):
                    add(A(A(s,k0),rec(head[1],p,z,s,k0)))
    return ans
def verify(data,limit=c.MAX_WORK,compact=False):
    w=d.Work(limit);q=parse(data,w);t,g,n=q['term'],q['globals'],q['ambient']
    try:
        a=develop(t,g,n,w);need(d.scoped(a,n,w),'developed scope')
        b=oracle_develop(t,g,n,w);need(d.equal(a,b,w),'independent development mismatch')
        count=None
        if q['mode']=='triangle':
            os=outcomes(t,g,n,w);need(a in os,'development missing from parallel outcomes')
            for y in os:need(a in outcomes(y,g,n,w),'finite triangle failure')
            count=len(os)
    except named.ModelError as ex:raise r.Failure('named model rejected') from ex
    out=dict(version=VERSION,mode=q['mode'],development='DUAL_ACCEPT',finite_triangle='ACCEPT' if count is not None else 'NOT_CHECKED',
             outcomes=count,input_sha256=r.sha(r.canonical(q)),result_sha256=r.sha(r.canonical(a)),result_bytes=len(r.canonical(a)),
             logical_work=w.used,native_parallel_specification='NATIVE_PENDING',beta_delta_iota_confluence='NATIVE_PENDING_CLOSED_VALUES',
             full_raw_confluence='NATIVE_PENDING_CLOSED_VALUES',full_pi_injectivity='NATIVE_PENDING_CLOSED_VALUES',python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')
    if not compact:out['developed']=a
    return out
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('request');p.add_argument('--compact',action='store_true');p.add_argument('--work',type=int,default=c.MAX_WORK);a=p.parse_args()
    try:print(json.dumps(verify(r.read(Path(a.request),c.MAX_INPUT),a.work,a.compact),sort_keys=True));return 0
    except (r.Abstain,MemoryError,RecursionError) as ex:print('ABSTAIN:',ex);return 2
    except (r.Failure,ValueError,TypeError,OSError) as ex:print('REJECT:',ex);return 1
if __name__=='__main__':sys.exit(main())
