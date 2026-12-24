#!/usr/bin/env python3
"""Bounded substitution composition and beta naturality certificates.
Syntax equality is not type admission. Typed mode rechecks every map obligation.
"""
import argparse
import json
import sys
from pathlib import Path
import seedlean_context as c
import seedlean_dependent as d
import seedlean_refine as r
import seedlean as kernel

VERSION='0.8.2'
need,cap=r.need,r.cap
LIMIT=c.MAX_CONTEXT
MAX_INPUT=c.MAX_INPUT

def parse(data,w):
    cap(len(data)<=MAX_INPUT,'input bytes')
    ob=json.loads(data,object_pairs_hook=r.no_duplicates,
        parse_constant=lambda _: (_ for _ in ()).throw(r.Failure('nonfinite JSON')))
    need(type(ob) is dict,'request object')
    mode=ob.get('mode')
    common=('version','mode','sigma')
    if mode in ('compose','rename'):
        keys=common+('n','m','k','tau','term')
    elif mode=='typed_compose':
        keys=common+('source','middle','target','tau','term','type')
    elif mode=='beta':
        keys=common+('n','m','argument','body')
    else: raise r.Failure('unsupported mode')
    r.exact_keys(ob,keys); need(ob['version']==VERSION,'version')
    for k in ('n','m','k'):
        if k in ob: need(r.integer(ob[k],0,LIMIT),'ambient bound')
    for k in ('source','middle','target','sigma','tau'):
        if k in ob:
            need(type(ob[k]) is list,'vector shape')
            cap(len(ob[k])<=LIMIT,'vector limit')
            ob[k]=tuple(c.freeze(x,w) for x in ob[k])
    for k in ('term','type','argument','body'):
        if k in ob: ob[k]=c.freeze(ob[k],w)
    return ob

def vector(images,n,m,w):
    need(len(images)==n,'complete image vector')
    for im in images: need(d.scoped(im,m,w),'image target scope')

def compose_images(sigma,tau,n,m,k,w):
    vector(sigma,n,m,w); vector(tau,m,k,w)
    return tuple(c.mapped(im,tau,m,k,w) for im in sigma)

def same(a,b,w):
    need(d.equal(a,b,w),'naturality disagreement')

def head(x,n):
    return (x,)+tuple(('v',i) for i in range(n))

def extend(sigma,n,m,w):
    cap(max(n,m)+1<=LIMIT,'extended context bound')
    vector(sigma,n,m,w)
    out=(('v',0),)+tuple(d.lift(im,1,0,w) for im in sigma)
    for im,sh in zip(sigma,out[1:]): c.check_lifted(im,sh,1,w)
    vector(out,n+1,m+1,w)
    return out

def execute(ob,w,dual):
    mode=ob['mode']; sigma=ob['sigma']
    if mode=='typed_compose':
        g,h,j=(ob[k] for k in ('source','middle','target'))
        tau,t,a=(ob[k] for k in ('tau','term','type'))
        fused=compose_images(sigma,tau,len(g),len(h),len(j),w)
        mt,ma=c.validate_map(g,h,sigma,t,a,w,dual)
        st,sa=c.validate_map(h,j,tau,mt,ma,w,dual)
        ft,fa=c.validate_map(g,j,fused,t,a,w,dual)
        same(st,ft,w); same(sa,fa,w)
        return ft,fa,fused,len(g),len(j)
    n,m=ob['n'],ob['m']
    if mode=='beta':
        x,b=ob['argument'],ob['body']
        vector(sigma,n,m,w)
        need(d.scoped(x,n,w) and d.scoped(b,n+1,w),'beta source scope')
        ext=extend(sigma,n,m,w)
        mapped_arg=c.mapped(x,sigma,n,m,w)
        body=c.mapped(b,ext,n+1,m+1,w)
        contracted=c.mapped(b,head(x,n),n+1,n,w)
        same(contracted,d.subst(b,x,0,w),w)
        left=c.mapped(contracted,sigma,n,m,w)
        right=c.mapped(body,head(mapped_arg,m),m+1,m,w)
        same(right,d.subst(body,mapped_arg,0,w),w)
        same(left,right,w)
        return left,None,ext,n,m
    k,tau,t=ob['k'],ob['tau'],ob['term']
    if mode=='rename': need(all(x[0]=='v' for x in sigma+tau),'renaming images must be variables')
    fused=compose_images(sigma,tau,n,m,k,w)
    intermediate=c.mapped(t,sigma,n,m,w)
    left=c.mapped(intermediate,tau,m,k,w); right=c.mapped(t,fused,n,k,w)
    same(left,right,w)
    return right,None,fused,n,k

def verify(data,limit=c.MAX_WORK,compact=False):
    w=d.Work(limit); dual=c.Dual(limit)
    ob=parse(data,w)
    try: t,a,images,n,k=execute(ob,w,dual)
    except kernel.Reject as ex:
        if 'budget' in str(ex).lower(): raise r.Abstain('kernel budget') from ex
        raise r.Failure('independent kernel disagreement: '+str(ex)) from ex
    sha,size=c.output_digest(t,a,w)
    image_sha,image_size=c.output_digest(images,None,w)
    out={'version':VERSION,'mode':ob['mode'],'syntax_certificate':'ACCEPT',
        'typed_certificate':'DUAL_ACCEPT' if a is not None else 'NOT_CHECKED',
        'source_entries':n,'target_entries':k,'input_sha256':r.sha(r.canonical(ob)),
        'result_sha256':sha,'result_bytes':size,'image_table_sha256':image_sha,
        'image_table_bytes':image_size,'logical_work':w.used,
        'kernel_work':dual.k.budget.used,'oracle_work':dual.o.steps,
        'native_naturality_specification':'UNVERIFIED','general_typed_substitution':'UNPROVEN',
        'python_implementation_soundness':'UNPROVEN','external_meaning':'UNVERIFIED'}
    if not compact: out.update(term=t,type=a,images=images)
    return out

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('request'); p.add_argument('--work',type=int,default=c.MAX_WORK); p.add_argument('--compact',action='store_true')
    a=p.parse_args()
    try: print(json.dumps(verify(r.read(Path(a.request),MAX_INPUT),a.work,a.compact),sort_keys=True)); return 0
    except (r.Abstain,MemoryError,RecursionError) as e: print('ABSTAIN:',e); return 2
    except (r.Failure,ValueError,OSError,UnicodeError) as e: print('REJECT:',e); return 1
if __name__=='__main__': sys.exit(main())
