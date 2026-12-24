#!/usr/bin/env python3
"""Checked finite typed weakening, renaming, binder extension and head substitution.
Independent endpoint rechecks remain mandatory. The Lean metatheory is separate.
"""
import argparse,json,sys
from pathlib import Path
import seedlean_context as c
import seedlean_dependent as d
import seedlean_refine as r
import seedlean_naturality as n
import seedlean as kernel

VERSION='0.8.3'
need,cap=r.need,r.cap
LIMIT=c.MAX_CONTEXT
MAX_INPUT=c.MAX_INPUT

def parse(data,w):
    cap(len(data)<=MAX_INPUT,'input bytes')
    ob=json.loads(data,object_pairs_hook=r.no_duplicates,
        parse_constant=lambda _: (_ for _ in ()).throw(r.Failure('nonfinite JSON')))
    need(type(ob) is dict,'request object')
    mode=ob.get('mode')
    common=('version','mode')
    keys={
        'weakening':common+('source','domain','term','type'),
        'renaming':common+('source','target','images','term','type'),
        'extend':common+('source','target','images','domain','body','body_type'),
        'beta':common+('target','domain','argument','body','body_type')
    }
    need(type(mode) is str and mode in keys,'unsupported mode')
    r.exact_keys(ob,keys[mode]); need(ob['version']==VERSION,'version')
    for k in ('source','target','images'):
        if k in ob:
            need(type(ob[k]) is list,'vector shape')
            cap(len(ob[k])<=LIMIT,'vector limit')
            ob[k]=tuple(c.freeze(x,w) for x in ob[k])
    for k in ('term','type','domain','body','body_type','argument'):
        if k in ob: ob[k]=c.freeze(ob[k],w)
    return ob

def extend_direct(images,ns,nt,depth,w):
    """Fused finite extension by depth binders, syntax only, final scope/replay."""
    need(type(depth) is int and 0<=depth<=LIMIT,'binder depth')
    cap(max(ns,nt)+depth<=LIMIT,'extended context limit')
    n.vector(images,ns,nt,w)
    out=tuple(('v',i) for i in range(depth))+tuple(d.lift(x,depth,0,w) for x in images)
    for i,x in enumerate(out[:depth]): w.tick(); need(x==('v',i),'protected binder')
    for x,y in zip(images,out[depth:]): c.check_lifted(x,y,depth,w)
    n.vector(out,ns+depth,nt+depth,w)
    return out

def renaming_lookup(g,h,images,w):
    """The literal lifted-type equation (not just convertible image types)."""
    n.vector(images,len(g),len(h),w)
    for i,(a,x) in enumerate(zip(g,images)):
        need(x[0]=='v','renaming image is not variable')
        j=x[1]
        src=d.lift(a,i+1,0,w); dst=d.lift(h[j],j+1,0,w)
        mapped=c.mapped(src,images,len(g),len(h),w)
        need(d.equal(mapped,dst,w),'renaming lookup type mismatch')

def execute(ob,w,dual):
    mode=ob['mode']
    if mode=='weakening':
        g,b,t,a=(ob[k] for k in ('source','domain','term','type'))
        cap(len(g)+1<=LIMIT,'extended context limit')
        h=(b,)+g; images=tuple(('v',i+1) for i in range(len(g)))
        renaming_lookup(g,h,images,w)
        mt,ma=c.validate_map(g,h,images,t,a,w,dual)
        n.same(mt,d.lift(t,1,0,w),w); n.same(ma,d.lift(a,1,0,w),w)
        return mt,ma,images,g,h,None
    if mode=='renaming':
        g,h,images,t,a=(ob[k] for k in ('source','target','images','term','type'))
        renaming_lookup(g,h,images,w)
        mt,ma=c.validate_map(g,h,images,t,a,w,dual)
        return mt,ma,images,g,h,None
    if mode=='extend':
        g,h,images,b,t,a=(ob[k] for k in ('source','target','images','domain','body','body_type'))
        cap(max(len(g),len(h))+1<=LIMIT,'extended context limit')
        # Prove the base domain is formed and audit all images, even unused.
        u=c.formed(g,b,w)
        mb,sort=c.validate_map(g,h,images,b,('s',u),w,dual)
        n.same(sort,('s',u),w)
        gp,hp=(b,)+g,(mb,)+h
        extended=extend_direct(images,len(g),len(h),1,w)
        eager=n.extend(images,len(g),len(h),w)
        for x,y in zip(extended,eager): n.same(x,y,w)
        mt,ma=c.validate_map(gp,hp,extended,t,a,w,dual)
        return mt,ma,extended,gp,hp,mb
    h,b,x,t,a=(ob[k] for k in ('target','domain','argument','body','body_type'))
    g=(b,)+h; cap(len(g)<=LIMIT,'extended context limit')
    img=n.head(x,len(h))
    mt,ma=c.validate_map(g,h,img,t,a,w,dual)
    n.same(mt,d.subst(t,x,0,w),w); n.same(ma,d.subst(a,x,0,w),w)
    redex=('a',('l',b,t),x)
    c.exact_at(h,redex,ma,w); dual.at(h,dual.context(h),redex,ma)
    return mt,ma,img,g,h,None

def verify(data,limit=c.MAX_WORK,compact=False):
    w=d.Work(limit); dual=c.Dual(limit); ob=parse(data,w)
    try: t,a,img,g,h,domain=execute(ob,w,dual)
    except kernel.Reject as ex:
        if 'budget' in str(ex).lower(): raise r.Abstain('independent kernel budget') from ex
        raise r.Failure('independent kernel disagreement: '+str(ex)) from ex
    digest,size=c.output_digest(t,a,w); image_digest,image_size=c.output_digest(img,None,w)
    ctx_digest,ctx_size=c.output_digest(g,h,w)
    out=dict(version=VERSION,mode=ob['mode'],typed_certificate='DUAL_ACCEPT',syntax_certificate='ACCEPT',
        input_sha256=r.sha(r.canonical(ob)),result_sha256=digest,result_bytes=size,image_table_sha256=image_digest,
        image_table_bytes=image_size,contexts_sha256=ctx_digest,contexts_bytes=ctx_size,
        source_entries=len(g),target_entries=len(h),logical_work=w.used,kernel_work=dual.k.budget.used,oracle_work=dual.o.steps,
        native_binder_specification='UNVERIFIED',declarative_typed_substitution='NATIVE_PENDING',
        python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')
    if not compact: out.update(term=t,type=a,images=img,source=g,target=h,mapped_domain=domain)
    return out

def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('request'); p.add_argument('--work',type=int,default=c.MAX_WORK); p.add_argument('--compact',action='store_true')
    a=p.parse_args()
    try: print(json.dumps(verify(r.read(Path(a.request),MAX_INPUT),a.work,a.compact),sort_keys=True)); return 0
    except (r.Abstain,MemoryError,RecursionError) as e: print('ABSTAIN:',e); return 2
    except (r.Failure,ValueError,OSError,UnicodeError) as e: print('REJECT:',e); return 1
if __name__=='__main__': sys.exit(main())
