#!/usr/bin/env python3
"""Restricted context-map and beta certificate audit, independent of kernel admission.
Empty user environment; primitive constants only. Exact checking may abstain.
"""
import argparse
import json
import hashlib
import sys
from pathlib import Path
import seedlean as s
import seedlean_refine as r
import seedlean_dependent as d
import reference_interop as ref

VERSION='0.8.1'
MAX_INPUT=256*1024
MAX_CONTEXT=64
MAX_WORK=r.MAX_WORK
need,cap=r.need,r.cap

def freeze(t,w,depth=1):
    w.tick(); cap(depth<=r.MAX_DEPTH,'term input depth')
    need(type(t) is list and len(t) in (2,3) and type(t[0]) is str,'term shape')
    k=t[0]
    if k in ('s','v'):
        need(len(t)==2 and r.integer(t[1],0,9999),'sort or index')
        return tuple(t)
    if k=='c':
        need(len(t)==2 and type(t[1]) is str and len(t[1])<=256 and s.valid_name(t[1]),'constant')
        need(d.primitive_type(t[1]) is not None,'only primitive constants supported')
        return tuple(t)
    need(k in ('p','l','a') and len(t)==3,'term constructor')
    return (k,freeze(t[1],w,depth+1),freeze(t[2],w,depth+1))

def parse(data,w):
    cap(len(data)<=MAX_INPUT,'context input bytes')
    obj=json.loads(data,object_pairs_hook=r.no_duplicates,
                   parse_constant=lambda _: (_ for _ in ()).throw(r.Failure('invalid JSON number')))
    need(type(obj) is dict,'request object')
    mode=obj.get('mode')
    if mode=='map':
        r.exact_keys(obj,('version','mode','source','target','images','term','type'))
    elif mode=='beta':
        r.exact_keys(obj,('version','mode','target','domain','body','body_type','argument'))
    else: raise r.Failure('unsupported request mode')
    need(obj['version']==VERSION,'request version')
    for k in ('source','target','images'):
        if k in obj:
            need(type(obj[k]) is list,'context or image vector')
            cap(len(obj[k])<=MAX_CONTEXT,'context or image length limit')
            obj[k]=tuple(freeze(t,w) for t in obj[k])
    for k in ('term','type','domain','body','body_type','argument'):
        if k in obj: obj[k]=freeze(obj[k],w)
    return obj

def parallel(t,images,w,depth=0):
    """Capture-avoiding simultaneous replacement of free variables.
    Not sequential substitution; images are in a single target context.
    Each traversed node is charged; lifted images are rebuilt only under binders.
    """
    w.tick(); cap(depth<=r.MAX_DEPTH,'parallel binder depth')
    k=t[0]
    if k=='v':
        i=t[1]
        if i<depth: return t
        need(i-depth<len(images),'unmapped variable')
        x=images[i-depth]
        return x if depth==0 else d.lift(x,depth,0,w)
    if k in ('s','c'): return t
    a=parallel(t[1],images,w,depth)
    b=parallel(t[2],images,w,depth+(k!='a'))
    return t if a is t[1] and b is t[2] else (k,a,b)

def check_lifted(src,out,amount,w):
    """Check shifted output by paired traversal, without constructing a term."""
    todo=[(src,out,0)]
    while todo:
        a,b,local=todo.pop(); w.tick()
        need(a[0]==b[0],'lift tag mismatch')
        if a[0]=='v':
            need(b[1]==(a[1]+amount if a[1]>=local else a[1]),'lift index mismatch')
        elif a[0] in ('c','s'):
            need(a==b,'lift atom mismatch')
        else:
            todo.append((a[2],b[2],local+(a[0]!='a')))
            todo.append((a[1],b[1],local))

def check_parallel(src,out,images,w):
    """Independently replay the structural mapping relation.
    A well-typed but wrong replacement must not pass just by type agreement.
    No second output tree or cache is allocated.
    """
    todo=[(src,out,0)]
    while todo:
        a,b,local=todo.pop(); w.tick()
        k=a[0]
        if k=='v':
            if a[1]<local: need(a==b,'protected binder changed')
            else:
                i=a[1]-local; need(i<len(images),'unmapped variable')
                check_lifted(images[i],b,local,w)
        elif k in ('s','c'): need(a==b,'mapped atom changed')
        else:
            need(k==b[0],'mapped constructor changed')
            todo.append((a[2],b[2],local+(k!='a')))
            todo.append((a[1],b[1],local))

def mapped(t,images,n,m,w):
    need(d.scoped(t,n,w),'source outside ambient scope')
    out=parallel(t,images,w)
    need(d.scoped(out,m,w),'mapped term outside target scope')
    check_parallel(t,out,images,w)
    return out

def exact_at(g,t,a,w):
    actual=d.exact_type({},g,t,work=w)
    if actual is None or not d.equal(actual,a,w):
        raise r.Abstain('exact typing obligation not discharged')
    return actual

def formed(g,a,w):
    t=d.exact_type({},g,a,work=w)
    if t is None or t[0]!='s': raise r.Abstain('exact type formation not discharged')
    return t[1]

class Dual:
    """Independently check open contexts using semantic levels and the frozen kernel.
    The reference environment is built by checking tail-relative entries in order.
    """
    def __init__(self,limit):
        self.k=s.Kernel(steps=limit); self.o=ref.Oracle(limit)
    def context(self,g):
        tail=(); sem=(); env=()
        for a in reversed(g):
            self.k.sort_of(a,tail)
            self.o.sort_of(a,sem,env)
            sem=(self.o.eval(a,env),)+sem
            env=(('free',len(tail)),)+env
            tail=(a,)+tail
        return sem,env
    def at(self,g,sem,t,a):
        self.k.check(t,a,g)
        self.o.check(t,self.o.eval(a,sem[1]),*sem)
    def form(self,g,sem,a):
        self.k.sort_of(a,g)
        self.o.sort_of(a,*sem)

def validate_map(g,h,images,t,a,w,dual):
    cap(len(g)<=MAX_CONTEXT and len(h)<=MAX_CONTEXT,'context limit')
    need(len(images)==len(g),'image vector must cover exactly the source context')
    need(d.context_scoped(g,w) and d.context_scoped(h,w),'tail-relative context scope')
    for x in images: need(d.scoped(x,len(h),w),'image target scope')
    need(d.scoped(t,len(g),w) and d.scoped(a,len(g),w),'source scope')
    for ctx in (g,h):
        for i,x in enumerate(ctx): formed(ctx[i+1:],x,w)
    gs,hs=dual.context(g),dual.context(h)
    # Do not retain a matrix of all shifted variable types.
    for i,x in enumerate(images):
        source_type=d.lift(g[i],i+1,0,w)
        check_lifted(g[i],source_type,i+1,w)
        target_type=mapped(source_type,images,len(g),len(h),w)
        formed(h,target_type,w); exact_at(h,x,target_type,w)
        dual.form(h,hs,target_type); dual.at(h,hs,x,target_type)
    formed(g,a,w); exact_at(g,t,a,w)
    dual.form(g,gs,a); dual.at(g,gs,t,a)
    mt=mapped(t,images,len(g),len(h),w)
    ma=mapped(a,images,len(g),len(h),w)
    formed(h,ma,w); exact_at(h,mt,ma,w)
    dual.form(h,hs,ma); dual.at(h,hs,mt,ma)
    return mt,ma

def execute(obj,w,dual):
    mode=obj['mode']
    if mode=='map':
        g,h,images,t,a=(obj[k] for k in ('source','target','images','term','type'))
        mt,ma=validate_map(g,h,images,t,a,w,dual)
        return mt,ma,len(g),len(h)
    h,dom,body,bt,arg=(obj[k] for k in ('target','domain','body','body_type','argument'))
    g=(dom,)+h; cap(len(g)<=MAX_CONTEXT,'context limit')
    images=(arg,)+tuple(('v',i) for i in range(len(h)))
    mt,ma=validate_map(g,h,images,body,bt,w,dual)
    need(d.equal(mt,d.subst(body,arg,0,w),w) and d.equal(ma,d.subst(bt,arg,0,w),w),'head substitution disagreement')
    redex=('a',('l',dom,body),arg)
    exact_at(h,redex,ma,w)
    hs=dual.context(h); dual.at(h,hs,redex,ma)
    return mt,ma,len(g),len(h)

def output_digest(mt,ma,w):
    # Bound and hash canonical output without allocating an expanded JSON buffer.
    encoder=json.JSONEncoder(separators=(',',':'),sort_keys=True,ensure_ascii=True)
    digest=hashlib.sha256(); size=0
    for chunk in encoder.iterencode([mt,ma]):
        b=chunk.encode('ascii'); size+=len(b); w.tick()
        cap(size<=r.MAX_FILE,'mapped output byte contract')
        digest.update(b)
    return digest.hexdigest(),size

def verify(data,limit=MAX_WORK,compact=False):
    w=d.Work(limit); dual=Dual(limit)
    obj=parse(data,w)
    try: mt,ma,ns,nt=execute(obj,w,dual)
    except s.Reject as ex:
        if 'budget' in str(ex).lower(): raise r.Abstain('independent kernel work exhaustion') from ex
        raise r.Failure('independent kernel disagreement: '+str(ex)) from ex
    # Receipts are digests of normalized inputs/outputs, not proof acceptance tokens.
    # Preflight expanded sizes already checked by mapped(); JSON output bounded.
    digest,size=output_digest(mt,ma,w)
    report= {'version':VERSION,'mode':obj['mode'],'context_certificate':'DUAL_ACCEPT',
            'input_sha256':r.sha(r.canonical(obj)),'mapped_sha256':digest,'mapped_output_bytes':size,
            'mapped_term':mt,'mapped_type':ma,'source_entries':ns,'target_entries':nt,
            'logical_work':w.used,'kernel_work':dual.k.budget.used,'oracle_work':dual.o.steps,
            'formal_context_specification':'UNVERIFIED','general_typed_substitution':'UNPROVEN',
            'python_implementation_soundness':'UNPROVEN','external_meaning':'UNVERIFIED'}
    if compact: report.pop('mapped_term'); report.pop('mapped_type')
    return report

def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('request'); p.add_argument('--work',type=int,default=MAX_WORK); p.add_argument('--compact',action='store_true')
    a=p.parse_args()
    try: print(json.dumps(verify(r.read(Path(a.request),MAX_INPUT),a.work,a.compact),sort_keys=True)); return 0
    except (r.Abstain,MemoryError,RecursionError) as e: print('ABSTAIN:',e); return 2
    except (r.Failure,ValueError,OSError,UnicodeError) as e: print('REJECT:',e); return 1

if __name__=='__main__': sys.exit(main())
