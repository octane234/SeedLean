#!/usr/bin/env python3
"""Primitive-only exact head inversion and regularity certificates.
A successful finite check is not a proof of Python implementation soundness."""
import argparse,json,sys
from pathlib import Path
import seedlean_context as c
import seedlean_dependent as d
import seedlean_refine as r
import formal_model as m
import seedlean as s
import reference_interop as ref
VERSION='0.8.5'

def infer(g,t,w):
    a=d.exact_type({},g,t,work=w)
    if a is None:raise r.Abstain('exact inference failed')
    return a

def parse(data,w):
    r.cap(len(data)<=c.MAX_INPUT,'input bounds')
    q=json.loads(data,object_pairs_hook=r.no_duplicates,parse_constant=lambda _: (_ for _ in ()).throw(r.Failure('nonfinite number')))
    r.exact_keys(q,('version','context','term','type'))
    r.need(q['version']==VERSION and type(q['context']) is list,'request shape/version')
    r.cap(len(q['context'])<=c.MAX_CONTEXT,'context limit')
    return tuple(c.freeze(a,w) for a in q['context']),c.freeze(q['term'],w),c.freeze(q['type'],w)

def head(g,t,w):
    """Reconstruct the non-conversion rule; independently check binder indices."""
    k=t[0]; premises=[]
    if k=='s': a=('s',t[1]+1)
    elif k=='v':
        i=t[1];r.need(i<len(g),'unknown variable')
        a=d.lift(g[i],i+1,0,w)
        c.check_lifted(g[i],a,i+1,w)
    elif k=='c':
        a=d.primitive_type(t[1]);r.need(a is not None,'unknown primitive')
    elif k in ('p','l'):
        dom,body=t[1:]; u=infer(g,dom,w)
        r.need(u[0]=='s','binder domain not a type')
        h=(dom,)+g; b=infer(h,body,w)
        premises=[(g,dom,u),(h,body,b)]
        if k=='p':
            r.need(b[0]=='s','Pi body not a type')
            a=('s',0 if b[1]==0 else max(u[1],b[1]))
        else:a=('p',dom,b)
    else:
        f,x=t[1:]; ft=infer(g,f,w)
        if ft[0]!='p':raise r.Abstain('function type not syntactically Pi')
        dom,b=ft[1:];a=d.subst(b,x,0,w)
        # Independent paired traversal; no full alternative output tree.
        c.check_parallel(b,a,(x,)+tuple(('v',i) for i in range(len(g))),w)
        premises=[(g,f,ft),(g,x,dom)]
        c.exact_at(g,x,dom,w)
    return a,premises

def verify(data,limit=c.MAX_WORK,compact=False):
    w=d.Work(limit);g,t,claim=parse(data,w)
    r.need(d.context_scoped(g,w) and d.scoped(t,len(g),w) and d.scoped(claim,len(g),w),'scope failure')
    for i,a in enumerate(g):c.formed(g[i+1:],a,w)
    dual=c.Dual(limit)
    try:
        sem=dual.context(g)
        a,ps=head(g,t,w);c.exact_at(g,t,a,w)
        for ctx,subject,ty in ps:
            c.exact_at(ctx,subject,ty,w)
            dual.at(ctx,dual.context(ctx),subject,ty)
        u=c.formed(g,a,w);v=c.formed(g,claim,w)
        dual.form(g,sem,a);dual.form(g,sem,claim)
        dual.at(g,sem,t,a);dual.at(g,sem,t,claim)
    except s.Reject as ex:
        if 'budget' in str(ex).lower():raise r.Abstain('independent work exhaustion') from ex
        raise r.Failure('independent typing rejected: '+str(ex)) from ex
    digest,size=c.output_digest(a,claim,w)
    out=dict(version=VERSION,certificate='DUAL_ACCEPT',head_rule=t[0],premises=len(ps),
             head_type_sort=u,claimed_type_sort=v,conversion_needed=not d.equal(a,claim,w),
             input_sha256=r.sha(data),type_pair_sha256=digest,type_pair_bytes=size,context_entries=len(g),
             logical_work=w.used,kernel_work=dual.k.budget.used,oracle_work=dual.o.steps,formal_inversion_specification='UNVERIFIED',typing_regularity='NATIVE_PENDING',
             pi_injectivity='UNPROVEN',general_raw_subject_reduction='UNPROVEN',
             python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')
    if not compact:out.update(head_type=a,claimed_type=claim)
    return out

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('request',type=Path);p.add_argument('--compact',action='store_true');p.add_argument('--limit',type=int,default=c.MAX_WORK)
    a=p.parse_args()
    try:
        r.cap(a.request.stat().st_size<=c.MAX_INPUT,'input bounds')
        print(json.dumps(verify(a.request.read_bytes(),a.limit,a.compact),sort_keys=True));return 0
    except (r.Abstain,MemoryError,RecursionError) as ex:print('ABSTAIN:',ex);return 2
    except (r.Failure,ValueError,KeyError,TypeError,OSError,AttributeError) as ex:print('REJECT:',ex);return 1
if __name__=='__main__':sys.exit(main())
