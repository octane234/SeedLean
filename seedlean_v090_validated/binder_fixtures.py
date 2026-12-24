"""Fixed, typed generated cases and a separate named-syntax extension oracle."""
import random
import formal_model as model
import context_fixtures as old
import seedlean_binder as b
import seedlean_refine as r
import seedlean_naturality as n
import seedlean_dependent as d
from dependent_fixtures import N,Z,S,U,V,APP,LAM,PI,POLY
np=old.named_parallel

def weakening(g,dom,t,a): return dict(version=b.VERSION,mode='weakening',source=g,domain=dom,term=t,type=a)
def rename(g,h,im,t,a): return dict(version=b.VERSION,mode='renaming',source=g,target=h,images=im,term=t,type=a)
def extend(g,h,im,dom,t,a): return dict(version=b.VERSION,mode='extend',source=g,target=h,images=im,domain=dom,body=t,body_type=a)
def beta(h,dom,x,t,a): return dict(version=b.VERSION,mode='beta',target=h,domain=dom,argument=x,body=t,body_type=a)

def positive():
    yield 'dependent_weakening',weakening((V(0),U),V(1),V(0),V(1))
    yield 'weakening_under_lambda',weakening((N,),N,LAM(N,V(1)),PI(N,N))
    yield 'weakening_dependent_pi',weakening((U,),V(0),PI(V(0),V(1)),U)
    yield 'exchange',rename((N,U),(U,N),(V(1),V(0)),V(0),N)
    yield 'contraction',rename((N,N),(N,),(V(0),V(0)),APP(S,V(1)),N)
    yield 'dependent_rename',rename((V(0),U),(N,V(0),U),(V(1),V(2)),V(0),V(1))
    yield 'dependent_close',extend((U,),(),(N,),V(0),V(0),V(1))
    yield 'dependent_keep',extend((V(0),U),(N,),(V(0),N),V(1),V(1),V(2))
    yield 'dependent_lambda',extend((U,),(U,),(V(0),),V(0),LAM(V(1),V(1)),PI(V(1),V(2)))
    yield 'beta_open',beta((V(0),U),V(1),V(0),V(0),V(2))
    yield 'beta_under_lambda',beta((N,),N,V(0),LAM(N,V(1)),PI(N,N))
    yield 'beta_dependent_type',beta((),U,N,LAM(V(0),V(0)),PI(V(0),V(1)))
    yield 'empty_rename',rename((),(),(),Z,N)
    yield 'primitive_recursor',weakening((),N,('c','Nat.rec.0'),d.primitive_type('Nat.rec.0'))

def negative():
    yield 'illformed_domain',weakening((N,),Z,V(0),N)
    yield 'unshifted_head',rename((N,),(U,N),(V(0),),V(0),N)
    yield 'nonvariable',rename((N,),(N,),(APP(S,V(0)),),V(0),N)
    yield 'bad_rename_scope',rename((N,),(),(V(0),),Z,N)
    yield 'bad_rename_count',rename((N,),(N,),(),Z,N)
    yield 'bad_dependency',rename((V(0),U),(U,V(0),U),(V(1),V(0)),V(0),V(1))
    yield 'wrong_source_type',weakening((N,),N,V(0),U)
    yield 'bad_unused_image',extend((N,),(),(N,),N,Z,N)
    yield 'bad_domain',extend((),(),(),Z,Z,N)
    yield 'bad_body_type',extend((U,),(),(N,),V(0),V(0),N)
    yield 'bad_body_scope',extend((),(),(),N,V(1),N)
    yield 'wrong_beta_argument',beta((),N,N,V(0),N)
    yield 'wrong_beta_type',beta((),N,Z,V(0),U)
    yield 'unformed_context',weakening((V(0),),N,Z,N)

def seeded(per=4):
    for seed,j,ty,term,_ in model.simple_vectors(per):
        a=model.embed_ty(ty); t=model.embed_term(term)
        yield f'{seed}_{j}_weak',weakening((a,),a,V(0),a)
        yield f'{seed}_{j}_ren',rename((a,a),(a,),(V(0),V(0)),V(1),a)
        yield f'{seed}_{j}_ext',extend((U,),(),(a,),V(0),V(0),V(1))
        yield f'{seed}_{j}_beta',beta((),a,t,V(0),a)

def expected(q):
    mode=q['mode']; md=None
    if mode=='weakening':
        g=q['source']; h=(q['domain'],)+g; im=tuple(V(i+1) for i in range(len(g))); t,a=q['term'],q['type']
    elif mode=='renaming':
        g,h,im,t,a=(q[k] for k in ('source','target','images','term','type'))
    elif mode=='extend':
        g0,h0,im0,dom,t,a=(q[k] for k in ('source','target','images','domain','body','body_type'))
        md=np(dom,im0,len(g0),len(h0))
        g,h=(dom,)+g0,(md,)+h0
        im=(V(0),)+tuple(np(x,tuple(V(i+1) for i in range(len(h0))),len(h0),len(h0)+1) for x in im0)
    else:
        h,dom,x,t,a=(q[k] for k in ('target','domain','argument','body','body_type'))
        g=(dom,)+h; im=(x,)+tuple(V(i) for i in range(len(h)))
    return np(t,im,len(g),len(h)),np(a,im,len(g),len(h)),im,g,h,md

def check_one(q):
    out=b.verify(r.canonical(q)); got=tuple(out[k] for k in ('term','type','images','source','target','mapped_domain'))
    if got!=expected(q) or out['typed_certificate']!='DUAL_ACCEPT': raise AssertionError('named typed endpoint disagreement')
    return out

def syntax_cases(per=24):
    for seed in range(101,110):
        rng=random.Random(seed+830)
        for j in range(per):
            ns,nt,depth=rng.randrange(5),rng.randrange(5),rng.randrange(6)
            images=tuple(model.random_term(rng,nt,4) for _ in range(ns))
            yield seed,j,ns,nt,depth,images

def syntax_one(ns,nt,depth,images):
    direct=b.extend_direct(images,ns,nt,depth,d.Work())
    eager=images
    for i in range(depth): eager=n.extend(eager,ns+i,nt+i,d.Work())
    named=tuple(V(i) for i in range(depth))+tuple(np(x,tuple(V(i+depth) for i in range(nt)),nt,nt+depth) for x in images)
    if direct!=named or eager!=named: raise AssertionError('binder extension disagreement')
    return named

def controls():
    counts={}; fails={}
    for label,q in [*positive(),*seeded()]:
        check_one(q); counts[q['mode']]=counts.get(q['mode'],0)+1
    for label,q in negative():
        try: b.verify(r.canonical(q))
        except (r.Failure,r.Abstain) as ex: fails[label]=type(ex).__name__
        else: raise AssertionError('accepted '+label)
    sc=0
    for _,_,ns,nt,depth,images in syntax_cases():
        syntax_one(ns,nt,depth,images); sc+=1
    return dict(typed_positive_counts=counts,negative_cases=fails,named_extension_cases=sc,
        independent_named_model='ACCEPT',seeds=list(range(101,110)))
if __name__=='__main__':
    import json
    print(json.dumps(controls(),sort_keys=True,indent=2))
