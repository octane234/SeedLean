"""Fixed and separately named-variable oracle cases, seeds 101..109."""
import random
import formal_model as model
import context_fixtures as old
import seedlean_naturality as nat
import seedlean_refine as r
from dependent_fixtures import N,Z,S,U,V,APP,LAM,PI,POLY
np=old.named_parallel

def compose(n,m,k,sigma,tau,t,mode='compose'):
    return dict(version=nat.VERSION,mode=mode,n=n,m=m,k=k,sigma=sigma,tau=tau,term=t)
def beta(n,m,sigma,x,b):
    return dict(version=nat.VERSION,mode='beta',n=n,m=m,sigma=sigma,argument=x,body=b)
def typed(g,h,j,sigma,tau,t,a):
    return dict(version=nat.VERSION,mode='typed_compose',source=g,middle=h,target=j,sigma=sigma,tau=tau,term=t,type=a)

def positive():
    yield 'capture',compose(1,1,1,(V(0),),(V(0),),LAM(N,V(1)))
    yield 'noncommute',compose(2,2,2,(V(1),V(0)),(V(0),V(0)),V(0),'rename')
    yield 'simultaneous_swap',compose(2,2,2,(V(1),V(0)),(V(1),V(0)),APP(V(0),V(1)),'rename')
    yield 'nested_beta',beta(2,1,(V(0),APP(S,V(0))),V(1),LAM(N,LAM(N,APP(V(2),V(4)))))
    yield 'beta_annotation',beta(1,1,(V(0),),V(0),PI(V(0),V(2)))
    yield 'dependent_close',typed((V(0),U),(N,),(),(V(0),N),(Z,),V(0),V(1))
    yield 'dependent_identity',typed((V(0),U),(V(0),U),(N,),(V(0),V(1)),(V(0),N),LAM(V(1),V(1)),PI(V(1),V(2)))
    yield 'typed_application',typed((U,),(U,),(),(V(0),),(N,),APP(POLY,V(0)),PI(V(0),V(1)))
    yield 'typed_exchange_contract',typed((N,N),(N,N),(N,),(V(1),V(0)),(V(0),V(0)),APP(S,V(1)),N)
    yield 'typed_weakening',typed((N,),(N,N),(N,),(V(1),),(Z,V(0)),V(0),N)
    yield 'empty',compose(0,0,0,(),(),N)

def negative():
    yield 'missing_image',compose(1,1,0,(),(Z,),Z)
    yield 'unused_bad_scope',compose(1,0,0,(V(0),),(),Z)
    yield 'bad_second_image_unused',compose(0,1,0,(),(V(0),),Z)
    yield 'rename_not_variable',compose(1,1,1,(APP(S,V(0)),),(V(0),),V(0),'rename')
    yield 'beta_free_binder',beta(0,0,(),Z,V(1))
    yield 'beta_free_argument',beta(0,0,(),V(0),V(0))
    yield 'wrong_dependent_image',typed((V(0),U),(N,),(),(N,N),(Z,),V(0),V(1))
    yield 'bad_unused_typed_image',typed((N,),(),(),(N,),(),Z,N)
    yield 'bad_middle_context',typed((N,),(Z,),(),(Z,),(Z,),Z,N)
    yield 'bad_second_typed_image',typed((),(N,),(),(),(N,),Z,N)
    yield 'wrong_type',typed((N,),(),(),(Z,),(),V(0),U)
    yield 'unformed_source',typed((Z,),(),(),(Z,),(),Z,N)

def seeded(per=32):
    for seed in range(101,110):
        rng=random.Random(seed+820)
        for j in range(per):
            n,m,k=[rng.randrange(5) for _ in range(3)]
            t=model.random_term(rng,n,5)
            s=tuple(model.random_term(rng,m,3) for _ in range(n))
            q=tuple(model.random_term(rng,k,3) for _ in range(m))
            yield f'{seed}_compose_{j}',compose(n,m,k,s,q,t)
            yield f'{seed}_beta_{j}',beta(n,m,s,model.random_term(rng,n,3),model.random_term(rng,n+1,5))
            if (n==0 or m>0) and (m==0 or k>0):
                yield f'{seed}_rename_{j}',compose(n,m,k,tuple(V(rng.randrange(m)) for _ in range(n)),
                    tuple(V(rng.randrange(k)) for _ in range(m)),t,'rename')

def expected(q):
    s=q['sigma']; mode=q['mode']
    if mode=='beta':
        n,m=q['n'],q['m']; x,b=q['argument'],q['body']
        # Named model contracts using explicit images, and extends via independent named shifts.
        head=lambda x,n:(x,)+tuple(V(i) for i in range(n))
        ext=(V(0),)+tuple(np(im,tuple(V(i+1) for i in range(m)),m,m+1) for im in s)
        left=np(np(b,head(x,n),n+1,n),s,n,m)
        right=np(np(b,ext,n+1,m+1),head(np(x,s,n,m),m),m+1,m)
        if left!=right: raise AssertionError('named beta mismatch')
        return left,None,ext
    if mode=='typed_compose': n,m,k=map(len,(q['source'],q['middle'],q['target']))
    else: n,m,k=q['n'],q['m'],q['k']
    tau=q['tau']; t=q['term']
    images=tuple(np(i,tau,m,k) for i in s)
    def calc(t):
        left=np(np(t,s,n,m),tau,m,k); right=np(t,images,n,k)
        if left!=right: raise AssertionError('named composition mismatch')
        return right
    return calc(t),calc(q['type']) if mode=='typed_compose' else None,images

def check_one(q):
    out=nat.verify(r.canonical(q))
    assert (out['term'],out['type'],out['images'])==expected(q)
    assert out['typed_certificate']==('DUAL_ACCEPT' if q['mode']=='typed_compose' else 'NOT_CHECKED')
    return out

def controls(per=32):
    counts={}
    for name,q in [*positive(),*seeded(per)]:
        check_one(q); counts[q['mode']]=counts.get(q['mode'],0)+1
    failures={}
    for name,q in negative():
        try: nat.verify(r.canonical(q))
        except (r.Failure,r.Abstain) as e: failures[name]=type(e).__name__
        else: raise AssertionError('accepted '+name)
    return dict(positive_counts=counts,negative_cases=failures,independent_named_model='ACCEPT',
                seeds=list(range(101,110)),cases_per_seed=per)
if __name__=='__main__':
    import json
    print(json.dumps(controls(),sort_keys=True,indent=2))
