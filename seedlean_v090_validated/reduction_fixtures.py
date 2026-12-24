"""Finite independent fixtures, including every compound position and capture."""
import random
import formal_model as m
import seedlean_reduction as red
import seedlean_refine as r
import seedlean_dependent as d
from dependent_fixtures import N,Z,S,U,V,APP,LAM,PI,POLY,ALIAS
B=lambda a,b,x:APP(LAM(a,b),x)
def req(g,t,a,paths):return dict(version=red.VERSION,context=g,term=t,type=a,paths=paths)
def positive():
    redex=B(N,V(0),Z)
    yield 'root',req((),redex,N,((),)),Z
    yield 'app_argument',req((),APP(S,redex),N,((1,),)),APP(S,Z)
    x=B(PI(N,N),V(0),S)
    yield 'app_function',req((),APP(x,Z),N,((0,),)),APP(S,Z)
    yield 'lambda_body_capture',req((N,),LAM(N,B(N,V(1),V(0))),PI(N,N),((1,),)),LAM(N,V(0))
    yield 'lambda_domain',req((),LAM(ALIAS,V(0)),PI(ALIAS,ALIAS),((0,),)),LAM(N,V(0))
    yield 'pi_domain',req((),PI(ALIAS,N),U,((0,),)),PI(N,N)
    yield 'pi_body',req((),PI(N,ALIAS),U,((1,),)),PI(N,N)
    yield 'dependent_argument',req((),APP(POLY,ALIAS),PI(ALIAS,ALIAS),((1,),)),APP(POLY,N)
    yield 'open_capture',req((N,),B(N,LAM(N,V(1)),V(0)),PI(N,N),((),)),LAM(N,V(1))
    yield 'dependent_instantiation',req((),APP(POLY,N),PI(N,N),((),)),LAM(N,V(0))
    yield 'chain',req((),B(N,V(0),redex),N,((),())),Z
    yield 'under_pi_and_lambda',req((),PI(N,PI(N,ALIAS)),U,((1,1),)),PI(N,PI(N,N))
def seeded(per=5):
    for seed,j,ty,term,_ in m.simple_vectors(per):
        a=m.embed_ty(ty);t=m.embed_term(term)
        yield f'{seed}_{j}_root',req((),B(a,V(0),t),a,((),)),t
        yield f'{seed}_{j}_body',req((),LAM(a,B(a,V(0),V(0))),PI(a,a),((1,),)),LAM(a,V(0))
def negative():
    z=B(N,V(0),Z)
    yield 'nonredex',req((),Z,N,((),))
    yield 'wrong_path',req((),APP(S,z),N,((0,),))
    yield 'path_atom',req((),z,N,((1,0),))
    yield 'wrong_type',req((),z,U,((),))
    yield 'erased_bad_argument',req((),B(N,Z,N),N,((),))
    yield 'erased_open',req((),B(N,Z,V(0)),N,((),))
    yield 'wrong_context',req((Z,),z,N,((),))
    yield 'empty_chain',req((),z,N,())
    yield 'bad_path_entry',req((),z,N,((True,),))
    yield 'late_failure',req((),z,N,((),()))
    yield 'conversion_source_boundary',req((),APP(LAM(ALIAS,V(0)),Z),N,((0,0),))
def syntax_vectors(per=32):
    for seed in range(101,110):
        rng=random.Random(seed+840)
        for j in range(per):
            n=rng.randrange(5);b=m.random_term(rng,n+1,4);x=m.random_term(rng,n,3)
            root=B(N,b,x);path=()
            # Place raw beta under arbitrary app/lam/pi positions, scope-safe.
            # For binder bodies, lift the entire wrapped term, preserving free variables.
            for _ in range(rng.randrange(4)):
                k=rng.choice(('a','p','l'));i=rng.randrange(2)
                if i==1 and k!='a':root=m.named_lift(root,n,1,0)
                root=(k,root,N) if i==0 else (k,N,root);path=(i,)+path
            yield seed,j,n,root,path
def controls():
    positive_count=negative_count=converted=0
    for label,q,expected in [*positive(),*seeded()]:
        try:o=red.verify(r.canonical(q))
        except Exception as e:raise AssertionError(label+': '+str(e)) from e
        assert o['term']==expected,label
        positive_count+=1;converted+=o['conversion_needed_steps']
    for label,q in negative():
        try:red.verify(r.canonical(q))
        except (r.Abstain,r.Failure):negative_count+=1
        else:raise AssertionError('false accept '+label)
    nsy=0
    for seed,j,n,t,p in syntax_vectors():
        w=d.Work();out=red.beta(t,p,n,w);red.replay_pair(t,out,p,n,w);nsy+=1
    return dict(positive=positive_count,negative=negative_count,conversion_needed_steps=converted,independent_named_syntax=nsy)
if __name__=='__main__':
    import json
    print(json.dumps(controls(),sort_keys=True))
