"""Deterministic typed positive and negative context-map/beta requests."""
import random
import formal_model as model
import seedlean_context as c
import seedlean_refine as r
from dependent_fixtures import N,Z,S,P,U,V,PI,LAM,APP,POLY,ALIAS,NEEDS_CONVERSION

def mapping(source,target,images,t,a):
    return dict(version=c.VERSION,mode='map',source=source,target=target,images=images,term=t,type=a)

def beta(target,domain,body,typ,arg):
    return dict(version=c.VERSION,mode='beta',target=target,domain=domain,body=body,body_type=typ,argument=arg)

def cases():
    yield 'dependent_close',mapping((V(0),U),(),(Z,N),V(0),V(1)),True
    yield 'dependent_open',mapping((V(0),U),(N,),(V(0),N),LAM(V(1),V(1)),PI(V(1),V(2))),True
    yield 'dependent_weakening',mapping((V(0),U),(N,V(0),U),(V(1),V(2)),V(0),V(1)),True
    yield 'exchange',mapping((N,U),(U,N),(V(1),V(0)),V(0),N),True
    yield 'contraction',mapping((N,N),(N,),(V(0),V(0)),APP(S,V(1)),N),True
    yield 'identity_map',mapping((V(0),U),(V(0),U),(V(0),V(1)),V(0),V(1)),True
    yield 'dependent_pi',mapping((U,),(),(N,),PI(V(0),V(1)),U),True
    yield 'dependent_app',mapping((U,),(),(N,),APP(POLY,V(0)),PI(V(0),V(1))),True
    yield 'primitive_recursor',mapping((),(N,),(),('c','Nat.rec.0'),c.d.primitive_type('Nat.rec.0')),True
    yield 'beta_nat',beta((),N,APP(S,V(0)),N,Z),True
    yield 'beta_dependent_type',beta((),U,LAM(V(0),V(0)),PI(V(0),V(1)),N),True
    yield 'beta_open_capture',beta((N,),N,LAM(N,V(1)),PI(N,N),V(0)),True
    yield 'beta_nested_capture',beta((N,),N,LAM(N,LAM(N,V(2))),PI(N,PI(N,N)),V(0)),True
    yield 'beta_dependent_open',beta((U,),V(0),V(0),V(1),V(1)),False # target arg unbound
    yield 'bad_scoped_context',mapping((Z,),(),(Z,),V(0),Z),False
    yield 'bad_image_type',mapping((N,),(),(N,),V(0),N),False
    yield 'wrong_dependent_image',mapping((V(0),U),(),(N,N),V(0),V(1)),False
    yield 'unused_bad_image',mapping((N,),(),(N,),Z,N),False
    yield 'wrong_image_count',mapping((N,),(),(),V(0),N),False
    yield 'extra_image',mapping((),(),(Z,),Z,N),False
    yield 'wrong_source_type',mapping((N,),(),(Z,),V(0),U),False
    yield 'conversion_boundary',mapping((),(),(),NEEDS_CONVERSION,N),False
    yield 'wrong_beta_argument',beta((),N,V(0),N,N),False
    yield 'wrong_beta_type',beta((),N,V(0),U,Z),False
    for seed,j,ty,term,_ in model.simple_vectors(6):
        a=model.embed_ty(ty); t=model.embed_term(term)
        # beta reduces a type-parameterized identity application; real dependent result.
        yield f'seed_beta_{seed}_{j}',beta((),U,LAM(V(0),V(0)),PI(V(0),V(1)),a),True
        # Instantiate an arbitrary closed simply typed witness into a dependent context.
        yield f'seed_map_{seed}_{j}',mapping((V(0),U),(),(t,a),V(0),V(1)),True

def named_parallel(t,images,n,m):
    """Independent simultaneous named replacement; never recurse into images."""
    import itertools
    names=model.Names(itertools.count(n+m))
    src=tuple(range(n)); dst=tuple(range(n,n+m))
    body=model.to_named(t,src,names)
    replacement={k:model.to_named(x,dst,names) for k,x in zip(src,images)}
    def walk(t):
        k=t[0]
        if k=='n': return replacement.get(t[1],t)
        if k in ('s','c'): return t
        if k=='a': return (k,walk(t[1]),walk(t[2]))
        return (k,t[1],walk(t[2]),walk(t[3]))
    return model.from_named(walk(body),dst)

def syntax_cases(per_seed=32):
    for seed in range(101,110):
        rng=random.Random(seed+810)
        for j in range(per_seed):
            n=rng.randrange(6); m=rng.randrange(6)
            t=model.random_term(rng,n,5)
            images=tuple(model.random_term(rng,m,4) for _ in range(n))
            yield seed,j,n,m,t,images

def controls():
    positives=negatives=0; results=[]
    for label,request,expected in cases():
        try:
            out=c.verify(r.canonical(request))
        except (r.Failure,r.Abstain) as ex:
            if expected: raise RuntimeError(label+': '+str(ex)) from ex
            negatives+=1; results.append({'fixture':label,'status':type(ex).__name__})
        else:
            if not expected: raise RuntimeError('unexpected acceptance '+label)
            if request['mode']=='beta':
                h=request['target']; g=(request['domain'],)+h
                images=(request['argument'],)+tuple(V(i) for i in range(len(h)))
                t,a=request['body'],request['body_type']
            else: g,h,images,t,a=(request[k] for k in ('source','target','images','term','type'))
            if named_parallel(t,images,len(g),len(h))!=out['mapped_term'] or named_parallel(a,images,len(g),len(h))!=out['mapped_type']:
                raise RuntimeError('independent map mismatch '+label)
            positives+=1; results.append({'fixture':label,'status':'DUAL_ACCEPT','mapped_sha256':out['mapped_sha256']})
    count=0
    for seed,j,n,m,t,images in syntax_cases():
        got=c.mapped(t,images,n,m,c.d.Work())
        if got!=named_parallel(t,images,n,m): raise RuntimeError(f'named map mismatch {seed}/{j}')
        count+=1
    return {'positive_cases':positives,'negative_cases':negatives,'named_syntax_cases':count,'cases':results}

if __name__=='__main__':
    import json
    print(json.dumps(controls(),sort_keys=True,indent=2))
