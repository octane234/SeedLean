"""Independent structural model for SeedLean 0.7.
Named binders (unique integer identities) implement scope insertion and
substitution without calling the frozen kernel's de Bruijn operations.
This is not a full type checker or a proof of the Python implementation.
"""
from dataclasses import dataclass
import itertools, random

class ModelError(ValueError): pass

@dataclass
class Names:
    counter: object
    def fresh(self): return next(self.counter)

def to_named(t, context, names):
    k=t[0]
    if k=='v':
        i=t[1]
        if type(i) is not int or not 0<=i<len(context): raise ModelError('unbound variable')
        return ('n',context[i])
    if k in ('s','c'): return t
    if k=='a': return ('a',to_named(t[1],context,names),to_named(t[2],context,names))
    if k in ('p','l'):
        binder=names.fresh()
        return (k,binder,to_named(t[1],context,names),to_named(t[2],(binder,)+context,names))
    raise ModelError('unsupported tag')

def from_named(t,context):
    k=t[0]
    if k=='n':
        try: return ('v',context.index(t[1]))
        except ValueError as e: raise ModelError('unbound name') from e
    if k in ('s','c'): return t
    if k=='a': return ('a',from_named(t[1],context),from_named(t[2],context))
    if k in ('p','l'): return (k,from_named(t[2],context),from_named(t[3],(t[1],)+context))
    raise ModelError('unsupported tag')

def replace(t, target, arg):
    k=t[0]
    if k=='n': return arg if t[1]==target else t
    if k in ('s','c'): return t
    if k=='a': return (k,replace(t[1],target,arg),replace(t[2],target,arg))
    # All binder identities are globally fresh; the argument cannot be captured.
    if t[1]==target: raise ModelError('nonfresh binder')
    return (k,t[1],replace(t[2],target,arg),replace(t[3],target,arg))

def named_lift(t,n,a,c):
    if min(n,a,c)<0: raise ModelError('negative contract')
    g=tuple(range(n)); new=tuple(range(n,n+a)); names=Names(itertools.count(n+a))
    return from_named(to_named(t,g,names),g[:c]+new+g[c:])

def named_subst(t,arg,n,d):
    if min(n,d)<0: raise ModelError('negative contract')
    # Existing context: d preserved inner variables, one erased binder, n outer.
    outer=tuple(range(n)); inner=tuple(range(n,n+d)); target=n+d
    names=Names(itertools.count(target+1))
    b=to_named(t,inner+(target,)+outer,names)
    a=to_named(arg,outer,names)
    return from_named(replace(b,target,a),inner+outer)

def need_depth(t):
    """Minimal ambient depth, computed bottom-up rather than by scope walk."""
    k=t[0]
    if k=='v': return t[1]+1
    if k in ('s','c'): return 0
    if k=='a': return max(need_depth(t[1]),need_depth(t[2]))
    if k in ('p','l'): return max(need_depth(t[1]),max(0,need_depth(t[2])-1))
    raise ModelError('unsupported tag')

def scoped(t,n): return need_depth(t)<=n

def random_term(rng,n,fuel):
    atoms=[('s',rng.randrange(3)),('c','Nat'),('c','Nat.zero')]
    if n: atoms.append(('v',rng.randrange(n)))
    if fuel<=0 or rng.randrange(4)==0: return rng.choice(atoms)
    tag=rng.choice(['a','l','p'])
    return (tag,random_term(rng,n,fuel-1),random_term(rng,n+(tag!='a'),fuel-1))

def vectors(per_seed=128):
    for seed in range(101,110):
        rng=random.Random(seed)
        for j in range(per_seed):
            n=rng.randrange(7); dep=rng.randrange(5); a=rng.randrange(5); c=rng.randrange(n+3)
            body=random_term(rng,n+dep+1,5); arg=random_term(rng,n,4)
            yield seed,j,n,dep,a,c,body,arg

def walk(t,depth=0):
    yield t,depth
    if t[0] in ('a','l','p'):
        yield from walk(t[1],depth)
        yield from walk(t[2],depth+(t[0]!='a'))

# Executable simply typed subset (Nat and nondependent arrows).
TN=('nat',)
def arrow(a,b): return ('arr',a,b)
def embed_ty(a): return ('c','Nat') if a==TN else ('p',embed_ty(a[1]),embed_ty(a[2]))
def embed_term(t):
    k=t[0]
    if k=='v': return t
    if k in ('zero','succ'): return ('c','Nat.'+k)
    if k=='lam': return ('l',embed_ty(t[1]),embed_term(t[2]))
    if k=='app': return ('a',embed_term(t[1]),embed_term(t[2]))
    raise ModelError('not a simple term')
def simple_infer(t,g=()):
    k=t[0]
    if k=='v': return g[t[1]] if 0<=t[1]<len(g) else None
    if k=='zero': return TN
    if k=='succ': return arrow(TN,TN)
    if k=='lam':
        r=simple_infer(t[2],(t[1],)+g)
        return arrow(t[1],r) if r is not None else None
    if k=='app':
        f,x=simple_infer(t[1],g),simple_infer(t[2],g)
        return f[2] if f and f[0]=='arr' and x==f[1] else None
    raise ModelError('not a simple term')
def random_ty(rng,depth):
    return TN if depth<=0 or rng.randrange(3)==0 else arrow(random_ty(rng,depth-1),random_ty(rng,depth-1))
def typed_term(rng,g,ty,fuel):
    choices=[('v',i) for i,t in enumerate(g) if t==ty]
    if ty==TN: choices.append(('zero',))
    if ty==arrow(TN,TN): choices.append(('succ',))
    if ty[0]=='arr': choices.append(('lam',ty[1],typed_term(rng,(ty[1],)+g,ty[2],max(0,fuel-1))))
    if fuel and rng.randrange(2)==0:
        a=random_ty(rng,2); choices.append(('app',typed_term(rng,g,arrow(a,ty),fuel-1),typed_term(rng,g,a,fuel-1)))
    return rng.choice(choices)
def simple_vectors(per_seed=16):
    for seed in range(101,110):
        rng=random.Random(seed+1000)
        for j in range(per_seed):
            a=random_ty(rng,3); t=typed_term(rng,(),a,4)
            wrong=arrow(a,a) if a==TN else TN
            yield seed,j,a,t,wrong
