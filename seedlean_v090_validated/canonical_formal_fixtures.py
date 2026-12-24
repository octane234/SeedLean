"""Seeded arithmetic fixtures, independently evaluated and raw-trace replayed."""
import random
import seedlean_canonical as c
import subject_formal_fixtures as old

def expr(rng,depth):
    if depth==0:return ('zero',)
    k=rng.randrange(3)
    if k==0:return ('zero',)
    if k==1:return ('succ',expr(rng,depth-1))
    return ('add',expr(rng,depth-1),expr(rng,depth-1))

def num(n):
    x=('zero',)
    for _ in range(n):x=('succ',x)
    return x

def lean(x):
    if x[0]=='zero':return 'Arith.zero'
    if x[0]=='succ':return '(Arith.succ '+lean(x[1])+')'
    return '(Arith.add '+lean(x[1])+' '+lean(x[2])+')'

def vectors():
    for seed in range(101,110):
        rng=random.Random(seed)
        for i in range(4):
            x=('add',expr(rng,3),num(rng.randrange(1,4)))
            yield seed,i,x,c.oracle(x)

def groups():
    for seed,i,x,n in vectors():
        a=lean(x);b=lean(num(n));bad=lean(num(n+1))
        assert c.normalize(x)['value']==n
        yield f'-- seed {seed}/{i} normal reduct\nexample : NormalReduct [] (embed {a}) (numeral {n}) :=\n  embed_normalizes [] {a}\n'.encode()
        yield f'example : HasType [] [] (embed {a}) natT :=\n  embed_typed [] [] {a}\n'.encode()
        yield f'example : Conv [] (embed {a}) (embed {b}) :=\n  (arith_conv_iff [] {a} {b} CheckedEnv.empty).mpr (by decide)\n'.encode()
        yield f'example : ¬ Conv [] (embed {a}) (embed {bad}) := by\n  intro h\n  exact (by decide : ¬ (evalArith {a} = evalArith {bad})) ((arith_conv_iff [] {a} {bad} CheckedEnv.empty).mp h)\n'.encode()
    # A concrete raw proof chain independent of the normalization theorem.
    for n in range(4):
        x=('add',num(2),num(n));start=c.embed(x);t=start;chain=None
        for p in c.paths(x):
            step=f'(Reduces.single {old.raw(t,p)})'
            chain=step if chain is None else f'(Reduces.trans {chain} {step})'
            t,_=c.sub.reduce_at(t,p,0,c.d.Work())
        assert t==c.numeral(n+2)
        yield f'example : Reduces [] {old.lt(start)} {old.lt(t)} :=\n  {chain}\n'.encode()
