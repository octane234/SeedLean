"""Deterministic branch witnesses, scoped including under binders."""
import random
N=('c','Nat');Z=('c','Nat.zero')
def V(i):return ('v',i)
def S(i):return ('s',i)
def P(a,b):return ('p',a,b)
def L(a,b):return ('l',a,b)
def A(a,b):return ('a',a,b)
def redex(t):return A(L(N,V(0)),t)
def req(n,a,b,p,q):return dict(version='0.8.6',ambient=n,left=a,right=b,left_paths=p,right_paths=q)
def vectors():
    for seed in range(101,110):
        rng=random.Random(seed);n=rng.randrange(1,4);v=V(rng.randrange(n))
        # Domain and body reductions, opposite orders on two branches.
        a=P(redex(v),redex(V(0)));b=P(v,redex(V(0)))
        yield seed,'domain_body',req(n,a,b,[[0],[1]],[[1]]),P(v,V(0))
        a=P(redex(v),V(0));b=P(v,redex(V(0)))
        yield seed,'cross',req(n,a,b,[[0]],[[1]]),P(v,V(0))
        # Capture avoidance: outer argument v is shifted under nested binder.
        a=P(N,A(L(N,L(N,V(1))),V(0)));b=P(N,L(N,V(1)))
        yield seed,'capture',req(n,a,b,[[1]],[]),b
        a=A(L(N,V(0)),redex(v));b=redex(v)
        yield seed,'non_pi',req(n,a,b,[[],[]],[[]]),v
        a=P(N,P(N,redex(V(1))));b=P(N,P(N,V(1)))
        yield seed,'nested_pi',req(n,a,b,[[1,1]],[]),b
        a=P(S(seed%3),V(0))
        yield seed,'reflexive',req(n,a,a,[],[]),a
    # Reductions from two different positions in the same shape.
    a=redex(redex(N))
    yield 0,'diamond',req(0,a,a,[[1],[]],[[],[]]),N
    a=A(L(N,P(N,V(0))),N)
    yield 0,'pi_reached',req(0,a,P(N,V(0)),[[]],[]),P(N,V(0)) # binder shadows outer argument
