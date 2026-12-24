"""Controlled seed family and exact adversarial expectations."""
import random
from rigidity_fixtures import N,Z,V,S,P,L,A,redex
G=('c','g.id');H=('c','g.next');I=L(N,V(0))
def req(t,n=0,g=None,mode='triangle'):
    return dict(version='0.8.7',ambient=n,globals={} if g is None else g,term=t,mode=mode)
def vectors():
    for seed in range(101,110):
        rng=random.Random(seed);n=rng.randrange(1,4);v=V(rng.randrange(n))
        yield seed,'duplication',req(A(L(N,A(V(0),V(0))),redex(v)),n),A(v,v)
        yield seed,'erasure',req(A(L(redex(N),Z),redex(v)),n),Z
        yield seed,'capture',req(A(L(N,L(N,V(1))),redex(v)),n),L(N,V(v[1]+1))
        yield seed,'new_beta',req(A(G,redex(v)),n,{'g.id':I}),A(I,v)
        yield seed,'pi',req(P(redex(v),redex(V(0))),n),P(v,V(0))
        yield seed,'recursive_delta',req(H,n,{'g.next':H}),H
        yield seed,'delta_chain',req(G,n,{'g.id':H,'g.next':I}),H
    yield 0,'omega',req(A(L(N,A(V(0),V(0))),L(N,A(V(0),V(0))))),A(L(N,A(V(0),V(0))),L(N,A(V(0),V(0))))
    yield 0,'iota_inert',req(A(A(A(A(('c','Nat.rec.1'),N),Z),I),Z)),A(A(A(A(('c','Nat.rec.1'),N),Z),I),Z)
    yield 0,'opaque',req(('c','g.missing')),('c','g.missing')
