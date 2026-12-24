"""Matched-seed iota interactions and minimal new-redex traps."""
import random
from rigidity_fixtures import N,Z,V,S,P,L,A,redex
I=L(N,V(0));SUCC=('c','Nat.succ');G=('c','g.k')
def U(k):return ('c',f'Nat.rec.{k}')
def succ(x):return A(SUCC,x)
def rec(u,p,z,s,n):return A(A(A(A(U(u),p),z),s),n)
def req(t,n=0,g=None,mode='triangle'):
    return dict(version='0.8.8',ambient=n,globals={} if g is None else g,term=t,mode=mode)
def vectors():
    for seed in range(101,110):
        rng=random.Random(seed);n=rng.randrange(1,4);v=V(rng.randrange(n));u=seed%3
        yield seed,'zero_erasure',req(rec(u,redex(N),redex(v),redex(I),Z),n),v
        yield seed,'succ_duplication',req(rec(u,N,redex(Z),redex(I),succ(redex(v))),n),A(A(I,v),rec(u,N,Z,I,v))
        yield seed,'new_iota_beta',req(rec(u,N,Z,I,redex(Z)),n),rec(u,N,Z,I,Z)
        yield seed,'new_iota_delta',req(rec(u,N,Z,I,G),n,{'g.k':Z}),rec(u,N,Z,I,Z)
        yield seed,'iota_under_binder',req(L(N,rec(u,N,V(0),I,Z)),n),L(N,V(0))
        yield seed,'beta_duplicates_iota',req(A(L(N,A(V(0),V(0))),rec(u,N,v,I,Z)),n),A(v,v)
        yield seed,'partial_rec',req(A(A(A(U(u),redex(N)),Z),I),n),A(A(A(U(u),N),Z),I)
        yield seed,'overapplied',req(A(rec(u,N,I,I,Z),v),n),A(I,v)
        yield seed,'new_beta_iota',req(A(rec(u,N,I,I,Z),redex(v)),n),A(I,v)
    yield 0,'nested_iota',req(rec(1,N,rec(0,N,Z,I,Z),I,succ(Z))),A(A(I,Z),rec(1,N,Z,I,Z))
    yield 0,'stuck_sort',req(rec(0,N,Z,I,S(0))),rec(0,N,Z,I,S(0))
    yield 0,'partial_successor',req(rec(0,N,Z,I,SUCC)),rec(0,N,Z,I,SUCC)
    yield 0,'open_neutral',req(rec(2,N,Z,I,V(0)),1),rec(2,N,Z,I,V(0))
