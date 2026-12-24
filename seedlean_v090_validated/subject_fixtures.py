"""Seeded open genuinely dependent recursor cases and adversarial controls."""
import random
import seedlean_subject as sub
import seedlean_dependent as d
import seedlean_refine as r
import reduction_fixtures as old
from dependent_fixtures import N,Z,S,U,V,APP as A,LAM as L,PI as P,ALIAS
from iota_fixtures import rec,succ
def q(g,t,a,paths):return dict(version=sub.VERSION,mode='reduce',context=g,term=t,type=a,paths=paths)
def cq(g,h,t,a):return dict(version=sub.VERSION,mode='context',context=g,target=h,term=t,type=a)
def numeral(n):
    t=Z
    for _ in range(n):t=succ(t)
    return t
def recctx(u,extra=False):
    m,tail=d.primitive_type(f'Nat.rec.{u}')[1:]
    z,tail=tail[1:];s=tail[1]
    g=(s,z,m)
    return ((N,)+g,V(3),V(2),V(1)) if extra else (g,V(2),V(1),V(0))
def positive():
    for label,o,end in old.positive():
        yield 'beta_'+label,dict(o,version=sub.VERSION,mode='reduce'),end
    for seed in range(101,110):
        rng=random.Random(seed)
        u=seed%3;g,p,z,s=recctx(u,True);n=V(0)
        t=rec(u,p,z,s,Z)
        yield f'{seed}_zero_open',q(g,t,A(p,Z),((),)),z
        t=rec(u,p,z,s,succ(n));out=A(A(s,n),rec(u,p,z,s,n))
        yield f'{seed}_succ_open',q(g,t,A(p,succ(n)),((),)),out
        k=numeral(rng.randrange(3));t=rec(u,p,z,s,succ(k));out=A(A(s,k),rec(u,p,z,s,k))
        yield f'{seed}_succ_numeric',q(g,t,A(p,succ(k)),((),)),out
        # Recursor under a newly introduced lambda binder; shift p/z/s.
        h,p,z,s=recctx(u);gg,pp,zz,ss=recctx(u,True)
        t=L(N,rec(u,pp,zz,ss,succ(V(0))));out=L(N,A(A(ss,V(0)),rec(u,pp,zz,ss,V(0))))
        yield f'{seed}_under_lambda',q(h,t,P(N,A(pp,succ(V(0)))),((1,),)),out
    # Exact iota followed by beta, with a dependent motive that computes to Nat.
    p=L(N,N);s=L(N,L(N,succ(V(0))));t=rec(1,p,Z,s,succ(Z))
    x=A(A(s,Z),rec(1,p,Z,s,Z))
    yield 'closed_iota_chain',q((),t,N,((),(0,), (1,),())),succ(Z)
    yield 'closed_iota_zero',q((),rec(1,p,Z,s,Z),N,((),)),Z
    yield 'iota_new_redex',q((),rec(1,p,Z,s,A(L(N,V(0)),Z)),N,((1,),())),Z
    yield 'context_head',cq((ALIAS,),(N,),V(0),N),V(0)
    yield 'context_dependent_tail',cq((V(0),A(L(('s',2),V(0)),U)),(V(0),U),V(0),V(1)),V(0)
    yield 'context_under_new_head',cq((N,ALIAS),(N,N),V(1),N),V(1)
def negative():
    p=L(N,N);s=L(N,L(N,V(0)))
    yield 'wrong_motive',q((),rec(1,N,Z,s,Z),N,((),))
    yield 'wrong_erased_step',q((),rec(1,p,Z,Z,Z),N,((),))
    yield 'wrong_erased_base',q((),rec(1,p,N,s,succ(Z)),N,((),))
    yield 'wrong_predecessor',q((),rec(1,p,Z,s,succ(N)),N,((),))
    yield 'stuck_scrutinee',q((N,),rec(1,p,Z,s,V(0)),N,((),))
    yield 'partial_rec',q((),A(A(A(('c','Nat.rec.1'),p),Z),s),P(N,N),((),))
    yield 'new_redex_not_yet',q((),rec(1,p,Z,s,A(L(N,V(0)),Z)),N,((),))
    yield 'illformed_context',q((Z,),Z,N, ((),))
    yield 'nonconvertible_context',cq((N,),(U,),Z,N)
    yield 'bad_length_context',cq((N,),(),Z,N)
    yield 'wrong_claim',q((),rec(1,p,Z,s,Z),U,((),))
    yield 'erased_open',q((),A(L(N,Z),V(0)),N,((),))
    yield 'unknown_delta',q((),('c','g.fake'),N,((),))
    yield 'boolean_path',q((),rec(1,p,Z,s,Z),N,((True,),))
    yield 'late_failure',q((),rec(1,p,Z,s,Z),N,((),()))
def controls():
    n=bad=0
    for label,o,end in positive():
        result=sub.verify(r.canonical(o))
        assert result['term']==end,(label,result['term'],end)
        n+=1
    for label,o in negative():
        try:sub.verify(r.canonical(o))
        except (r.Failure,r.Abstain):bad+=1
        else:raise AssertionError('false acceptance '+label)
    return {'positive':n,'negative':bad}
if __name__=='__main__':print(controls())
