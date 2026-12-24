"""Construct concrete Lean proof candidates from independent typed/syntax fixtures."""
import seedlean_dependent as d
import seedlean_reduction as red
import reduction_fixtures as fx
import naturality_audit as na
lt,lc=na.lt,na.lc
def inf(g,t):
    a=d.exact_type({},g,t)
    if a is None:raise AssertionError(('no exact fixture type',g,t))
    return a
def at(g,t,a=None):
    if a is None:a=inf(g,t)
    assert inf(g,t)==a,(g,t,a,inf(g,t))
    return f'(exactAt_sound [] 101 {lc(g)} {lt(t)} {lt(a)} (by decide))'
def typed(g,t,path):
    # All local typing premises constructed from the exact inference relation.
    if not path:
        assert t[0]=='a' and t[1][0]=='l'
        dom,body,x=t[1][1],t[1][2],t[2]
        return f'(TypedStep.beta {at(g,dom)} {at(g,x,dom)} {at((dom,)+g,body)})'
    i,*rest=path;k,a,b=t
    if k=='a':
        ft=inf(g,a);assert ft[0]=='p'
        dom,cod=ft[1:]
        if i==0:return f'(TypedStep.appFun {typed(g,a,rest)} {at(g,b,dom)})'
        return f'(TypedStep.appArg {at(g,a)} {typed(g,b,rest)} {at((dom,)+g,cod)})'
    if i==1:
        ctor='lamBody' if k=='l' else 'piBody'
        return f'(TypedStep.{ctor} {at(g,a)} {typed((a,)+g,b,rest)})'
    if k=='p':return f'(TypedStep.piDomain {typed(g,a,rest)} {at((a,)+g,b)})'
    return f'(TypedStep.lamDomain {typed(g,a,rest)} {at((a,)+g,b)} {at((a,)+g,inf((a,)+g,b))})'
def raw(t,path):
    if not path:
        return f'(RawStep.beta {lt(t[1][1])} {lt(t[1][2])} {lt(t[2])})'
    i,*rest=path;k,a,b=t
    ctor={('a',0):'appFun',('a',1):'appArg',('p',0):'piDomain',('p',1):'piBody',('l',0):'lamDomain',('l',1):'lamBody'}[k,i]
    return f'(RawStep.{ctor} {lt(t[2-i])} {raw(t[i+1],rest)})'
def groups():
    for label,q,end in [*fx.positive(),*fx.seeded()]:
        g,t,a,paths=(q[k] for k in ('context','term','type','paths'));start=t;chain=None
        for p in paths:
            step=typed(g,t,p)
            chain=f'(TypedChain.step {step})' if chain is None else f'(TypedChain.trans {chain} (TypedChain.step {step}))'
            t=red.beta(t,p,len(g),d.Work())
        assert t==end
        yield f'-- {label}\nexample : TypedConversion [] {lc(g)} {lt(start)} {lt(end)} {lt(a)} :=\n  chain_endpoints [] {lc(g)} {lt(start)} {lt(end)} {lt(a)} CheckedEnv.empty {chain}\n'.encode()
    for seed,j,n,t,p in fx.syntax_vectors(8):
        end=red.beta(t,p,n,d.Work())
        yield f'-- raw {seed}/{j}\nexample : RawStep [] {lt(t)} {lt(end)} := {raw(t,p)}\n'.encode()
    yield b'''-- checked global delta
example : TypedConversion [("identity", \xe2\x9f\xa8.kind, identityType, identityValue\xe2\x9f\xa9)] [] (.cn (.user "identity")) identityValue identityType := by
  exact checked_delta_endpoints _ [] "identity" _ (CheckedEnv.push CheckedEnv.empty identity_admissible) (by decide)
'''.replace(b'.kind',b'.thm')
if __name__=='__main__':
    gs=list(groups());print(len(gs),sum(g.count(b'example : ') for g in gs))
