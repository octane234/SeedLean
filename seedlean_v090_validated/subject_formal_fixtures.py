"""Generate concrete native examples against the same raw relation.
Exact source evidence, independent named replay, no expected-target typing premise.
"""
import random
import seedlean_dependent as d
import seedlean_subject as sub
import seedlean_refine as r
import subject_fixtures as fx
import reduction_formal_fixtures as rf
import seedlean_iota as io
import formal_model as named
lt,lc=rf.lt,rf.lc

def raw(t,path):
    if path:
        i,*rest=path;k=t[0]
        ctor={('a',0):'appFun',('a',1):'appArg',('p',0):'piDomain',('p',1):'piBody',('l',0):'lamDomain',('l',1):'lamBody'}[k,i]
        return f'(RawStep.{ctor} {lt(t[2-i])} {raw(t[i+1],rest)})'
    if t[0]=='a' and t[1][0]=='l':
        return f'(RawStep.beta {lt(t[1][1])} {lt(t[1][2])} {lt(t[2])})'
    hit=io.iota(t);assert hit is not None
    u,p,z,s,n=hit
    terms=[p,z,s]+([] if n is None else [n])
    return f'(RawStep.iota{"Zero" if n is None else "Succ"} {u.rsplit(".",1)[1]} '+ ' '.join(map(lt,terms))+')'

def groups():
    for label,q,end in fx.positive():
        if q['mode']!='reduce':continue
        g,t,a=(q[k] for k in ('context','term','type'))
        if d.exact_type({},g,t)!=a:continue
        if any((ty:=d.exact_type({},g[i+1:],b)) is None or ty[0]!='s' for i,b in enumerate(g)):continue
        start=t;chain=None
        for p in q['paths']:
            step=f'(Reduces.single {raw(t,p)})'
            chain=step if chain is None else f'(Reduces.trans {chain} {step})'
            result,kind=sub.reduce_at(t,p,len(g),d.Work())
            assert sub.replay(t,result,p,len(g),d.Work())==kind
            t=result
        assert t==end
        yield (f'-- {label}\nexample : HasType [] {lc(g)} {lt(end)} {lt(a)} :=\n'
            f'  reduces_subject_reduction [] {lc(g)} {lt(start)} {lt(end)} {lt(a)} CheckedEnv.empty\n'
            f'    (exactWF_sound [] 101 {lc(g)} (by decide)) {chain} {rf.at(g,start,a)}\n').encode()
    # Scope-sensitive lift-gap and substitution identities over generated terms.
    for seed in range(101,110):
        rng=random.Random(seed)
        for gap in range(3):
            p=named.random_term(rng,3,3);x=named.random_term(rng,3,2)
            expected=named.named_lift(p,3,gap,0)
            assert d.subst(d.lift(p,gap+1,0,d.Work()),x,gap,d.Work())==expected
            yield f'-- gap {seed}/{gap}\nexample : subst {lt(x)} {gap} (lift {gap+1} 0 {lt(p)}) = {lt(expected)} :=\n  subst_gap {lt(x)} {lt(p)} {gap}\n'.encode()
    yield b'''example : HasType [] [natT] (.var 0) natAlias := by
  have hc : CtxConvertible [] [natAlias] [natT] :=
    CtxConvertible.push CtxConvertible.empty alias_formed (nat_type [] []) (Conv.beta (.sort 1) (.var 0) natT)
  have ht : HasType [] [natAlias] (.var 0) natAlias := HasType.var [natAlias] 0 natAlias rfl
  exact context_transport [] [natAlias] [natT] (.var 0) natAlias CheckedEnv.empty hc ht
'''
    yield b'''example : HasType [] [natT,natT] (.var 1) natAlias := by
  have hc : CtxConvertible [] [natAlias] [natT] :=
    CtxConvertible.push CtxConvertible.empty alias_formed (nat_type [] []) (Conv.beta (.sort 1) (.var 0) natT)
  have hc' : CtxConvertible [] [natT,natAlias] [natT,natT] :=
    CtxConvertible.push hc (nat_type [] [natAlias]) (nat_type [] [natT]) (Conv.refl natT)
  have ht : HasType [] [natT,natAlias] (.var 1) natAlias := HasType.var [natT,natAlias] 1 natAlias rfl
  exact context_transport [] [natT,natAlias] [natT,natT] (.var 1) natAlias CheckedEnv.empty hc' ht
'''
    yield """example : HasType [("identity",⟨.thm,identityType,identityValue⟩)] [] identityValue identityType := by
  let decl : Decl := ⟨.thm, identityType, identityValue⟩
  let e : Env := [("identity",decl)]
  have he : CheckedEnv e := CheckedEnv.push CheckedEnv.empty identity_admissible
  have hlook : lookup "identity" e = some decl := by decide
  have htype : globalType e (.user "identity") = some identityType := by decide
  exact raw_subject_reduction e (.cn (.user "identity")) identityValue (RawStep.delta "identity" decl hlook) he [] identityType WellFormedCtx.empty
    (HasType.cn [] (.user "identity") identityType htype)
""".encode()
    yield "example : ¬ HasType openDeltaEnv [] (.var 0) natT := unchecked_delta_not_preservation.2.2\n".encode()
    yield "example : ¬ HasType [] [] (.app (.lam natT zeroT) (.var 0)) natT := reverse_beta_not_preservation.2.2\n".encode()
if __name__=='__main__':print(len(list(groups())))
