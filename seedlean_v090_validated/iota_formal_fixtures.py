"""Exact parallel and development proof terms for the independently checked vectors."""
import json
from dependent_audit import lean_term as lt
from parallel_formal_fixtures import env
import iota_fixtures as f
import seedlean_iota as s
import seedlean_refine as r
def proof(t,g,dev=False):
    R='Dev' if dev else 'IPar'
    k=t[0]
    if k=='c' and t[1] in g:
        v=g[t[1]];decl=f'⟨.defn,{lt(f.N)},{lt(v)}⟩'
        return f'({R}.delta (e := {env(g)}) {json.dumps(t[1])} {decl} (by decide))'
    if k in ('s','v'):return f'({R}.{"sort" if k=="s" else "var"} {t[1]})'
    if k=='c':
        if not dev:return f'(par_refl {env(g)} {lt(t)})'
        cn=lt(t)[5:-1]  # strip the enclosing (.cn ...)
        return f'(Dev.cn {cn} (by intro n h; cases h))' if not t[1].startswith('g.') else f'(Dev.cn {cn} (by intro n h; cases h; decide))'
    a,b=t[1:]
    hit=s.iota(t)
    if hit is not None:
        u,p,z,k0,n=hit;args=[p,z,k0]+([] if n is None else [n])
        return f'({R}.iota{"Zero" if n is None else "Succ"} (u := {u.rsplit(".",1)[1]}) '+ ' '.join(proof(v,g,dev) for v in args)+')'
    if k=='a' and a[0]=='l':
        return f'({R}.beta {proof(a[1],g,dev)} {proof(a[2],g,dev)} {proof(b,g,dev)})'
    guard='(by simp [Root, recHead, recT, zeroT, succT]) ' if dev and k=='a' else ''
    return f'({R}.{ {"a":"app","p":"pi","l":"lam"}[k]} {guard}{proof(a,g,dev)} {proof(b,g,dev)})'
def groups():
    for seed,label,q,end in f.vectors():
        t=q['term'];g=q['globals'];e=env(g)
        assert s.verify(r.canonical(q))['developed']==end
        yield f'-- {seed}/{label}\nexample : IPar {e} {lt(t)} {lt(end)} := {proof(t,g)}\n'.encode()
        # Existence is checked separately; exact development witnesses are included
        # for directly contracted iota roots, where no generic app guard is needed
        # for the simple children (nested guards use constructor discrimination).
        yield f'example : Dev {e} {lt(t)} {lt(end)} := {proof(t,g,True)}\n'.encode()
    yield b'example : Confluent ([] : Env) := checked_raw_confluent [] CheckedEnv.empty\n'
    yield b'example : PiInjective ([] : Env) := checked_pi_injective [] CheckedEnv.empty\n'
    yield b'example : SortRigid ([] : Env) := checked_sort_rigid [] CheckedEnv.empty\n'
    yield 'example : ¬ Confluent invalidEnv := unchecked_raw_not_confluent\n'.encode()
    yield b'example : Conv [] (.sort 0) (.sort 0) := Conv.refl _\n'
