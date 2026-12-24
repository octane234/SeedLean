"""Concrete developments and explicit parallel proof terms."""
import json
from dependent_audit import lean_term as lt
import parallel_fixtures as f
import seedlean_parallel as s
import seedlean_refine as r
def env(g):return '['+', '.join(f'({json.dumps(k)}, ⟨.defn,{lt(f.N)},{lt(v)}⟩)' for k,v in sorted(g.items()))+']'
def par(t,g):
    k=t[0]
    if k=='c' and t[1] in g:
        v=g[t[1]];decl=f'⟨.defn,{lt(f.N)},{lt(v)}⟩'
        return f'(Par.delta (e := {env(g)}) {json.dumps(t[1])} {decl} (by decide))'
    if k in ('s','v'):return f'(Par.{"sort" if k=="s" else "var"} {t[1]})'
    if k=='c':return f'(par_refl {env(g)} {lt(t)})'
    a,b=t[1:]
    if k=='a' and a[0]=='l':return f'(Par.beta {par(a[1],g)} {par(a[2],g)} {par(b,g)})'
    return f'(Par.{ {"a":"app","p":"pi","l":"lam"}[k]} {par(a,g)} {par(b,g)})'
def groups():
    for seed,label,q,end in f.vectors():
        t=q['term'];g=q['globals'];e=env(g)
        assert s.verify(r.canonical(q))['developed']==end
        yield f'-- {seed}/{label}\nexample : develop {e} {lt(t)} = {lt(end)} := by decide\n'.encode()
        yield f'example : Par {e} {lt(t)} {lt(end)} := {par(t,g)}\n'.encode()
    yield b'example : ClosedValues ([] : Env) := by\n  intro n d h\n  simp [lookup] at h\n'
    yield 'example : ¬ ClosedValues invalidEnv := unchecked_not_closed_values\n'.encode()
    yield 'example : BDConv invalidEnv (.sort 0) (.sort 1) := unchecked_bd_sort_collision\n'.encode()
    yield b'example : BDJoin [] (.sort 0) (.sort 0) :=\n  bd_confluent [] (checked_closed_values [] CheckedEnv.empty) (.sort 0) (.sort 0) (.sort 0) (Steps.refl _) (Steps.refl _)\n'
