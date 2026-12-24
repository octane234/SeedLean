"""Explicit arguments in every decision fixture, including result type."""
import inversion_fixtures as fx
import reduction_formal_fixtures as rf
import seedlean_dependent as d
lt,lc=rf.lt,rf.lc

def groups():
    for label,q in fx.positive():
        g,t,a=(q[k] for k in ('context','term','type'))
        if label=='converted_claim':
            yield b'-- Conversion is not literal inversion\nexample : \xe2\x88\x83 u, HasType [] [] natAlias (.sort u) :=\n  typing_regularity [] [] zeroT natAlias literal_inversion_counterexample.1 CheckedEnv.empty WellFormedCtx.empty\n'
            continue
        ht=rf.at(g,t,a)
        hg=f'(exactWF_sound [] 101 {lc(g)} (by decide))'
        yield f'-- {label}\nexample : ∃ u, HasType [] {lc(g)} {lt(a)} (.sort u) :=\n  typing_regularity [] {lc(g)} {lt(t)} {lt(a)} {ht} CheckedEnv.empty {hg}\n'.encode()
    yield '''example : Conv [] (.sort 1) (.sort 1) :=
  invert_sort [] [] 0 (.sort 1) (HasType.sort [] 0)
'''.encode()
    yield '''example : ∃ a, ctxLookup [natT] 0 = some a ∧ Conv [] (lift (0+1) 0 a) natT :=
  invert_var [] [natT] 0 natT (HasType.var [natT] 0 natT rfl)
'''.encode()
    yield '''example : ∃ a, globalType [] .zero = some a ∧ Conv [] a natAlias :=
  invert_cn [] [] .zero natAlias literal_inversion_counterexample.1
'''.encode()
    yield '''example : ∃ u v, HasType [] [] natT (.sort u) ∧ HasType [] [natT] natT (.sort v) ∧ Conv [] (.sort (piLevel u v)) (.sort 1) :=
  invert_pi [] [] natT natT (.sort 1) (HasType.pi (nat_type [] []) (nat_type [] [natT]))
'''.encode()
    yield '''example : ∃ u v, HasType [] [] natT (.sort u) ∧ HasType [] [natT] (.var 0) v ∧ Conv [] (.pi natT v) (.pi natT natT) :=
  invert_lam [] [] natT (.var 0) (.pi natT natT) (HasType.lam (nat_type [] []) (HasType.var [natT] 0 natT rfl))
'''.encode()
    yield '''example : ∃ a b, HasType [] [] succT (.pi a b) ∧ HasType [] [] zeroT a ∧ Conv [] (subst zeroT 0 b) natT :=
  invert_app [] [] succT zeroT natT (HasType.app (succ_type [] []) (zero_type [] []))
'''.encode()
    yield '''example : HasType [] [.var 0] (.var 0) (.var 1) ∧ ¬ (∃ u, HasType [] [.var 0] (.var 1) (.sort u)) := unchecked_context_counterexample
'''.encode()
    yield '''example : HasType badEnv [] (.cn (.user "badType")) (.var 0) ∧ ¬ (∃ u, HasType badEnv [] (.var 0) (.sort u)) := unchecked_global_counterexample
'''.encode()
    yield '''example : HasType [] [] zeroT natAlias ∧ natAlias ≠ natT := literal_inversion_counterexample
'''.encode()
    yield '''example : PiInjective [] → HasType [] [] (subst zeroT 0 (.var 0)) natT := by
  intro hi
  have ht : HasType [] [] (.app (.lam natT (.var 0)) zeroT) natT :=
    HasType.app (HasType.lam (nat_type [] []) (HasType.var [natT] 0 natT rfl)) (zero_type [] [])
  exact beta_subject_reduction_if_pi_injective [] [] natT (.var 0) zeroT natT CheckedEnv.empty WellFormedCtx.empty hi ht
'''.encode()
    yield '''example : HasType [("identity",⟨.thm,identityType,identityValue⟩)] [] identityValue identityType :=
  delta_subject_reduction [("identity",⟨.thm,identityType,identityValue⟩)] [] "identity" ⟨.thm,identityType,identityValue⟩ identityType
    (CheckedEnv.push CheckedEnv.empty identity_admissible) (by decide)
    (HasType.cn [] (.user "identity") identityType (by decide))
'''.encode()
if __name__=='__main__':print(len(list(groups())))
