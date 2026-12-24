/-! Additive v0.8.5 candidate. Inversion is modulo the frozen untyped Conv.
Regularity assumes CheckedEnv and WellFormedCtx, not Pi injectivity.
The conditional beta bridge explicitly requires Pi injectivity. -/
namespace SeedLeanFormal.Inversion085
open SeedLeanFormal Dependent080 Context081 Naturality082 Binder083 Reduction084
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

inductive HeadTyping (e : Env) : Ctx → Term → Term → Prop where
  | sort (g : Ctx) (u : Nat) : HeadTyping e g (.sort u) (.sort (u+1))
  | var (g : Ctx) (i : Nat) (a : Term) : ctxLookup g i = some a → HeadTyping e g (.var i) (lift (i+1) 0 a)
  | cn (g : Ctx) (c : Constant) (a : Term) : globalType e c = some a → HeadTyping e g (.cn c) a
  | pi {g : Ctx} {a b : Term} {u v : Nat} : HasType e g a (.sort u) → HasType e (a::g) b (.sort v) → HeadTyping e g (.pi a b) (.sort (piLevel u v))
  | lam {g : Ctx} {a b t : Term} {u : Nat} : HasType e g a (.sort u) → HasType e (a::g) b t → HeadTyping e g (.lam a b) (.pi a t)
  | app {g : Ctx} {f x a b : Term} : HasType e g f (.pi a b) → HasType e g x a → HeadTyping e g (.app f x) (subst x 0 b)

theorem head_has_type (e : Env) (g : Ctx) (t a : Term) (h : HeadTyping e g t a) : HasType e g t a := by
  cases h with
  | sort => exact HasType.sort _ _
  | var => exact HasType.var _ _ _ (by assumption)
  | cn => exact HasType.cn _ _ _ (by assumption)
  | pi ha hb => exact HasType.pi ha hb
  | lam ha hb => exact HasType.lam ha hb
  | app hf hx => exact HasType.app hf hx

theorem strip_conversion (e : Env) (g : Ctx) (t a : Term) (h : HasType e g t a) :
    ∃ b, HeadTyping e g t b ∧ Conv e b a := by
  induction h with
  | sort g u => exact ⟨_, HeadTyping.sort g u, Conv.refl _⟩
  | var g i a hl => exact ⟨_, HeadTyping.var g i a hl, Conv.refl _⟩
  | cn g c a hl => exact ⟨_, HeadTyping.cn g c a hl, Conv.refl _⟩
  | pi ha hb ia ib => exact ⟨_, HeadTyping.pi ha hb, Conv.refl _⟩
  | lam ha hb ia ib => exact ⟨_, HeadTyping.lam ha hb, Conv.refl _⟩
  | app hf hx ihf ihx => exact ⟨_, HeadTyping.app hf hx, Conv.refl _⟩
  | conv ht hc hb it ib =>
    obtain ⟨p,hp,cp⟩ := it
    exact ⟨p,hp,Conv.trans cp hc⟩

theorem generation_reconstruct (e : Env) (g : Ctx) (t a b : Term) (u : Nat)
    (h : HeadTyping e g t b) (hc : Conv e b a) (ha : HasType e g a (.sort u)) :
    HasType e g t a := HasType.conv (head_has_type e g t b h) hc ha

theorem invert_sort (e : Env) (g : Ctx) (u : Nat) (t : Term)
    (h : HasType e g (.sort u) t) : Conv e (.sort (u+1)) t := by
  obtain ⟨b,hb,hc⟩ := strip_conversion e g (.sort u) t h
  cases hb
  exact hc

theorem invert_var (e : Env) (g : Ctx) (i : Nat) (t : Term)
    (h : HasType e g (.var i) t) :
    ∃ a, ctxLookup g i = some a ∧ Conv e (lift (i+1) 0 a) t := by
  obtain ⟨b,hb,hc⟩ := strip_conversion e g (.var i) t h
  cases hb
  exact ⟨_,by assumption,hc⟩

theorem invert_cn (e : Env) (g : Ctx) (c : Constant) (t : Term)
    (h : HasType e g (.cn c) t) :
    ∃ a, globalType e c = some a ∧ Conv e a t := by
  obtain ⟨b,hb,hc⟩ := strip_conversion e g (.cn c) t h
  cases hb
  exact ⟨_,by assumption,hc⟩

theorem invert_pi (e : Env) (g : Ctx) (a b t : Term)
    (h : HasType e g (.pi a b) t) :
    ∃ u v, HasType e g a (.sort u) ∧ HasType e (a::g) b (.sort v) ∧
      Conv e (.sort (piLevel u v)) t := by
  obtain ⟨p,hp,hc⟩ := strip_conversion e g (.pi a b) t h
  cases hp with
  | pi ha hb => exact ⟨_,_,ha,hb,hc⟩

theorem invert_lam (e : Env) (g : Ctx) (a b t : Term)
    (h : HasType e g (.lam a b) t) :
    ∃ u v, HasType e g a (.sort u) ∧ HasType e (a::g) b v ∧
      Conv e (.pi a v) t := by
  obtain ⟨p,hp,hc⟩ := strip_conversion e g (.lam a b) t h
  cases hp with
  | lam ha hb => exact ⟨_,_,ha,hb,hc⟩

theorem invert_app (e : Env) (g : Ctx) (f x t : Term)
    (h : HasType e g (.app f x) t) :
    ∃ a b, HasType e g f (.pi a b) ∧ HasType e g x a ∧
      Conv e (subst x 0 b) t := by
  obtain ⟨p,hp,hc⟩ := strip_conversion e g (.app f x) t h
  cases hp with
  | app hf hx => exact ⟨_,_,hf,hx,hc⟩

theorem nat_type (e : Env) (g : Ctx) : HasType e g natT (.sort 1) :=
  HasType.cn g .nat (.sort 1) rfl

theorem zero_type (e : Env) (g : Ctx) : HasType e g zeroT natT :=
  HasType.cn g .zero natT rfl

theorem succ_type (e : Env) (g : Ctx) : HasType e g succT (.pi natT natT) :=
  HasType.cn g .succ (.pi natT natT) rfl

def recM (u : Nat) : Term := .pi natT (.sort u)
def recB : Term := .app (.var 0) zeroT
def recP : Term := .app (.var 2) (.var 0)
def recQ : Term := .app (.var 3) (.app succT (.var 1))
def recD : Term := .pi natT (.pi recP recQ)
def recR : Term := .pi natT (.app (.var 3) (.var 0))

theorem rec_motive_formed (e : Env) (u : Nat) :
    HasType e [] (recM u) (.sort (piLevel 1 (u+1))) :=
  HasType.pi (nat_type e []) (HasType.sort [natT] u)

theorem rec_base_formed (e : Env) (u : Nat) :
    HasType e [recM u] recB (.sort u) := by
  have hf : HasType e [recM u] (.var 0) (.pi natT (.sort u)) :=
    HasType.var [recM u] 0 (recM u) rfl
  exact HasType.app hf (zero_type e [recM u])

theorem rec_step_formed (e : Env) (u : Nat) :
    HasType e [recB,recM u] recD (.sort (piLevel 1 (piLevel u u))) := by
  let g : Ctx := [natT,recB,recM u]
  have hm : HasType e g (.var 2) (.pi natT (.sort u)) :=
    HasType.var g 2 (recM u) rfl
  have hn : HasType e g (.var 0) natT := HasType.var g 0 natT rfl
  have hp : HasType e g recP (.sort u) := HasType.app hm hn
  have hml : HasType e (recP::g) (.var 3) (.pi natT (.sort u)) :=
    HasType.var (recP::g) 3 (recM u) rfl
  have hnl : HasType e (recP::g) (.var 1) natT := HasType.var (recP::g) 1 natT rfl
  have hsn : HasType e (recP::g) (.app succT (.var 1)) natT :=
    HasType.app (succ_type e (recP::g)) hnl
  have hq : HasType e (recP::g) recQ (.sort u) := HasType.app hml hsn
  exact HasType.pi (nat_type e [recB,recM u]) (HasType.pi hp hq)

theorem rec_result_formed (e : Env) (u : Nat) :
    HasType e [recD,recB,recM u] recR (.sort (piLevel 1 u)) := by
  let g : Ctx := [natT,recD,recB,recM u]
  have hm : HasType e g (.var 3) (.pi natT (.sort u)) :=
    HasType.var g 3 (recM u) rfl
  have hn : HasType e g (.var 0) natT := HasType.var g 0 natT rfl
  have hr : HasType e g (.app (.var 3) (.var 0)) (.sort u) := HasType.app hm hn
  exact HasType.pi (nat_type e [recD,recB,recM u]) hr

theorem rec_type_formed (e : Env) (u : Nat) :
    HasType e [] (recType u)
      (.sort (piLevel (piLevel 1 (u+1)) (piLevel u (piLevel (piLevel 1 (piLevel u u)) (piLevel 1 u))))) :=
  HasType.pi (rec_motive_formed e u)
    (HasType.pi (rec_base_formed e u) (HasType.pi (rec_step_formed e u) (rec_result_formed e u)))

theorem primitive_regularity (e : Env) (c : Constant) (a : Term)
    (h : primitiveType c = some a) : ∃ u, HasType e [] a (.sort u) := by
  cases c with
  | nat =>
    have ha : Term.sort 1 = a := Option.some.inj h
    subst a
    exact ⟨2,HasType.sort [] 1⟩
  | zero =>
    have ha : natT = a := Option.some.inj h
    subst a
    exact ⟨1,nat_type e []⟩
  | succ =>
    have ha : Term.pi natT natT = a := Option.some.inj h
    subst a
    exact ⟨piLevel 1 1,HasType.pi (nat_type e []) (nat_type e [natT])⟩
  | natRec u =>
    have ha : recType u = a := Option.some.inj h
    subst a
    exact ⟨_,rec_type_formed e u⟩
  | user n => simp [primitiveType] at h

theorem global_type_formed (e : Env) (g : Ctx) (c : Constant) (a : Term)
    (he : CheckedEnv e) (h : globalType e c = some a) : ∃ u, HasType e g a (.sort u) := by
  have aux : ∀ k, primitiveType k = some a → ∃ u, HasType e g a (.sort u) := by
    intro k hk
    obtain ⟨u,hu⟩ := primitive_regularity e k a hk
    exact ⟨u,closed_typing_transport e g a (.sort u) he hu⟩
  cases c with
  | nat => exact aux .nat h
  | zero => exact aux .zero h
  | succ => exact aux .succ h
  | natRec u => exact aux (.natRec u) h
  | user n =>
    cases hl : lookup n e with
    | none => simp [globalType,hl] at h
    | some d =>
      have ha : d.typ = a := by simpa [globalType,hl] using h
      subst a
      obtain ⟨hv,u,hs,hk⟩ := checked_member_typing e he (n,d) (lookup_member e n d hl)
      exact ⟨u,closed_typing_transport e g d.typ (.sort u) he hs⟩

theorem lookup_type_formed (e : Env) (g : Ctx) (he : CheckedEnv e)
    (hg : WellFormedCtx e g) (i : Nat) (a : Term) (hl : ctxLookup g i = some a) :
    ∃ u, HasType e g (lift (i+1) 0 a) (.sort u) := by
  induction hg generalizing i a with
  | empty => simp [ctxLookup] at hl
  | @push g b u hg hb ih =>
    cases i with
    | zero =>
      have ha : b = a := Option.some.inj hl
      subst a
      exact ⟨u,head_weakening e g b (.sort u) b he hb⟩
    | succ i =>
      change ctxLookup g i = some a at hl
      obtain ⟨v,hv⟩ := ih i a hl
      refine ⟨v,?_⟩
      rw [← lift_succ a (i+1)]
      exact head_weakening e g (lift (i+1) 0 a) (.sort v) b he hv

theorem typing_regularity (e : Env) (g : Ctx) (t a : Term)
    (ht : HasType e g t a) (he : CheckedEnv e) (hg : WellFormedCtx e g) :
    ∃ u, HasType e g a (.sort u) := by
  revert hg
  induction ht with
  | sort g u => intro hg; exact ⟨u+2,HasType.sort g (u+1)⟩
  | var g i a hl => intro hg; exact lookup_type_formed e g he hg i a hl
  | cn g c a hl => intro hg; exact global_type_formed e g c a he hl
  | @pi g a b u v ha hb ia ib =>
    intro hg
    exact ⟨piLevel u v+1,HasType.sort g (piLevel u v)⟩
  | @lam g a b t u ha hb ia ib =>
    intro hg
    obtain ⟨v,hv⟩ := ib (WellFormedCtx.push hg ha)
    exact ⟨piLevel u v,HasType.pi ha hv⟩
  | @app g f x a b hf hx ihf ihx =>
    intro hg
    obtain ⟨u,hu⟩ := ihf hg
    obtain ⟨v,w,ha,hb,hc⟩ := invert_pi e g a b (.sort u) hu
    exact ⟨w,head_substitution e g a x b (.sort w) he hx hb⟩
  | @conv g t a b u ht hc hb it ib =>
    intro hg
    exact ⟨u,hb⟩

-- Deliberately a hypothesis, NOT a theorem about the frozen conversion relation.
def PiInjective (e : Env) : Prop :=
  ∀ a b c d, Conv e (.pi a b) (.pi c d) → Conv e a c ∧ Conv e b d

theorem beta_subject_reduction_if_pi_injective (e : Env) (g : Ctx) (a b x t : Term)
    (he : CheckedEnv e) (hg : WellFormedCtx e g) (hi : PiInjective e)
    (ht : HasType e g (.app (.lam a b) x) t) : HasType e g (subst x 0 b) t := by
  obtain ⟨c,d,hf,hx,htc⟩ := invert_app e g (.lam a b) x t ht
  obtain ⟨u,v,ha,hb,hpc⟩ := invert_lam e g a b (.pi c d) hf
  obtain ⟨hac,hvd⟩ := hi a v c d hpc
  have hxa : HasType e g x a := HasType.conv hx (Conv.symm hac) ha
  have hr := head_substitution e g a x b v he hxa hb
  have hc : Conv e (subst x 0 v) (subst x 0 d) := by
    simpa only [psub_head] using psub_conversion e (headImage x) v d hvd he
  obtain ⟨w,hw⟩ := typing_regularity e g (.app (.lam a b) x) t ht he hg
  exact HasType.conv hr (Conv.trans hc htc) hw

theorem delta_subject_reduction (e : Env) (g : Ctx) (n : String) (d : Decl) (t : Term)
    (he : CheckedEnv e) (hg : WellFormedCtx e g)
    (hl : lookup n e = some d) (ht : HasType e g (.cn (.user n)) t) :
    HasType e g d.value t := by
  obtain ⟨a,ha,hc⟩ := invert_cn e g (.user n) t ht
  have hdt : d.typ = a := by simpa [globalType,hl] using ha
  subst a
  have hv := (checked_member_typing e he (n,d) (lookup_member e n d hl)).1
  obtain ⟨u,hu⟩ := typing_regularity e g (.cn (.user n)) t ht he hg
  exact HasType.conv (closed_typing_transport e g d.value d.typ he hv) hc hu

-- Omitting context or environment formation breaks regularity.
theorem unchecked_context_counterexample :
    HasType [] [.var 0] (.var 0) (.var 1) ∧
      ¬ (∃ u, HasType [] [.var 0] (.var 1) (.sort u)) := by
  constructor
  · exact HasType.var [.var 0] 0 (.var 0) rfl
  · rintro ⟨u,h⟩
    have hs := typing_term_scope [] [.var 0] (.var 1) (.sort u) h
    simp [Scoped] at hs

def badEnv : Env := [("badType",⟨.defn,.var 0,zeroT⟩)]

theorem unchecked_global_counterexample :
    HasType badEnv [] (.cn (.user "badType")) (.var 0) ∧
      ¬ (∃ u, HasType badEnv [] (.var 0) (.sort u)) := by
  constructor
  · exact HasType.cn [] (.user "badType") (.var 0) rfl
  · rintro ⟨u,h⟩
    have hs := typing_term_scope badEnv [] (.var 0) (.sort u) h
    simp [Scoped] at hs

def natAlias : Term := .app (.lam (.sort 1) (.var 0)) natT

theorem alias_formed : HasType [] [] natAlias (.sort 1) := by
  have hb : HasType [] [.sort 1] (.var 0) (.sort 1) :=
    HasType.var [.sort 1] 0 (.sort 1) rfl
  exact HasType.app (HasType.lam (HasType.sort [] 1) hb) (nat_type [] [])

theorem literal_inversion_counterexample :
    HasType [] [] zeroT natAlias ∧ natAlias ≠ natT := by
  have hc : Conv [] natAlias natT := Conv.beta (.sort 1) (.var 0) natT
  exact ⟨HasType.conv (zero_type [] []) (Conv.symm hc) alias_formed, by decide⟩


#print axioms head_has_type
#print axioms strip_conversion
#print axioms generation_reconstruct
#print axioms invert_sort
#print axioms invert_var
#print axioms invert_cn
#print axioms invert_pi
#print axioms invert_lam
#print axioms invert_app
#print axioms nat_type
#print axioms zero_type
#print axioms succ_type
#print axioms rec_motive_formed
#print axioms rec_base_formed
#print axioms rec_step_formed
#print axioms rec_result_formed
#print axioms rec_type_formed
#print axioms primitive_regularity
#print axioms global_type_formed
#print axioms lookup_type_formed
#print axioms typing_regularity
#print axioms beta_subject_reduction_if_pi_injective
#print axioms delta_subject_reduction
#print axioms unchecked_context_counterexample
#print axioms unchecked_global_counterexample
#print axioms alias_formed
#print axioms literal_inversion_counterexample
end SeedLeanFormal.Inversion085
#eval IO.println "SEEDLEAN085_INVERSION_SPEC_COMPLETE"
