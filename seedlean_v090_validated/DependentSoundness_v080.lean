/-! SeedLean v0.8: additional theorems and executable exact dependent inference.
Append to the byte-identical SeedLean07_FormalAudit_v2.lean (see dependent_audit.py).
This source is a proof candidate until native Lean 4.36.0 accepts it.
No Python execution equivalence, normalization, or subject reduction is asserted. -/
namespace SeedLeanFormal
namespace Dependent080

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

-- A context entry is relative to the tail, not to the entire context.
def ContextScoped : Ctx → Prop
  | [] => True
  | a :: g => Scoped g.length a ∧ ContextScoped g

def GlobalScoped (e : Env) : Prop :=
  ∀ c a, globalType e c = some a → Scoped 0 a

theorem ctxLookup_tail_scope (g : Ctx) (i : Nat) (a : Term)
    (hg : ContextScoped g) (h : ctxLookup g i = some a) :
    Scoped (g.length - (i+1)) a := by
  induction g generalizing i with
  | nil => simp [ctxLookup] at h
  | cons b g ih =>
    cases i with
    | zero =>
      simp [ctxLookup] at h
      subst a
      simpa using hg.1
    | succ i =>
      have hs : Scoped (g.length - (i+1)) a := ih i hg.2 h
      have he : (b::g).length - (i+1+1) = g.length - (i+1) := by
        simp only [List.length_cons]
        omega
      rw [he]
      exact hs

theorem ctxLookup_lift_scope (g : Ctx) (i : Nat) (a : Term)
    (hg : ContextScoped g) (h : ctxLookup g i = some a) :
    Scoped g.length (lift (i+1) 0 a) := by
  have hb := ctxLookup_bound g i a h
  have hs := lift_scope a (g.length - (i+1)) (i+1) 0
    (ctxLookup_tail_scope g i a hg h)
  have he : g.length - (i+1) + (i+1) = g.length := by omega
  rw [he] at hs
  exact hs

theorem lookup_member (e : Env) (n : String) (d : Decl)
    (h : lookup n e = some d) : (n,d) ∈ e := by
  induction e with
  | nil => simp [lookup] at h
  | cons p e ih =>
    rcases p with ⟨k,v⟩
    by_cases he : k = n
    · subst k
      simp [lookup] at h
      subst d
      simp
    · have hh : lookup n e = some d := by simpa [lookup, he] using h
      simp only [List.mem_cons]
      exact Or.inr (ih hh)

theorem primitive_closed (c : Constant) (a : Term)
    (h : primitiveType c = some a) : Scoped 0 a := by
  cases c with
  | nat =>
    simp [primitiveType] at h
    subst a
    trivial
  | zero =>
    simp [primitiveType] at h
    subst a
    trivial
  | succ =>
    simp [primitiveType] at h
    subst a
    exact ⟨trivial,trivial⟩
  | natRec u =>
    simp [primitiveType] at h
    subst a
    exact recType_scope u
  | user n => simp [primitiveType] at h

theorem checked_global_scope (e : Env) (he : CheckedEnv e) :
    GlobalScoped e := by
  intro c a h
  cases c with
  | nat => exact primitive_closed .nat a h
  | zero => exact primitive_closed .zero a h
  | succ => exact primitive_closed .succ a h
  | natRec u => exact primitive_closed (.natRec u) a h
  | user n =>
    cases hl : lookup n e with
    | none => simp [globalType, hl] at h
    | some d =>
      simp [globalType, hl] at h
      subst a
      exact (checked_env_scope e he (n,d) (lookup_member e n d hl)).1

-- Result-type scope, genuinely dependent: the application result uses subst_scope.
-- This requires scoped tail entries and closed globals, not just a typing judgment.
theorem typing_result_scope (e : Env) (g : Ctx) (t a : Term)
    (he : GlobalScoped e) (h : HasType e g t a) (hg : ContextScoped g) :
    Scoped g.length a := by
  revert hg
  induction h with
  | sort g u => intro hg; trivial
  | var g i a h =>
    intro hg
    exact ctxLookup_lift_scope g i a hg h
  | cn g c a h =>
    intro hg
    exact scope_mono a 0 g.length (he c a h) (Nat.zero_le _)
  | pi ha hb ia ib => intro hg; trivial
  | @lam g a b t u ha hb ia ib =>
    intro hg
    have hs : Scoped g.length a := typing_term_scope e g a (.sort u) ha
    exact ⟨hs, ib ⟨hs,hg⟩⟩
  | @app g f x a b hf hx ihf ihx =>
    intro hg
    have hpi : Scoped g.length (.pi a b) := ihf hg
    have harg : Scoped g.length x := typing_term_scope e g x a hx
    have hbody : Scoped (g.length + 0 + 1) b := by simpa using hpi.2
    simpa using subst_scope b x g.length 0 hbody harg
  | @conv g t a b u ht hc hb it ib =>
    intro hg
    exact typing_term_scope e g b (.sort u) hb

theorem checked_typing_scopes (e : Env) (g : Ctx) (t a : Term)
    (he : CheckedEnv e) (hg : ContextScoped g) (h : HasType e g t a) :
    Scoped g.length t ∧ Scoped g.length a :=
  ⟨typing_term_scope e g t a h, typing_result_scope e g t a (checked_global_scope e he) h hg⟩

-- Well-formedness is stronger than the tail-scope invariant. The original
-- HasType relation accepts arbitrary contexts, so it is stated separately.
inductive WellFormedCtx (e : Env) : Ctx → Prop where
  | empty : WellFormedCtx e []
  | push {g : Ctx} {a : Term} {u : Nat} :
      WellFormedCtx e g → HasType e g a (.sort u) → WellFormedCtx e (a::g)

theorem wellformed_context_scope (e : Env) (g : Ctx) (h : WellFormedCtx e g) :
    ContextScoped g := by
  induction h with
  | empty => trivial
  | @push g a u hg ha ih =>
    exact ⟨typing_term_scope e g a (.sort u) ha, ih⟩

theorem checked_wellformed_typing_scopes (e : Env) (g : Ctx) (t a : Term)
    (he : CheckedEnv e) (hg : WellFormedCtx e g) (h : HasType e g t a) :
    Scoped g.length t ∧ Scoped g.length a :=
  checked_typing_scopes e g t a he (wellformed_context_scope e g hg) h

-- The untyped equivalence relation alone does not give typed conversion.
def TypedConversion (e : Env) (g : Ctx) (a b t : Term) : Prop :=
  HasType e g a t ∧ HasType e g b t ∧ Conv e a b

theorem typed_conversion_scopes (e : Env) (g : Ctx) (a b t : Term)
    (h : TypedConversion e g a b t) : Scoped g.length a ∧ Scoped g.length b :=
  ⟨typing_term_scope e g a t h.1, typing_term_scope e g b t h.2.1⟩

theorem typed_conversion_symm (e : Env) (g : Ctx) (a b t : Term)
    (h : TypedConversion e g a b t) : TypedConversion e g b a t :=
  ⟨h.2.1,h.1,Conv.symm h.2.2⟩

theorem typed_conversion_trans (e : Env) (g : Ctx) (a b c t : Term)
    (hab : TypedConversion e g a b t) (hbc : TypedConversion e g b c t) :
    TypedConversion e g a c t :=
  ⟨hab.1,hbc.2.1,Conv.trans hab.2.2 hbc.2.2⟩

theorem erased_open_not_typed (t : Term) :
    ¬ TypedConversion [] [] zeroT (.app (.lam natT zeroT) (.var 0)) t := by
  intro h
  exact untyped_conversion_counterexample.2.2 (typed_conversion_scopes [] [] _ _ _ h).2

-- Directional transport permits extension only if every old lookup is preserved.
def Extends (e f : Env) : Prop :=
  ∀ n d, lookup n e = some d → lookup n f = some d

theorem extends_refl (e : Env) : Extends e e := by
  intro n d h
  exact h

theorem extends_trans (e f h : Env) (hef : Extends e f) (hfh : Extends f h) :
    Extends e h := by
  intro n d hd
  exact hfh n d (hef n d hd)

theorem fresh_extension (e : Env) (n : String) (d : Decl)
    (fresh : lookup n e = none) : Extends e ((n,d)::e) := by
  intro k v hk
  have hn : n ≠ k := by
    intro h
    subst k
    rw [fresh] at hk
    contradiction
  simpa [lookup, hn] using hk

theorem global_type_transport (e f : Env) (c : Constant) (a : Term)
    (he : Extends e f) (h : globalType e c = some a) : globalType f c = some a := by
  cases c with
  | nat => exact h
  | zero => exact h
  | succ => exact h
  | natRec u => exact h
  | user n =>
    cases hl : lookup n e with
    | none => simp [globalType, hl] at h
    | some d =>
      have hh := he n d hl
      have hm : some d.typ = some a := by simpa [globalType, hl] using h
      simpa [globalType, hh] using hm

theorem conversion_transport (e f : Env) (a b : Term)
    (h : Conv e a b) (he : Extends e f) : Conv f a b := by
  induction h with
  | refl t => exact Conv.refl t
  | symm h ih => exact Conv.symm ih
  | trans h1 h2 i1 i2 => exact Conv.trans i1 i2
  | beta a b x => exact Conv.beta a b x
  | delta n d h => exact Conv.delta n d (he n d h)
  | iotaZero u p z s => exact Conv.iotaZero u p z s
  | iotaSucc u p z s n => exact Conv.iotaSucc u p z s n
  | app h1 h2 i1 i2 => exact Conv.app i1 i2
  | pi h1 h2 i1 i2 => exact Conv.pi i1 i2
  | lam h1 h2 i1 i2 => exact Conv.lam i1 i2

theorem typing_transport (e f : Env) (g : Ctx) (t a : Term)
    (h : HasType e g t a) (he : Extends e f) : HasType f g t a := by
  induction h with
  | sort g u => exact HasType.sort g u
  | var g i a h => exact HasType.var g i a h
  | cn g c a h => exact HasType.cn g c a (global_type_transport e f c a he h)
  | pi ha hb ia ib => exact HasType.pi ia ib
  | lam ha hb ia ib => exact HasType.lam ia ib
  | app hf hx ihf ihx => exact HasType.app ihf ihx
  | conv ht hc hb it ib => exact HasType.conv it (conversion_transport e f _ _ hc he) ib

theorem wellformed_context_transport (e f : Env) (g : Ctx)
    (h : WellFormedCtx e g) (he : Extends e f) : WellFormedCtx f g := by
  induction h with
  | empty => exact WellFormedCtx.empty
  | push hg ha ih => exact WellFormedCtx.push ih (typing_transport e f _ _ _ ha he)

theorem checked_member_typing (e : Env) (h : CheckedEnv e) :
    ∀ p ∈ e, HasType e [] p.2.value p.2.typ ∧
      ∃ u, HasType e [] p.2.typ (.sort u) ∧ (p.2.kind = .thm → u = 0) := by
  induction h with
  | empty => simp
  | @push e n d prior hd ih =>
    have he := fresh_extension e n d hd.1
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · obtain ⟨u,hs,hk⟩ := hd.2.2.2.1
      exact ⟨typing_transport e _ [] _ _ hd.2.2.2.2 he,
        u, typing_transport e _ [] _ _ hs he, hk⟩
    · obtain ⟨hv,u,hs,hk⟩ := ih p hp
      exact ⟨typing_transport e _ [] _ _ hv he,
        u, typing_transport e _ [] _ _ hs he, hk⟩

-- Executable proof-producing inference for exact equality only.
-- Fuel limits input syntax recursion, not normalization or actual memory.
-- Every successful result carries a proof of the unrestricted HasType relation.
abbrev Inferred (e : Env) (g : Ctx) (t : Term) := {a : Term // HasType e g t a}

def inferExact (e : Env) : (fuel : Nat) → (g : Ctx) → (t : Term) → Option (Inferred e g t)
  | 0, _, _ => none
  | fuel+1, g, .sort u => some ⟨.sort (u+1), HasType.sort g u⟩
  | fuel+1, g, .var i =>
    match h : ctxLookup g i with
    | none => none
    | some a => some ⟨lift (i+1) 0 a, HasType.var g i a h⟩
  | fuel+1, g, .cn c =>
    match h : globalType e c with
    | none => none
    | some a => some ⟨a, HasType.cn g c a h⟩
  | fuel+1, g, .pi a b =>
    match inferExact e fuel g a, inferExact e fuel (a::g) b with
    | some ⟨.sort u, ha⟩, some ⟨.sort v, hb⟩ =>
      some ⟨.sort (piLevel u v), HasType.pi ha hb⟩
    | _, _ => none
  | fuel+1, g, .lam a b =>
    match inferExact e fuel g a, inferExact e fuel (a::g) b with
    | some ⟨.sort _, ha⟩, some ⟨t, hb⟩ => some ⟨.pi a t, HasType.lam ha hb⟩
    | _, _ => none
  | fuel+1, g, .app f x =>
    match inferExact e fuel g f, inferExact e fuel g x with
    | some ⟨.pi a b, hf⟩, some ⟨xt, hx⟩ =>
      if he : xt = a then
        have hxa : HasType e g x a := he ▸ hx
        some ⟨subst x 0 b, HasType.app hf hxa⟩
      else none
    | _, _ => none

def exactType (e : Env) (fuel : Nat) (g : Ctx) (t : Term) : Option Term :=
  (inferExact e fuel g t).map Subtype.val

theorem exact_infer_sound (e : Env) (fuel : Nat) (g : Ctx) (t a : Term)
    (h : exactType e fuel g t = some a) : HasType e g t a := by
  cases hi : inferExact e fuel g t with
  | none => simp [exactType, hi] at h
  | some w =>
    have he : w.val = a := by simpa [exactType, hi] using h
    rw [← he]
    exact w.property

structure AdmissionEvidence (e : Env) (n : String) (d : Decl) : Type where
  valid : Admissible e n d

def exactAdmission (e : Env) (fuel : Nat) (n : String) (d : Decl) :
    Option (AdmissionEvidence e n d) :=
  match h : lookup n e with
  | some _ => none
  | none =>
    match inferExact e fuel [] d.typ, inferExact e fuel [] d.value with
    | some ⟨.sort u, hs⟩, some ⟨a, hv⟩ =>
      if eq : a = d.typ then
        if hk : d.kind = Kind.thm → u = 0 then
          have ht : HasType e [] d.value d.typ := eq ▸ hv
          some ⟨⟨h, typing_term_scope e [] _ _ hs, typing_term_scope e [] _ _ ht,
            ⟨u, hs, hk⟩, ht⟩⟩
        else none
      else none
    | _, _ => none

def exactCheck (e : Env) (fuel : Nat) (n : String) (d : Decl) : Bool :=
  (exactAdmission e fuel n d).isSome

theorem exact_admission_sound (e : Env) (fuel : Nat) (n : String) (d : Decl)
    (h : exactCheck e fuel n d = true) : Admissible e n d := by
  change (exactAdmission e fuel n d).isSome = true at h
  exact ((exactAdmission e fuel n d).get h).valid

theorem exact_extension_sound (e : Env) (fuel : Nat) (n : String) (d : Decl)
    (he : CheckedEnv e) (h : exactCheck e fuel n d = true) :
    CheckedEnv ((n,d)::e) :=
  CheckedEnv.push he (exact_admission_sound e fuel n d h)

end Dependent080
end SeedLeanFormal

#print axioms SeedLeanFormal.Dependent080.ctxLookup_tail_scope
#print axioms SeedLeanFormal.Dependent080.ctxLookup_lift_scope
#print axioms SeedLeanFormal.Dependent080.lookup_member
#print axioms SeedLeanFormal.Dependent080.primitive_closed
#print axioms SeedLeanFormal.Dependent080.checked_global_scope
#print axioms SeedLeanFormal.Dependent080.typing_result_scope
#print axioms SeedLeanFormal.Dependent080.checked_typing_scopes
#print axioms SeedLeanFormal.Dependent080.wellformed_context_scope
#print axioms SeedLeanFormal.Dependent080.checked_wellformed_typing_scopes
#print axioms SeedLeanFormal.Dependent080.typed_conversion_scopes
#print axioms SeedLeanFormal.Dependent080.typed_conversion_symm
#print axioms SeedLeanFormal.Dependent080.typed_conversion_trans
#print axioms SeedLeanFormal.Dependent080.erased_open_not_typed
#print axioms SeedLeanFormal.Dependent080.extends_refl
#print axioms SeedLeanFormal.Dependent080.extends_trans
#print axioms SeedLeanFormal.Dependent080.fresh_extension
#print axioms SeedLeanFormal.Dependent080.global_type_transport
#print axioms SeedLeanFormal.Dependent080.conversion_transport
#print axioms SeedLeanFormal.Dependent080.typing_transport
#print axioms SeedLeanFormal.Dependent080.wellformed_context_transport
#print axioms SeedLeanFormal.Dependent080.checked_member_typing
#print axioms SeedLeanFormal.Dependent080.exact_infer_sound
#print axioms SeedLeanFormal.Dependent080.exact_admission_sound
#print axioms SeedLeanFormal.Dependent080.exact_extension_sound
#eval IO.println "SEEDLEAN080_DEPENDENT_SPEC_COMPLETE"
