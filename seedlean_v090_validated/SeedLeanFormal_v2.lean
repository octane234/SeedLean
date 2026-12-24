import Lean

/-! SeedLean 0.7 restricted mathematical specification.
Theorems in this file are proof candidates until checked by official Lean.
No axioms, sorry, native_decide or unchecked admission are used here.
The model omits resource bounds, serialization and Python object semantics. -/
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace SeedLeanFormal

inductive Constant where
  | nat | zero | succ | natRec (u : Nat) | user (name : String)
  deriving DecidableEq, Repr

inductive Term where
  | sort (u : Nat)
  | var (i : Nat)
  | cn (c : Constant)
  | pi (a b : Term)
  | lam (a b : Term)
  | app (f x : Term)
  deriving DecidableEq, Repr

open Term

def Scoped (n : Nat) : Term → Prop
  | .sort _ => True
  | .var i => i < n
  | .cn _ => True
  | .pi a b | .lam a b => Scoped n a ∧ Scoped (n+1) b
  | .app f x => Scoped n f ∧ Scoped n x

def isScoped (n : Nat) : Term → Bool
  | .sort _ | .cn _ => true
  | .var i => decide (i < n)
  | .pi a b | .lam a b => isScoped n a && isScoped (n+1) b
  | .app f x => isScoped n f && isScoped n x

theorem scoped_reflect (t : Term) (n : Nat) : isScoped n t = true ↔ Scoped n t := by
  induction t generalizing n <;> simp_all [isScoped, Scoped]

def lift (a c : Nat) : Term → Term
  | .sort u => .sort u
  | .var i => .var (if c ≤ i then i+a else i)
  | .cn x => .cn x
  | .pi t b => .pi (lift a c t) (lift a (c+1) b)
  | .lam t b => .lam (lift a c t) (lift a (c+1) b)
  | .app f x => .app (lift a c f) (lift a c x)

def subst (arg : Term) (d : Nat) : Term → Term
  | .sort u => .sort u
  | .var i => if i = d then lift d 0 arg else .var (if d < i then i-1 else i)
  | .cn x => .cn x
  | .pi t b => .pi (subst arg d t) (subst arg (d+1) b)
  | .lam t b => .lam (subst arg d t) (subst arg (d+1) b)
  | .app f x => .app (subst arg d f) (subst arg d x)

theorem scope_mono (t : Term) (n m : Nat) (h : Scoped n t) (hn : n ≤ m) : Scoped m t := by
  induction t generalizing n m with
  | sort u => trivial
  | var i => simp only [Scoped] at h ⊢; omega
  | cn x => trivial
  | pi a b ha hb =>
    exact ⟨ha n m h.1 hn, hb (n+1) (m+1) h.2 (by omega)⟩
  | lam a b ha hb =>
    exact ⟨ha n m h.1 hn, hb (n+1) (m+1) h.2 (by omega)⟩
  | app f x hf hx => exact ⟨hf n m h.1 hn, hx n m h.2 hn⟩

theorem lift_zero (t : Term) (c : Nat) : lift 0 c t = t := by
  induction t generalizing c <;> simp_all [lift]

theorem lift_scope (t : Term) (n a c : Nat) (h : Scoped n t) : Scoped (n+a) (lift a c t) := by
  induction t generalizing n c with
  | sort u => trivial
  | var i =>
    simp only [lift, Scoped] at h ⊢
    split <;> omega
  | cn x => trivial
  | pi t b ht hb =>
    simp only [lift, Scoped] at h ⊢
    exact ⟨ht n c h.1, by simpa [Nat.add_right_comm] using hb (n+1) (c+1) h.2⟩
  | lam t b ht hb =>
    simp only [lift, Scoped] at h ⊢
    exact ⟨ht n c h.1, by simpa [Nat.add_right_comm] using hb (n+1) (c+1) h.2⟩
  | app f x hf hx => exact ⟨hf n c h.1, hx n c h.2⟩

theorem lift_above_scope (t : Term) (n a c : Nat) (h : Scoped n t) (hc : n ≤ c) : lift a c t = t := by
  induction t generalizing n c with
  | sort u => rfl
  | var i =>
    simp only [Scoped] at h
    have hh : ¬ c ≤ i := by omega
    simp [lift, hh]
  | cn x => rfl
  | pi t b ht hb =>
    simp only [lift]
    rw [ht n c h.1 hc, hb (n+1) (c+1) h.2 (by omega)]
  | lam t b ht hb =>
    simp only [lift]
    rw [ht n c h.1 hc, hb (n+1) (c+1) h.2 (by omega)]
  | app f x hf hx => simp only [lift, hf n c h.1 hc, hx n c h.2 hc]

theorem subst_scope (body arg : Term) (n d : Nat)
    (hb : Scoped (n+d+1) body) (ha : Scoped n arg) : Scoped (n+d) (subst arg d body) := by
  induction body generalizing d with
  | sort u => trivial
  | var i =>
    simp only [subst]
    split
    · exact lift_scope arg n d 0 ha
    · simp only [Scoped] at hb ⊢
      split <;> omega
  | cn x => trivial
  | pi t b ht ih =>
    simp only [subst, Scoped] at hb ⊢
    exact ⟨ht d hb.1, ih (d+1) hb.2⟩
  | lam t b ht ih =>
    simp only [subst, Scoped] at hb ⊢
    exact ⟨ht d hb.1, ih (d+1) hb.2⟩
  | app f x hf hx => exact ⟨hf d hb.1, hx d hb.2⟩

theorem beta_scope (a b x : Term) (n : Nat) (hf : Scoped n (.lam a b)) (hx : Scoped n x) :
    Scoped n (subst x 0 b) := by
  simpa using subst_scope b x n 0 hf.2 hx

-- The executable primitive type schema mirrors the frozen Python kernel.
def natT : Term := .cn .nat
def zeroT : Term := .cn .zero
def succT : Term := .cn .succ
def recT (u : Nat) : Term := .cn (.natRec u)
def recType (u : Nat) : Term :=
  .pi (.pi natT (.sort u))
    (.pi (.app (.var 0) zeroT)
      (.pi (.pi natT (.pi (.app (.var 2) (.var 0))
          (.app (.var 3) (.app succT (.var 1)))))
        (.pi natT (.app (.var 3) (.var 0)))))

def primitiveType : Constant → Option Term
  | .nat => some (.sort 1)
  | .zero => some natT
  | .succ => some (.pi natT natT)
  | .natRec u => some (recType u)
  | .user _ => none

theorem recType_scope (u : Nat) : Scoped 0 (recType u) := by
  simp [recType, natT, zeroT, succT, Scoped]

def recApp (u : Nat) (p z step n : Term) : Term :=
  .app (.app (.app (.app (recT u) p) z) step) n

def piLevel (u v : Nat) : Nat := if v = 0 then 0 else max u v

theorem piLevel_prop (u : Nat) : piLevel u 0 = 0 := rfl

theorem piLevel_type (u v : Nat) (h : v ≠ 0) : piLevel u v = max u v := by simp [piLevel, h]

inductive Kind where
  | defn | thm
  deriving DecidableEq, Repr

structure Decl where
  kind : Kind
  typ : Term
  value : Term
  deriving DecidableEq, Repr

abbrev Env := List (String × Decl)
abbrev Ctx := List Term

def ctxLookup : Ctx → Nat → Option Term
  | [], _ => none
  | a::_, 0 => some a
  | _::g, i+1 => ctxLookup g i

theorem ctxLookup_bound (g : Ctx) (i : Nat) (a : Term)
    (h : ctxLookup g i = some a) : i < g.length := by
  induction g generalizing i with
  | nil => simp [ctxLookup] at h
  | cons b g ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hh : i < g.length := ih i h
      simp only [List.length_cons]
      omega

def lookup (name : String) : Env → Option Decl
  | [] => none
  | (n,d)::rest => if n = name then some d else lookup name rest

def globalType (e : Env) (c : Constant) : Option Term :=
  match c with
  | .user n => (lookup n e).map Decl.typ
  | other => primitiveType other

-- Root reduction and congruence. Conversion is its equivalence closure.
-- This is a declarative relation, NOT a formalized Python whnf algorithm.
inductive Conv (e : Env) : Term → Term → Prop where
  | refl (t : Term) : Conv e t t
  | symm {a b : Term} : Conv e a b → Conv e b a
  | trans {a b c : Term} : Conv e a b → Conv e b c → Conv e a c
  | beta (a b x : Term) : Conv e (.app (.lam a b) x) (subst x 0 b)
  | delta (n : String) (d : Decl) : lookup n e = some d → Conv e (.cn (.user n)) d.value
  | iotaZero (u : Nat) (p z s : Term) : Conv e (recApp u p z s zeroT) z
  | iotaSucc (u : Nat) (p z s n : Term) : Conv e (recApp u p z s (.app succT n)) (.app (.app s n) (recApp u p z s n))
  | app {f g x y : Term} : Conv e f g → Conv e x y → Conv e (.app f x) (.app g y)
  | pi {a b c d : Term} : Conv e a c → Conv e b d → Conv e (.pi a b) (.pi c d)
  | lam {a b c d : Term} : Conv e a c → Conv e b d → Conv e (.lam a b) (.lam c d)

theorem iota_zero_scope (u n : Nat) (p z s : Term) (h : Scoped n (recApp u p z s zeroT)) : Scoped n z := by
  exact h.1.1.2

theorem iota_succ_scope (u n : Nat) (p z s k : Term) (h : Scoped n (recApp u p z s (.app succT k))) :
    Scoped n (.app (.app s k) (recApp u p z s k)) := by
  have hp : Scoped n p := h.1.1.1.2
  have hz : Scoped n z := h.1.1.2
  have hs : Scoped n s := h.1.2
  have hk : Scoped n k := h.2.2
  exact ⟨⟨hs,hk⟩,⟨⟨⟨⟨trivial,hp⟩,hz⟩,hs⟩,hk⟩⟩

-- Declarative dependent typing. Context entries use the same tail-relative
-- representation as the Python kernel, most recent binder first.
-- No cumulativity, proof irrelevance, eta, native equality or general inductives.
inductive HasType (e : Env) : Ctx → Term → Term → Prop where
  | sort (g : Ctx) (u : Nat) : HasType e g (.sort u) (.sort (u+1))
  | var (g : Ctx) (i : Nat) (a : Term) : ctxLookup g i = some a → HasType e g (.var i) (lift (i+1) 0 a)
  | cn (g : Ctx) (c : Constant) (a : Term) : globalType e c = some a → HasType e g (.cn c) a
  | pi {g : Ctx} {a b : Term} {u v : Nat} : HasType e g a (.sort u) → HasType e (a::g) b (.sort v) → HasType e g (.pi a b) (.sort (piLevel u v))
  | lam {g : Ctx} {a b t : Term} {u : Nat} : HasType e g a (.sort u) → HasType e (a::g) b t → HasType e g (.lam a b) (.pi a t)
  | app {g : Ctx} {f x a b : Term} : HasType e g f (.pi a b) → HasType e g x a → HasType e g (.app f x) (subst x 0 b)
  | conv {g : Ctx} {t a b : Term} {u : Nat} : HasType e g t a → Conv e a b → HasType e g b (.sort u) → HasType e g t b

-- Scope of the subject follows from the typing derivation itself.
theorem typing_term_scope (e : Env) (g : Ctx) (t a : Term) (h : HasType e g t a) : Scoped g.length t := by
  induction h with
  | sort => trivial
  | var g i a h => exact ctxLookup_bound g i a h
  | cn => trivial
  | pi ha hb ia ib => exact ⟨ia, ib⟩
  | lam ha hb ia ib => exact ⟨ia, ib⟩
  | app hf hx ihf ihx => exact ⟨ihf, ihx⟩
  | conv ht hc hb it ib => exact it

-- A symmetric *untyped* conversion relation is not scope preserving.
-- Reverse beta can introduce an unbound variable into an erased argument.
theorem untyped_conversion_counterexample :
    Conv [] zeroT (.app (.lam natT zeroT) (.var 0)) ∧
      Scoped 0 zeroT ∧ ¬ Scoped 0 (.app (.lam natT zeroT) (.var 0)) := by
  constructor
  · exact Conv.symm (Conv.beta natT zeroT (.var 0))
  · simp [Scoped, zeroT, natT]

-- Admission requires mathematical evidence as a premise. This is a specification,
-- not an executable decision procedure for dependent typing.
def Admissible (e : Env) (n : String) (d : Decl) : Prop :=
  lookup n e = none ∧ Scoped 0 d.typ ∧ Scoped 0 d.value ∧
    (∃ u : Nat, HasType e [] d.typ (.sort u) ∧ (d.kind = .thm → u = 0)) ∧
    HasType e [] d.value d.typ

inductive CheckedEnv : Env → Prop where
  | empty : CheckedEnv []
  | push {e : Env} {n : String} {d : Decl} : CheckedEnv e → Admissible e n d → CheckedEnv ((n,d)::e)

theorem admission_has_type (e : Env) (n : String) (d : Decl) (h : Admissible e n d) : HasType e [] d.value d.typ := h.2.2.2.2

theorem checked_env_scope (e : Env) (h : CheckedEnv e) : ∀ p ∈ e, Scoped 0 p.2.typ ∧ Scoped 0 p.2.value := by
  induction h with
  | empty => simp
  | push prior hd ih =>
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hd.2.1, hd.2.2.1⟩
    · exact ih p hp

-- A separately executable structural preflight, NOT mathematical admission.
def known (names : List String) : Term → Bool
  | .cn (.user n) => names.contains n
  | .sort _ | .var _ | .cn _ => true
  | .pi a b | .lam a b | .app a b => known names a && known names b

def preflight (names : List String) (n : String) (d : Decl) : Bool :=
  !names.contains n && isScoped 0 d.typ && isScoped 0 d.value && known names d.typ && known names d.value

theorem preflight_sound (names : List String) (n : String) (d : Decl)
    (h : preflight names n d = true) : names.contains n = false ∧ Scoped 0 d.typ ∧ Scoped 0 d.value ∧ known names d.typ = true ∧ known names d.value = true := by
  simpa [preflight, scoped_reflect, and_assoc] using h

-- Explicit proof object for the original identity theorem in this model.
def identityType : Term := .pi (.sort 0) (.pi (.var 0) (.var 1))
def identityValue : Term := .lam (.sort 0) (.lam (.var 0) (.var 0))

theorem identity_typing : HasType [] [] identityValue identityType := by
  unfold identityValue identityType
  apply HasType.lam (u := 1)
  · exact HasType.sort [] 0
  · apply HasType.lam (u := 0)
    · exact HasType.var [.sort 0] 0 (.sort 0) rfl
    · exact HasType.var [.var 0, .sort 0] 0 (.var 0) rfl

theorem identity_statement_typing : HasType [] [] identityType (.sort 0) := by
  unfold identityType
  apply HasType.pi (u := 1) (v := 0)
  · exact HasType.sort [] 0
  · apply HasType.pi (u := 0) (v := 0)
    · exact HasType.var [.sort 0] 0 (.sort 0) rfl
    · exact HasType.var [.var 0, .sort 0] 1 (.sort 0) rfl

theorem identity_admissible : Admissible [] "identity" ⟨.thm, identityType, identityValue⟩ := by
  exact ⟨rfl, typing_term_scope [] [] _ _ identity_statement_typing,
    typing_term_scope [] [] _ _ identity_typing,
    ⟨0, identity_statement_typing, fun _ => rfl⟩, identity_typing⟩

-- Removing a binder outside a term's scope cannot change the term.
theorem subst_above_scope (body arg : Term) (n d : Nat)
    (h : Scoped n body) (hd : n ≤ d) : subst arg d body = body := by
  induction body generalizing n d with
  | sort u => rfl
  | var i =>
    simp only [Scoped] at h
    have hne : i ≠ d := by omega
    have hlt : ¬ d < i := by omega
    simp [subst, hne, hlt]
  | cn x => rfl
  | pi a b ha hb =>
    simp only [subst]
    rw [ha n d h.1 hd, hb (n+1) (d+1) h.2 (by omega)]
  | lam a b ha hb =>
    simp only [subst]
    rw [ha n d h.1 hd, hb (n+1) (d+1) h.2 (by omega)]
  | app f x hf hx => simp only [subst, hf n d h.1 hd, hx n d h.2 hd]

-- A decidable sublanguage with no dependent codomains or conversion search.
-- This is a genuinely executable restricted type inference algorithm, distinct
-- from the declarative dependent typing relation above.
inductive SimpleTy where
  | nat
  | arr (dom cod : SimpleTy)
  deriving DecidableEq, Repr

inductive SimpleTerm where
  | var (i : Nat)
  | zero
  | succ
  | lam (dom : SimpleTy) (body : SimpleTerm)
  | app (f x : SimpleTerm)
  deriving DecidableEq, Repr

def embedTy : SimpleTy → Term
  | .nat => natT
  | .arr a b => .pi (embedTy a) (embedTy b)

def embedTerm : SimpleTerm → Term
  | .var i => .var i
  | .zero => zeroT
  | .succ => succT
  | .lam a b => .lam (embedTy a) (embedTerm b)
  | .app f x => .app (embedTerm f) (embedTerm x)

def simpleLookup : List SimpleTy → Nat → Option SimpleTy
  | [], _ => none
  | a::_, 0 => some a
  | _::g, i+1 => simpleLookup g i

def simpleInfer (g : List SimpleTy) : SimpleTerm → Option SimpleTy
  | .var i => simpleLookup g i
  | .zero => some .nat
  | .succ => some (.arr .nat .nat)
  | .lam dom body => (simpleInfer (dom::g) body).map (SimpleTy.arr dom)
  | .app f x =>
    match simpleInfer g f, simpleInfer g x with
    | some (.arr a b), some c => if a = c then some b else none
    | _, _ => none

theorem simpleType_closed (t : SimpleTy) : Scoped 0 (embedTy t) := by
  induction t with
  | nat => trivial
  | arr a b ha hb => exact ⟨ha, scope_mono (embedTy b) 0 1 hb (by omega)⟩

theorem simpleType_sort (t : SimpleTy) (e : Env) (g : Ctx) : HasType e g (embedTy t) (.sort 1) := by
  induction t generalizing g with
  | nat => exact HasType.cn g .nat (.sort 1) rfl
  | arr a b ha hb =>
    exact HasType.pi (u := 1) (v := 1) (ha g) (hb (embedTy a :: g))

theorem simpleLookup_embed (g : List SimpleTy) (i : Nat) (a : SimpleTy)
    (h : simpleLookup g i = some a) : ctxLookup (g.map embedTy) i = some (embedTy a) := by
  induction g generalizing i with
  | nil => simp [simpleLookup] at h
  | cons b g ih =>
    cases i with
    | zero =>
      simp [simpleLookup] at h
      subst a
      rfl
    | succ i => exact ih i h

theorem simpleInfer_sound (t : SimpleTerm) (g : List SimpleTy) (a : SimpleTy)
    (h : simpleInfer g t = some a) : HasType [] (g.map embedTy) (embedTerm t) (embedTy a) := by
  induction t generalizing g a with
  | var i =>
    have hh := HasType.var (e := []) (g.map embedTy) i (embedTy a) (simpleLookup_embed g i a h)
    rw [lift_above_scope (embedTy a) 0 (i+1) 0 (simpleType_closed a) (by omega)] at hh
    exact hh
  | zero =>
    simp [simpleInfer] at h
    subst a
    exact HasType.cn (g.map embedTy) .zero natT rfl
  | succ =>
    simp [simpleInfer] at h
    subst a
    exact HasType.cn (g.map embedTy) .succ (.pi natT natT) rfl
  | lam dom body ih =>
    cases hb : simpleInfer (dom::g) body with
    | none => simp [simpleInfer, hb] at h
    | some cod =>
      simp [simpleInfer, hb] at h
      subst a
      exact HasType.lam (u := 1) (simpleType_sort dom [] (g.map embedTy)) (ih (dom::g) cod hb)
  | app f x ihf ihx =>
    cases hf : simpleInfer g f with
    | none => simp [simpleInfer, hf] at h
    | some ft =>
      cases ft with
      | nat => simp [simpleInfer, hf] at h
      | arr dom cod =>
        cases hx : simpleInfer g x with
        | none => simp [simpleInfer, hf, hx] at h
        | some xt =>
          by_cases he : dom = xt
          · subst xt
            simp [simpleInfer, hf, hx] at h
            subst a
            have hh : HasType [] (g.map embedTy) (.app (embedTerm f) (embedTerm x))
                (subst (embedTerm x) 0 (embedTy cod)) :=
              HasType.app (ihf g (.arr dom cod) hf) (ihx g dom hx)
            rw [subst_above_scope (embedTy cod) (embedTerm x) 0 0 (simpleType_closed cod) (by omega)] at hh
            exact hh
          · simp [simpleInfer, hf, hx, he] at h

def simpleCheck (t : SimpleTerm) (a : SimpleTy) : Bool := decide (simpleInfer [] t = some a)

theorem simpleAdmission_sound (name : String) (t : SimpleTerm) (a : SimpleTy)
    (h : simpleCheck t a = true) : Admissible [] name ⟨.defn, embedTy a, embedTerm t⟩ := by
  have hi : simpleInfer [] t = some a := by simpa [simpleCheck] using h
  have hv : HasType [] [] (embedTerm t) (embedTy a) := simpleInfer_sound t [] a hi
  exact ⟨rfl, simpleType_closed a, typing_term_scope [] [] _ _ hv,
    ⟨1, simpleType_sort a [] [], by intro bad; cases bad⟩, hv⟩

end SeedLeanFormal

#print axioms SeedLeanFormal.scoped_reflect
#print axioms SeedLeanFormal.scope_mono
#print axioms SeedLeanFormal.lift_zero
#print axioms SeedLeanFormal.lift_scope
#print axioms SeedLeanFormal.lift_above_scope
#print axioms SeedLeanFormal.subst_scope
#print axioms SeedLeanFormal.beta_scope
#print axioms SeedLeanFormal.recType_scope
#print axioms SeedLeanFormal.piLevel_prop
#print axioms SeedLeanFormal.piLevel_type
#print axioms SeedLeanFormal.iota_zero_scope
#print axioms SeedLeanFormal.iota_succ_scope
#print axioms SeedLeanFormal.admission_has_type
#print axioms SeedLeanFormal.checked_env_scope
#print axioms SeedLeanFormal.preflight_sound
#print axioms SeedLeanFormal.identity_typing
#print axioms SeedLeanFormal.ctxLookup_bound
#print axioms SeedLeanFormal.typing_term_scope
#print axioms SeedLeanFormal.untyped_conversion_counterexample
#print axioms SeedLeanFormal.identity_statement_typing
#print axioms SeedLeanFormal.identity_admissible
#print axioms SeedLeanFormal.subst_above_scope
#print axioms SeedLeanFormal.simpleType_closed
#print axioms SeedLeanFormal.simpleType_sort
#print axioms SeedLeanFormal.simpleLookup_embed
#print axioms SeedLeanFormal.simpleInfer_sound
#print axioms SeedLeanFormal.simpleAdmission_sound
#eval IO.println "SEEDLEAN07_FORMAL_SPEC_COMPLETE"
