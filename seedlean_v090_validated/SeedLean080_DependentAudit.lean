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

namespace SeedLeanFormal
open Term
set_option maxHeartbeats 4000000
-- Generated concrete model correspondence fixtures.
def fixtureDecl0 : Decl := ⟨.defn, (.sort 0), (.pi (.sort 0) (.var 0))⟩
example : preflight [] "False" fixtureDecl0 = true := by decide
def fixtureDecl1 : Decl := ⟨.defn, (.pi (.sort 0) (.pi (.sort 0) (.sort 0))), (.lam (.sort 0) (.lam (.sort 0) (.pi (.sort 0) (.pi (.pi (.var 2) (.pi (.var 2) (.var 2))) (.var 1)))))⟩
example : preflight ["False"] "And" fixtureDecl1 = true := by decide
def fixtureDecl2 : Decl := ⟨.defn, (.pi (.sort 0) (.pi (.sort 0) (.sort 0))), (.lam (.sort 0) (.lam (.sort 0) (.pi (.sort 0) (.pi (.pi (.var 2) (.var 1)) (.pi (.pi (.var 2) (.var 2)) (.var 2))))))⟩
example : preflight ["False", "And"] "Or" fixtureDecl2 = true := by decide
def fixtureDecl3 : Decl := ⟨.defn, (.pi (.sort 1) (.pi (.var 0) (.pi (.var 1) (.sort 0)))), (.lam (.sort 1) (.lam (.var 0) (.lam (.var 1) (.pi (.pi (.var 2) (.sort 0)) (.pi (.app (.var 0) (.var 2)) (.app (.var 1) (.var 2)))))))⟩
example : preflight ["False", "And", "Or"] "Eq" fixtureDecl3 = true := by decide
def fixtureDecl4 : Decl := ⟨.defn, (.pi (.sort 1) (.pi (.var 0) (.var 1))), (.lam (.sort 1) (.lam (.var 0) (.var 0)))⟩
example : preflight ["False", "And", "Or", "Eq"] "id" fixtureDecl4 = true := by decide
def fixtureDecl5 : Decl := ⟨.thm, (.pi (.sort 0) (.pi (.var 0) (.var 1))), (.lam (.sort 0) (.lam (.var 0) (.var 0)))⟩
example : preflight ["False", "And", "Or", "Eq", "id"] "identity" fixtureDecl5 = true := by decide
def fixtureDecl6 : Decl := ⟨.thm, (.pi (.sort 0) (.pi (.sort 0) (.pi (.pi (.var 1) (.var 1)) (.pi (.var 2) (.var 2))))), (.lam (.sort 0) (.lam (.sort 0) (.lam (.pi (.var 1) (.var 1)) (.lam (.var 2) (.app (.var 1) (.var 0))))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity"] "modus_ponens" fixtureDecl6 = true := by decide
def fixtureDecl7 : Decl := ⟨.thm, (.pi (.sort 0) (.pi (.sort 0) (.pi (.var 1) (.pi (.var 1) (.app (.app (.cn (.user "And")) (.var 3)) (.var 2)))))), (.lam (.sort 0) (.lam (.sort 0) (.lam (.var 1) (.lam (.var 1) (.lam (.sort 0) (.lam (.pi (.var 4) (.pi (.var 4) (.var 2))) (.app (.app (.var 0) (.var 3)) (.var 2))))))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens"] "and_intro" fixtureDecl7 = true := by decide
def fixtureDecl8 : Decl := ⟨.thm, (.pi (.sort 0) (.pi (.sort 0) (.pi (.app (.app (.cn (.user "And")) (.var 1)) (.var 0)) (.var 2)))), (.lam (.sort 0) (.lam (.sort 0) (.lam (.app (.app (.cn (.user "And")) (.var 1)) (.var 0)) (.app (.app (.var 0) (.var 2)) (.lam (.var 2) (.lam (.var 2) (.var 1)))))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro"] "and_left" fixtureDecl8 = true := by decide
def fixtureDecl9 : Decl := ⟨.thm, (.pi (.sort 0) (.pi (.sort 0) (.pi (.app (.app (.cn (.user "And")) (.var 1)) (.var 0)) (.var 1)))), (.lam (.sort 0) (.lam (.sort 0) (.lam (.app (.app (.cn (.user "And")) (.var 1)) (.var 0)) (.app (.app (.var 0) (.var 1)) (.lam (.var 2) (.lam (.var 2) (.var 0)))))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left"] "and_right" fixtureDecl9 = true := by decide
def fixtureDecl10 : Decl := ⟨.thm, (.pi (.sort 0) (.pi (.sort 0) (.pi (.app (.app (.cn (.user "And")) (.var 1)) (.var 0)) (.app (.app (.cn (.user "And")) (.var 1)) (.var 2))))), (.lam (.sort 0) (.lam (.sort 0) (.lam (.app (.app (.cn (.user "And")) (.var 1)) (.var 0)) (.app (.app (.app (.app (.cn (.user "and_intro")) (.var 1)) (.var 2)) (.app (.app (.app (.cn (.user "and_right")) (.var 2)) (.var 1)) (.var 0))) (.app (.app (.app (.cn (.user "and_left")) (.var 2)) (.var 1)) (.var 0))))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right"] "and_swap" fixtureDecl10 = true := by decide
def fixtureDecl11 : Decl := ⟨.thm, (.pi (.sort 0) (.pi (.sort 0) (.pi (.var 1) (.app (.app (.cn (.user "Or")) (.var 2)) (.var 1))))), (.lam (.sort 0) (.lam (.sort 0) (.lam (.var 1) (.lam (.sort 0) (.lam (.pi (.var 3) (.var 1)) (.lam (.pi (.var 3) (.var 2)) (.app (.var 1) (.var 3))))))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap"] "or_left" fixtureDecl11 = true := by decide
def fixtureDecl12 : Decl := ⟨.thm, (.pi (.sort 0) (.pi (.cn (.user "False")) (.var 1))), (.lam (.sort 0) (.lam (.cn (.user "False")) (.app (.var 0) (.var 1))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left"] "ex_falso" fixtureDecl12 = true := by decide
def fixtureDecl13 : Decl := ⟨.thm, (.pi (.sort 1) (.pi (.var 0) (.app (.app (.app (.cn (.user "Eq")) (.var 1)) (.var 0)) (.var 0)))), (.lam (.sort 1) (.lam (.var 0) (.lam (.pi (.var 1) (.sort 0)) (.lam (.app (.var 0) (.var 1)) (.var 0)))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso"] "eq_refl" fixtureDecl13 = true := by decide
def fixtureDecl14 : Decl := ⟨.thm, (.pi (.sort 1) (.pi (.var 0) (.pi (.var 1) (.pi (.app (.app (.app (.cn (.user "Eq")) (.var 2)) (.var 1)) (.var 0)) (.app (.app (.app (.cn (.user "Eq")) (.var 3)) (.var 1)) (.var 2)))))), (.lam (.sort 1) (.lam (.var 0) (.lam (.var 1) (.lam (.app (.app (.app (.cn (.user "Eq")) (.var 2)) (.var 1)) (.var 0)) (.app (.app (.var 0) (.lam (.var 3) (.app (.app (.app (.cn (.user "Eq")) (.var 4)) (.var 0)) (.var 3)))) (.app (.app (.cn (.user "eq_refl")) (.var 3)) (.var 2)))))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl"] "eq_symm" fixtureDecl14 = true := by decide
def fixtureDecl15 : Decl := ⟨.thm, (.pi (.sort 1) (.pi (.var 0) (.pi (.var 1) (.pi (.var 2) (.pi (.app (.app (.app (.cn (.user "Eq")) (.var 3)) (.var 2)) (.var 1)) (.pi (.app (.app (.app (.cn (.user "Eq")) (.var 4)) (.var 2)) (.var 1)) (.app (.app (.app (.cn (.user "Eq")) (.var 5)) (.var 4)) (.var 2)))))))), (.lam (.sort 1) (.lam (.var 0) (.lam (.var 1) (.lam (.var 2) (.lam (.app (.app (.app (.cn (.user "Eq")) (.var 3)) (.var 2)) (.var 1)) (.lam (.app (.app (.app (.cn (.user "Eq")) (.var 4)) (.var 2)) (.var 1)) (.app (.app (.var 0) (.lam (.var 5) (.app (.app (.app (.cn (.user "Eq")) (.var 6)) (.var 5)) (.var 0)))) (.var 1))))))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm"] "eq_trans" fixtureDecl15 = true := by decide
def fixtureDecl16 : Decl := ⟨.thm, (.pi (.sort 1) (.pi (.var 0) (.app (.app (.app (.cn (.user "Eq")) (.var 1)) (.app (.app (.cn (.user "id")) (.var 1)) (.var 0))) (.var 0)))), (.lam (.sort 1) (.lam (.var 0) (.app (.app (.cn (.user "eq_refl")) (.var 1)) (.var 0))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans"] "id_eq" fixtureDecl16 = true := by decide
def fixtureDecl17 : Decl := ⟨.defn, (.cn .nat), (.app (.cn .succ) (.cn .zero))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq"] "one" fixtureDecl17 = true := by decide
def fixtureDecl18 : Decl := ⟨.defn, (.cn .nat), (.app (.cn .succ) (.cn (.user "one")))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one"] "two" fixtureDecl18 = true := by decide
def fixtureDecl19 : Decl := ⟨.defn, (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))), (.lam (.cn .nat) (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 1)) (.lam (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.cn .nat) (.lam (.cn .nat) (.app (.cn .succ) (.var 0))))) (.var 0))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two"] "add" fixtureDecl19 = true := by decide
def fixtureDecl20 : Decl := ⟨.defn, (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))), (.lam (.cn .nat) (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 1)) (.lam (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.cn .nat) (.lam (.cn .nat) (.app (.app (.cn (.user "add")) (.var 0)) (.var 3))))) (.var 0))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add"] "mul" fixtureDecl20 = true := by decide
def fixtureDecl21 : Decl := ⟨.defn, (.pi (.cn .nat) (.cn .nat)), (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 1)) (.lam (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1)))) (.var 0)))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul"] "pred" fixtureDecl21 = true := by decide
def fixtureDecl22 : Decl := ⟨.defn, (.pi (.cn .nat) (.sort 0)), (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 1)) (.lam (.cn .nat) (.sort 0))) (.pi (.sort 0) (.pi (.var 0) (.var 1)))) (.lam (.cn .nat) (.lam (.sort 0) (.cn (.user "False"))))) (.var 0)))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred"] "IsZero" fixtureDecl22 = true := by decide
def fixtureDecl23 : Decl := ⟨.thm, (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.var 1)) (.var 0)) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.var 3) (.var 2))) (.app (.var 3) (.var 1))))))), (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.var 1)) (.var 0)) (.app (.app (.var 0) (.lam (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.var 4) (.var 3))) (.app (.var 4) (.var 0))))) (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.app (.var 3) (.var 2))))))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero"] "nat_congr" fixtureDecl23 = true := by decide
def fixtureDecl24 : Decl := ⟨.thm, (.pi (.cn .nat) (.pi (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.cn .zero)) (.app (.cn .succ) (.var 0))) (.cn (.user "False")))), (.lam (.cn .nat) (.lam (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.cn .zero)) (.app (.cn .succ) (.var 0))) (.app (.app (.var 0) (.cn (.user "IsZero"))) (.lam (.sort 0) (.lam (.var 0) (.var 0))))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr"] "zero_ne_succ" fixtureDecl24 = true := by decide
def fixtureDecl25 : Decl := ⟨.thm, (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.cn .succ) (.var 1))) (.app (.cn .succ) (.var 0))) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.var 2)) (.var 1))))), (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.cn .succ) (.var 1))) (.app (.cn .succ) (.var 0))) (.app (.app (.app (.app (.cn (.user "nat_congr")) (.cn (.user "pred"))) (.app (.cn .succ) (.var 2))) (.app (.cn .succ) (.var 1))) (.var 0)))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ"] "succ_injective" fixtureDecl25 = true := by decide
def fixtureDecl26 : Decl := ⟨.thm, (.pi (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.var 0)) (.cn .zero))) (.var 0))), (.lam (.cn .nat) (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.var 0)))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective"] "add_zero" fixtureDecl26 = true := by decide
def fixtureDecl27 : Decl := ⟨.thm, (.pi (.cn .nat) (.pi (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.var 1)) (.app (.cn .succ) (.var 0)))) (.app (.cn .succ) (.app (.app (.cn (.user "add")) (.var 1)) (.var 0)))))), (.lam (.cn .nat) (.lam (.cn .nat) (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.app (.cn .succ) (.app (.app (.cn (.user "add")) (.var 1)) (.var 0))))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero"] "add_succ" fixtureDecl27 = true := by decide
def fixtureDecl28 : Decl := ⟨.thm, (.pi (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.cn .zero)) (.var 0))) (.var 0))), (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 0)) (.lam (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.cn .zero)) (.var 0))) (.var 0)))) (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.lam (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.cn .zero)) (.var 0))) (.var 0)) (.app (.app (.app (.app (.cn (.user "nat_congr")) (.cn .succ)) (.app (.app (.cn (.user "add")) (.cn .zero)) (.var 1))) (.var 1)) (.var 0))))) (.var 0)))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ"] "zero_add" fixtureDecl28 = true := by decide
def fixtureDecl29 : Decl := ⟨.thm, (.pi (.cn .nat) (.pi (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.app (.cn .succ) (.var 1))) (.var 0))) (.app (.cn .succ) (.app (.app (.cn (.user "add")) (.var 1)) (.var 0)))))), (.lam (.cn .nat) (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 0)) (.lam (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.app (.cn .succ) (.var 2))) (.var 0))) (.app (.cn .succ) (.app (.app (.cn (.user "add")) (.var 2)) (.var 0)))))) (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.app (.cn .succ) (.var 1)))) (.lam (.cn .nat) (.lam (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.app (.cn .succ) (.var 2))) (.var 0))) (.app (.cn .succ) (.app (.app (.cn (.user "add")) (.var 2)) (.var 0)))) (.app (.app (.app (.app (.cn (.user "nat_congr")) (.cn .succ)) (.app (.app (.cn (.user "add")) (.app (.cn .succ) (.var 3))) (.var 1))) (.app (.cn .succ) (.app (.app (.cn (.user "add")) (.var 3)) (.var 1)))) (.var 0))))) (.var 0))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add"] "succ_add" fixtureDecl29 = true := by decide
def fixtureDecl30 : Decl := ⟨.thm, (.pi (.cn .nat) (.pi (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.var 1)) (.var 0))) (.app (.app (.cn (.user "add")) (.var 0)) (.var 1))))), (.lam (.cn .nat) (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 0)) (.lam (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.var 2)) (.var 0))) (.app (.app (.cn (.user "add")) (.var 0)) (.var 2))))) (.app (.app (.app (.app (.cn (.user "eq_symm")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.cn .zero)) (.var 1))) (.var 1)) (.app (.cn (.user "zero_add")) (.var 1)))) (.lam (.cn .nat) (.lam (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.var 2)) (.var 0))) (.app (.app (.cn (.user "add")) (.var 0)) (.var 2))) (.app (.app (.app (.app (.app (.app (.cn (.user "eq_trans")) (.cn .nat)) (.app (.cn .succ) (.app (.app (.cn (.user "add")) (.var 3)) (.var 1)))) (.app (.cn .succ) (.app (.app (.cn (.user "add")) (.var 1)) (.var 3)))) (.app (.app (.cn (.user "add")) (.app (.cn .succ) (.var 1))) (.var 3))) (.app (.app (.app (.app (.cn (.user "nat_congr")) (.cn .succ)) (.app (.app (.cn (.user "add")) (.var 3)) (.var 1))) (.app (.app (.cn (.user "add")) (.var 1)) (.var 3))) (.var 0))) (.app (.app (.app (.app (.cn (.user "eq_symm")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.app (.cn .succ) (.var 1))) (.var 3))) (.app (.cn .succ) (.app (.app (.cn (.user "add")) (.var 1)) (.var 3)))) (.app (.app (.cn (.user "succ_add")) (.var 1)) (.var 3))))))) (.var 0))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add"] "add_comm" fixtureDecl30 = true := by decide
def fixtureDecl31 : Decl := ⟨.thm, (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.app (.app (.cn (.user "add")) (.var 2)) (.var 1))) (.var 0))) (.app (.app (.cn (.user "add")) (.var 2)) (.app (.app (.cn (.user "add")) (.var 1)) (.var 0))))))), (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 0)) (.lam (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.app (.app (.cn (.user "add")) (.var 3)) (.var 2))) (.var 0))) (.app (.app (.cn (.user "add")) (.var 3)) (.app (.app (.cn (.user "add")) (.var 2)) (.var 0)))))) (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.var 2)) (.var 1)))) (.lam (.cn .nat) (.lam (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.app (.app (.cn (.user "add")) (.var 3)) (.var 2))) (.var 0))) (.app (.app (.cn (.user "add")) (.var 3)) (.app (.app (.cn (.user "add")) (.var 2)) (.var 0)))) (.app (.app (.app (.app (.cn (.user "nat_congr")) (.cn .succ)) (.app (.app (.cn (.user "add")) (.app (.app (.cn (.user "add")) (.var 4)) (.var 3))) (.var 1))) (.app (.app (.cn (.user "add")) (.var 4)) (.app (.app (.cn (.user "add")) (.var 3)) (.var 1)))) (.var 0))))) (.var 0)))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm"] "add_assoc" fixtureDecl31 = true := by decide
def fixtureDecl32 : Decl := ⟨.thm, (.pi (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "mul")) (.var 0)) (.cn .zero))) (.cn .zero))), (.lam (.cn .nat) (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.cn .zero)))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm", "add_assoc"] "mul_zero" fixtureDecl32 = true := by decide
def fixtureDecl33 : Decl := ⟨.thm, (.pi (.cn .nat) (.pi (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "mul")) (.var 1)) (.app (.cn .succ) (.var 0)))) (.app (.app (.cn (.user "add")) (.app (.app (.cn (.user "mul")) (.var 1)) (.var 0))) (.var 1))))), (.lam (.cn .nat) (.lam (.cn .nat) (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.app (.app (.cn (.user "mul")) (.var 1)) (.var 0))) (.var 1)))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm", "add_assoc", "mul_zero"] "mul_succ" fixtureDecl33 = true := by decide
def fixtureDecl34 : Decl := ⟨.thm, (.pi (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "mul")) (.cn .zero)) (.var 0))) (.cn .zero))), (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 0)) (.lam (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "mul")) (.cn .zero)) (.var 0))) (.cn .zero)))) (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.lam (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "mul")) (.cn .zero)) (.var 0))) (.cn .zero)) (.var 0)))) (.var 0)))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm", "add_assoc", "mul_zero", "mul_succ"] "zero_mul" fixtureDecl34 = true := by decide
def fixtureDecl35 : Decl := ⟨.thm, (.pi (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "mul")) (.var 0)) (.cn (.user "one")))) (.var 0))), (.lam (.cn .nat) (.app (.cn (.user "zero_add")) (.var 0)))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm", "add_assoc", "mul_zero", "mul_succ", "zero_mul"] "mul_one" fixtureDecl35 = true := by decide
def fixtureDecl36 : Decl := ⟨.thm, (.pi (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "mul")) (.cn (.user "one"))) (.var 0))) (.var 0))), (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 0)) (.lam (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "mul")) (.cn (.user "one"))) (.var 0))) (.var 0)))) (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.lam (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "mul")) (.cn (.user "one"))) (.var 0))) (.var 0)) (.app (.app (.app (.app (.cn (.user "nat_congr")) (.cn .succ)) (.app (.app (.cn (.user "mul")) (.cn (.user "one"))) (.var 1))) (.var 1)) (.var 0))))) (.var 0)))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm", "add_assoc", "mul_zero", "mul_succ", "zero_mul", "mul_one"] "one_mul" fixtureDecl36 = true := by decide
def fixtureDecl37 : Decl := ⟨.thm, (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "add")) (.cn (.user "two"))) (.cn (.user "two")))) (.app (.cn .succ) (.app (.cn .succ) (.app (.cn .succ) (.app (.cn .succ) (.cn .zero)))))), (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.app (.cn .succ) (.app (.cn .succ) (.app (.cn .succ) (.app (.cn .succ) (.cn .zero))))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm", "add_assoc", "mul_zero", "mul_succ", "zero_mul", "mul_one", "one_mul"] "two_plus_two" fixtureDecl37 = true := by decide
def fixtureDecl38 : Decl := ⟨.thm, (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "mul")) (.cn (.user "two"))) (.cn (.user "two")))) (.app (.cn .succ) (.app (.cn .succ) (.app (.cn .succ) (.app (.cn .succ) (.cn .zero)))))), (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.app (.cn .succ) (.app (.cn .succ) (.app (.cn .succ) (.app (.cn .succ) (.cn .zero))))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm", "add_assoc", "mul_zero", "mul_succ", "zero_mul", "mul_one", "one_mul", "two_plus_two"] "two_times_two" fixtureDecl38 = true := by decide
def fixtureDecl39 : Decl := ⟨.defn, (.pi (.cn .nat) (.cn .nat)), (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 1)) (.lam (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.cn .nat) (.lam (.cn .nat) (.app (.cn .succ) (.var 0))))) (.var 0)))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm", "add_assoc", "mul_zero", "mul_succ", "zero_mul", "mul_one", "one_mul", "two_plus_two", "two_times_two"] "dependent_identity" fixtureDecl39 = true := by decide
def fixtureDecl40 : Decl := ⟨.thm, (.pi (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.cn (.user "dependent_identity")) (.var 0))) (.var 0))), (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 0)) (.lam (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.cn (.user "dependent_identity")) (.var 0))) (.var 0)))) (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.lam (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.cn (.user "dependent_identity")) (.var 0))) (.var 0)) (.app (.app (.app (.app (.cn (.user "nat_congr")) (.cn .succ)) (.app (.cn (.user "dependent_identity")) (.var 1))) (.var 1)) (.var 0))))) (.var 0)))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm", "add_assoc", "mul_zero", "mul_succ", "zero_mul", "mul_one", "one_mul", "two_plus_two", "two_times_two", "dependent_identity"] "dependent_identity_correct" fixtureDecl40 = true := by decide
def fixtureDecl41 : Decl := ⟨.defn, (.pi (.cn .nat) (.sort 1)), (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 2)) (.lam (.cn .nat) (.sort 1))) (.cn .nat)) (.lam (.cn .nat) (.lam (.sort 1) (.pi (.cn .nat) (.cn .nat))))) (.var 0)))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm", "add_assoc", "mul_zero", "mul_succ", "zero_mul", "mul_one", "one_mul", "two_plus_two", "two_times_two", "dependent_identity", "dependent_identity_correct"] "NatFamily" fixtureDecl41 = true := by decide
def fixtureDecl42 : Decl := ⟨.defn, (.pi (.cn .nat) (.app (.cn (.user "NatFamily")) (.var 0))), (.lam (.cn .nat) (.app (.app (.app (.app (.cn (.natRec 1)) (.cn (.user "NatFamily"))) (.cn .zero)) (.lam (.cn .nat) (.lam (.app (.cn (.user "NatFamily")) (.var 0)) (.lam (.cn .nat) (.var 0))))) (.var 0)))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm", "add_assoc", "mul_zero", "mul_succ", "zero_mul", "mul_one", "one_mul", "two_plus_two", "two_times_two", "dependent_identity", "dependent_identity_correct", "NatFamily"] "family_witness" fixtureDecl42 = true := by decide
def fixtureDecl43 : Decl := ⟨.thm, (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.cn (.user "family_witness")) (.cn .zero))) (.cn .zero)), (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.cn .zero))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm", "add_assoc", "mul_zero", "mul_succ", "zero_mul", "mul_one", "one_mul", "two_plus_two", "two_times_two", "dependent_identity", "dependent_identity_correct", "NatFamily", "family_witness"] "family_zero" fixtureDecl43 = true := by decide
def fixtureDecl44 : Decl := ⟨.thm, (.pi (.cn .nat) (.pi (.cn .nat) (.app (.app (.app (.cn (.user "Eq")) (.cn .nat)) (.app (.app (.cn (.user "family_witness")) (.app (.cn .succ) (.var 1))) (.var 0))) (.var 0)))), (.lam (.cn .nat) (.lam (.cn .nat) (.app (.app (.cn (.user "eq_refl")) (.cn .nat)) (.var 0))))⟩
example : preflight ["False", "And", "Or", "Eq", "id", "identity", "modus_ponens", "and_intro", "and_left", "and_right", "and_swap", "or_left", "ex_falso", "eq_refl", "eq_symm", "eq_trans", "id_eq", "one", "two", "add", "mul", "pred", "IsZero", "nat_congr", "zero_ne_succ", "succ_injective", "add_zero", "add_succ", "zero_add", "succ_add", "add_comm", "add_assoc", "mul_zero", "mul_succ", "zero_mul", "mul_one", "one_mul", "two_plus_two", "two_times_two", "dependent_identity", "dependent_identity_correct", "NatFamily", "family_witness", "family_zero"] "family_succ" fixtureDecl44 = true := by decide
example : lift 4 2 (.pi (.pi (.app (.app (.app (.cn .nat) (.var 3)) (.lam (.sort 1) (.cn .zero))) (.lam (.var 3) (.app (.sort 1) (.sort 1)))) (.app (.app (.app (.cn .zero) (.var 4)) (.app (.sort 2) (.sort 0))) (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.var 5))))) (.pi (.app (.lam (.app (.cn .nat) (.var 0)) (.cn .zero)) (.lam (.lam (.cn .zero) (.var 5)) (.pi (.cn .nat) (.cn .nat)))) (.app (.pi (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.sort 1) (.cn .zero)) (.pi (.sort 2) (.sort 2)))))) = (.pi (.pi (.app (.app (.app (.cn .nat) (.var 7)) (.lam (.sort 1) (.cn .zero))) (.lam (.var 7) (.app (.sort 1) (.sort 1)))) (.app (.app (.app (.cn .zero) (.var 8)) (.app (.sort 2) (.sort 0))) (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.var 9))))) (.pi (.app (.lam (.app (.cn .nat) (.var 0)) (.cn .zero)) (.lam (.lam (.cn .zero) (.var 9)) (.pi (.cn .nat) (.cn .nat)))) (.app (.pi (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.sort 1) (.cn .zero)) (.pi (.sort 2) (.sort 2)))))) := by decide
example : subst (.lam (.lam (.cn .zero) (.app (.cn .nat) (.app (.cn .nat) (.sort 1)))) (.app (.cn .zero) (.app (.var 0) (.cn .zero)))) 1 (.pi (.pi (.app (.app (.app (.cn .nat) (.var 3)) (.lam (.sort 1) (.cn .zero))) (.lam (.var 3) (.app (.sort 1) (.sort 1)))) (.app (.app (.app (.cn .zero) (.var 4)) (.app (.sort 2) (.sort 0))) (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.var 5))))) (.pi (.app (.lam (.app (.cn .nat) (.var 0)) (.cn .zero)) (.lam (.lam (.cn .zero) (.var 5)) (.pi (.cn .nat) (.cn .nat)))) (.app (.pi (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.sort 1) (.cn .zero)) (.pi (.sort 2) (.sort 2)))))) = (.pi (.pi (.app (.app (.app (.cn .nat) (.var 2)) (.lam (.sort 1) (.cn .zero))) (.lam (.var 2) (.app (.sort 1) (.sort 1)))) (.app (.app (.app (.cn .zero) (.var 3)) (.app (.sort 2) (.sort 0))) (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.var 4))))) (.pi (.app (.lam (.app (.cn .nat) (.var 0)) (.cn .zero)) (.lam (.lam (.cn .zero) (.var 4)) (.pi (.cn .nat) (.cn .nat)))) (.app (.pi (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.sort 1) (.cn .zero)) (.pi (.sort 2) (.sort 2)))))) := by decide
example : lift 0 0 (.sort 1) = (.sort 1) := by decide
example : subst (.app (.app (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.var 0)))) (.cn .nat)) 1 (.sort 1) = (.sort 1) := by decide
example : lift 1 1 (.lam (.lam (.lam (.lam (.sort 0) (.var 0)) (.pi (.lam (.var 1) (.var 0)) (.app (.var 0) (.var 2)))) (.pi (.pi (.cn .zero) (.sort 2)) (.pi (.pi (.cn .nat) (.sort 2)) (.cn .nat)))) (.lam (.app (.lam (.lam (.cn .zero) (.sort 0)) (.cn .nat)) (.pi (.lam (.cn .zero) (.var 5)) (.lam (.var 4) (.cn .nat)))) (.app (.lam (.pi (.sort 0) (.var 3)) (.pi (.var 4) (.sort 0))) (.pi (.cn .nat) (.pi (.var 1) (.cn .nat)))))) = (.lam (.lam (.lam (.lam (.sort 0) (.var 0)) (.pi (.lam (.var 1) (.var 0)) (.app (.var 0) (.var 2)))) (.pi (.pi (.cn .zero) (.sort 2)) (.pi (.pi (.cn .nat) (.sort 2)) (.cn .nat)))) (.lam (.app (.lam (.lam (.cn .zero) (.sort 0)) (.cn .nat)) (.pi (.lam (.cn .zero) (.var 6)) (.lam (.var 5) (.cn .nat)))) (.app (.lam (.pi (.sort 0) (.var 3)) (.pi (.var 5) (.sort 0))) (.pi (.cn .nat) (.pi (.var 1) (.cn .nat)))))) := by decide
example : subst (.app (.pi (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.sort 1))) (.lam (.app (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.cn .zero)))) (.lam (.pi (.pi (.cn .zero) (.sort 0)) (.app (.cn .nat) (.sort 0))) (.lam (.pi (.cn .zero) (.sort 2)) (.var 1)))) 3 (.lam (.lam (.lam (.lam (.sort 0) (.var 0)) (.pi (.lam (.var 1) (.var 0)) (.app (.var 0) (.var 2)))) (.pi (.pi (.cn .zero) (.sort 2)) (.pi (.pi (.cn .nat) (.sort 2)) (.cn .nat)))) (.lam (.app (.lam (.lam (.cn .zero) (.sort 0)) (.cn .nat)) (.pi (.lam (.cn .zero) (.var 5)) (.lam (.var 4) (.cn .nat)))) (.app (.lam (.pi (.sort 0) (.var 3)) (.pi (.var 4) (.sort 0))) (.pi (.cn .nat) (.pi (.var 1) (.cn .nat)))))) = (.lam (.lam (.lam (.lam (.sort 0) (.var 0)) (.pi (.lam (.var 1) (.var 0)) (.app (.var 0) (.var 2)))) (.pi (.pi (.cn .zero) (.sort 2)) (.pi (.pi (.cn .nat) (.sort 2)) (.cn .nat)))) (.lam (.app (.lam (.lam (.cn .zero) (.sort 0)) (.cn .nat)) (.pi (.lam (.cn .zero) (.app (.pi (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.sort 1))) (.lam (.app (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.cn .zero)))) (.lam (.pi (.pi (.cn .zero) (.sort 0)) (.app (.cn .nat) (.sort 0))) (.lam (.pi (.cn .zero) (.sort 2)) (.var 1))))) (.lam (.var 4) (.cn .nat)))) (.app (.lam (.pi (.sort 0) (.var 3)) (.pi (.var 4) (.sort 0))) (.pi (.cn .nat) (.pi (.var 1) (.cn .nat)))))) := by decide
example : lift 3 5 (.sort 2) = (.sort 2) := by decide
example : subst (.pi (.app (.app (.pi (.cn .nat) (.var 3)) (.lam (.sort 2) (.cn .zero))) (.lam (.var 5) (.lam (.sort 2) (.cn .nat)))) (.var 3)) 3 (.sort 2) = (.sort 2) := by decide
example : lift 1 3 (.pi (.var 0) (.pi (.pi (.pi (.var 1) (.app (.sort 2) (.cn .nat))) (.app (.pi (.var 1) (.sort 2)) (.app (.cn .zero) (.var 0)))) (.sort 0))) = (.pi (.var 0) (.pi (.pi (.pi (.var 1) (.app (.sort 2) (.cn .nat))) (.app (.pi (.var 1) (.sort 2)) (.app (.cn .zero) (.var 0)))) (.sort 0))) := by decide
example : subst (.sort 0) 3 (.pi (.var 0) (.pi (.pi (.pi (.var 1) (.app (.sort 2) (.cn .nat))) (.app (.pi (.var 1) (.sort 2)) (.app (.cn .zero) (.var 0)))) (.sort 0))) = (.pi (.var 0) (.pi (.pi (.pi (.var 1) (.app (.sort 2) (.cn .nat))) (.app (.pi (.var 1) (.sort 2)) (.app (.cn .zero) (.var 0)))) (.sort 0))) := by decide
example : lift 2 1 (.lam (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.var 6))) (.pi (.lam (.var 1) (.var 6)) (.app (.cn .zero) (.var 2)))) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.lam (.pi (.pi (.app (.var 1) (.cn .nat)) (.app (.var 6) (.cn .zero))) (.app (.pi (.sort 0) (.cn .nat)) (.app (.cn .nat) (.var 7)))) (.pi (.pi (.cn .zero) (.lam (.sort 0) (.var 3))) (.pi (.lam (.cn .nat) (.sort 1)) (.cn .nat))))) = (.lam (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.var 8))) (.pi (.lam (.var 1) (.var 8)) (.app (.cn .zero) (.var 2)))) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.lam (.pi (.pi (.app (.var 1) (.cn .nat)) (.app (.var 8) (.cn .zero))) (.app (.pi (.sort 0) (.cn .nat)) (.app (.cn .nat) (.var 9)))) (.pi (.pi (.cn .zero) (.lam (.sort 0) (.var 3))) (.pi (.lam (.cn .nat) (.sort 1)) (.cn .nat))))) := by decide
example : subst (.lam (.lam (.lam (.lam (.var 0) (.cn .zero)) (.sort 1)) (.app (.cn .zero) (.var 0))) (.var 1)) 4 (.lam (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.var 6))) (.pi (.lam (.var 1) (.var 6)) (.app (.cn .zero) (.var 2)))) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.lam (.pi (.pi (.app (.var 1) (.cn .nat)) (.app (.var 6) (.cn .zero))) (.app (.pi (.sort 0) (.cn .nat)) (.app (.cn .nat) (.var 7)))) (.pi (.pi (.cn .zero) (.lam (.sort 0) (.var 3))) (.pi (.lam (.cn .nat) (.sort 1)) (.cn .nat))))) = (.lam (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.lam (.lam (.lam (.lam (.var 6) (.cn .zero)) (.sort 1)) (.app (.cn .zero) (.var 0))) (.var 7)))) (.pi (.lam (.var 1) (.lam (.lam (.lam (.lam (.var 6) (.cn .zero)) (.sort 1)) (.app (.cn .zero) (.var 0))) (.var 7))) (.app (.cn .zero) (.var 2)))) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.lam (.pi (.pi (.app (.var 1) (.cn .nat)) (.app (.lam (.lam (.lam (.lam (.var 6) (.cn .zero)) (.sort 1)) (.app (.cn .zero) (.var 0))) (.var 7)) (.cn .zero))) (.app (.pi (.sort 0) (.cn .nat)) (.app (.cn .nat) (.var 6)))) (.pi (.pi (.cn .zero) (.lam (.sort 0) (.var 3))) (.pi (.lam (.cn .nat) (.sort 1)) (.cn .nat))))) := by decide
example : lift 3 1 (.lam (.cn .nat) (.sort 1)) = (.lam (.cn .nat) (.sort 1)) := by decide
example : subst (.pi (.app (.app (.cn .nat) (.pi (.var 0) (.sort 1))) (.cn .nat)) (.var 1)) 3 (.lam (.cn .nat) (.sort 1)) = (.lam (.cn .nat) (.sort 1)) := by decide
example : lift 3 1 (.lam (.cn .zero) (.pi (.cn .nat) (.app (.pi (.pi (.var 0) (.var 5)) (.lam (.cn .zero) (.sort 1))) (.app (.lam (.cn .zero) (.var 3)) (.lam (.var 6) (.sort 1)))))) = (.lam (.cn .zero) (.pi (.cn .nat) (.app (.pi (.pi (.var 0) (.var 8)) (.lam (.cn .zero) (.sort 1))) (.app (.lam (.cn .zero) (.var 3)) (.lam (.var 9) (.sort 1)))))) := by decide
example : subst (.app (.app (.app (.cn .nat) (.lam (.cn .nat) (.cn .nat))) (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 2))) (.lam (.pi (.pi (.cn .nat) (.cn .zero)) (.pi (.sort 1) (.cn .zero))) (.pi (.app (.var 5) (.var 0)) (.lam (.sort 1) (.cn .nat))))) 0 (.lam (.cn .zero) (.pi (.cn .nat) (.app (.pi (.pi (.var 0) (.var 5)) (.lam (.cn .zero) (.sort 1))) (.app (.lam (.cn .zero) (.var 3)) (.lam (.var 6) (.sort 1)))))) = (.lam (.cn .zero) (.pi (.cn .nat) (.app (.pi (.pi (.var 0) (.var 4)) (.lam (.cn .zero) (.sort 1))) (.app (.lam (.cn .zero) (.app (.app (.app (.cn .nat) (.lam (.cn .nat) (.cn .nat))) (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 2))) (.lam (.pi (.pi (.cn .nat) (.cn .zero)) (.pi (.sort 1) (.cn .zero))) (.pi (.app (.var 8) (.var 0)) (.lam (.sort 1) (.cn .nat)))))) (.lam (.var 5) (.sort 1)))))) := by decide
example : lift 1 3 (.app (.lam (.lam (.var 3) (.app (.pi (.cn .nat) (.cn .nat)) (.pi (.var 4) (.var 0)))) (.app (.app (.cn .nat) (.pi (.cn .nat) (.var 6))) (.pi (.app (.var 0) (.sort 0)) (.pi (.sort 1) (.cn .nat))))) (.pi (.cn .zero) (.cn .nat))) = (.app (.lam (.lam (.var 4) (.app (.pi (.cn .nat) (.cn .nat)) (.pi (.var 5) (.var 0)))) (.app (.app (.cn .nat) (.pi (.cn .nat) (.var 7))) (.pi (.app (.var 0) (.sort 0)) (.pi (.sort 1) (.cn .nat))))) (.pi (.cn .zero) (.cn .nat))) := by decide
example : subst (.lam (.app (.app (.lam (.cn .nat) (.cn .nat)) (.pi (.sort 2) (.var 3))) (.app (.app (.cn .nat) (.var 2)) (.lam (.cn .nat) (.sort 1)))) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.lam (.var 5) (.sort 0))) (.app (.lam (.var 0) (.var 0)) (.cn .zero)))) 4 (.app (.lam (.lam (.var 3) (.app (.pi (.cn .nat) (.cn .nat)) (.pi (.var 4) (.var 0)))) (.app (.app (.cn .nat) (.pi (.cn .nat) (.var 6))) (.pi (.app (.var 0) (.sort 0)) (.pi (.sort 1) (.cn .nat))))) (.pi (.cn .zero) (.cn .nat))) = (.app (.lam (.lam (.var 3) (.app (.pi (.cn .nat) (.cn .nat)) (.pi (.var 4) (.var 0)))) (.app (.app (.cn .nat) (.pi (.cn .nat) (.lam (.app (.app (.lam (.cn .nat) (.cn .nat)) (.pi (.sort 2) (.var 9))) (.app (.app (.cn .nat) (.var 8)) (.lam (.cn .nat) (.sort 1)))) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.lam (.var 11) (.sort 0))) (.app (.lam (.var 0) (.var 0)) (.cn .zero)))))) (.pi (.app (.var 0) (.sort 0)) (.pi (.sort 1) (.cn .nat))))) (.pi (.cn .zero) (.cn .nat))) := by decide
example : lift 4 2 (.lam (.pi (.app (.lam (.pi (.var 5) (.var 3)) (.pi (.cn .zero) (.sort 2))) (.sort 1)) (.sort 2)) (.app (.app (.pi (.app (.cn .zero) (.cn .zero)) (.cn .nat)) (.var 2)) (.pi (.cn .nat) (.pi (.cn .zero) (.app (.cn .zero) (.cn .nat)))))) = (.lam (.pi (.app (.lam (.pi (.var 9) (.var 7)) (.pi (.cn .zero) (.sort 2))) (.sort 1)) (.sort 2)) (.app (.app (.pi (.app (.cn .zero) (.cn .zero)) (.cn .nat)) (.var 2)) (.pi (.cn .nat) (.pi (.cn .zero) (.app (.cn .zero) (.cn .nat)))))) := by decide
example : subst (.pi (.pi (.pi (.pi (.cn .zero) (.cn .nat)) (.lam (.sort 1) (.sort 2))) (.pi (.pi (.sort 2) (.cn .nat)) (.lam (.sort 0) (.sort 0)))) (.app (.pi (.lam (.sort 0) (.cn .nat)) (.cn .nat)) (.pi (.app (.var 1) (.sort 2)) (.lam (.var 0) (.cn .nat))))) 3 (.lam (.pi (.app (.lam (.pi (.var 5) (.var 3)) (.pi (.cn .zero) (.sort 2))) (.sort 1)) (.sort 2)) (.app (.app (.pi (.app (.cn .zero) (.cn .zero)) (.cn .nat)) (.var 2)) (.pi (.cn .nat) (.pi (.cn .zero) (.app (.cn .zero) (.cn .nat)))))) = (.lam (.pi (.app (.lam (.pi (.var 4) (.var 3)) (.pi (.cn .zero) (.sort 2))) (.sort 1)) (.sort 2)) (.app (.app (.pi (.app (.cn .zero) (.cn .zero)) (.cn .nat)) (.var 2)) (.pi (.cn .nat) (.pi (.cn .zero) (.app (.cn .zero) (.cn .nat)))))) := by decide
example : lift 1 1 (.lam (.app (.sort 0) (.pi (.pi (.pi (.sort 2) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.app (.lam (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .zero))))) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat)))) (.lam (.pi (.lam (.cn .zero) (.sort 1)) (.lam (.sort 0) (.var 9))) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.var 5) (.var 2)))))) = (.lam (.app (.sort 0) (.pi (.pi (.pi (.sort 2) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.app (.lam (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .zero))))) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat)))) (.lam (.pi (.lam (.cn .zero) (.sort 1)) (.lam (.sort 0) (.var 10))) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.var 6) (.var 2)))))) := by decide
example : subst (.sort 1) 3 (.lam (.app (.sort 0) (.pi (.pi (.pi (.sort 2) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.app (.lam (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .zero))))) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat)))) (.lam (.pi (.lam (.cn .zero) (.sort 1)) (.lam (.sort 0) (.var 9))) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.var 5) (.var 2)))))) = (.lam (.app (.sort 0) (.pi (.pi (.pi (.sort 2) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.app (.lam (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .zero))))) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat)))) (.lam (.pi (.lam (.cn .zero) (.sort 1)) (.lam (.sort 0) (.var 8))) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.var 5) (.var 2)))))) := by decide
example : lift 2 1 (.app (.sort 1) (.app (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 3) (.cn .zero))) (.app (.lam (.var 2) (.sort 1)) (.lam (.cn .nat) (.cn .zero)))) (.var 2))) = (.app (.sort 1) (.app (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 5) (.cn .zero))) (.app (.lam (.var 4) (.sort 1)) (.lam (.cn .nat) (.cn .zero)))) (.var 4))) := by decide
example : subst (.app (.pi (.lam (.app (.var 0) (.sort 0)) (.app (.sort 1) (.sort 2))) (.pi (.app (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .zero)))) (.lam (.lam (.lam (.cn .zero) (.cn .nat)) (.pi (.var 3) (.cn .zero))) (.sort 0))) 0 (.app (.sort 1) (.app (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 3) (.cn .zero))) (.app (.lam (.var 2) (.sort 1)) (.lam (.cn .nat) (.cn .zero)))) (.var 2))) = (.app (.sort 1) (.app (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 2) (.cn .zero))) (.app (.lam (.var 1) (.sort 1)) (.lam (.cn .nat) (.cn .zero)))) (.var 1))) := by decide
example : lift 4 0 (.app (.app (.var 0) (.sort 0)) (.lam (.pi (.var 1) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.sort 0)))) (.app (.var 2) (.app (.lam (.cn .nat) (.cn .nat)) (.app (.var 2) (.sort 0)))))) = (.app (.app (.var 4) (.sort 0)) (.lam (.pi (.var 5) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.sort 0)))) (.app (.var 6) (.app (.lam (.cn .nat) (.cn .nat)) (.app (.var 6) (.sort 0)))))) := by decide
example : subst (.lam (.lam (.pi (.pi (.cn .nat) (.var 0)) (.var 0)) (.app (.pi (.sort 0) (.sort 1)) (.var 0))) (.app (.cn .zero) (.pi (.app (.sort 2) (.sort 2)) (.cn .zero)))) 2 (.app (.app (.var 0) (.sort 0)) (.lam (.pi (.var 1) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.sort 0)))) (.app (.var 2) (.app (.lam (.cn .nat) (.cn .nat)) (.app (.var 2) (.sort 0)))))) = (.app (.app (.var 0) (.sort 0)) (.lam (.pi (.var 1) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.sort 0)))) (.app (.var 2) (.app (.lam (.cn .nat) (.cn .nat)) (.app (.var 2) (.sort 0)))))) := by decide
example : lift 1 1 (.pi (.pi (.pi (.lam (.cn .zero) (.pi (.sort 1) (.var 1))) (.app (.pi (.cn .nat) (.sort 1)) (.cn .nat))) (.lam (.pi (.lam (.sort 1) (.cn .nat)) (.app (.cn .zero) (.var 2))) (.sort 1))) (.app (.cn .nat) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .nat)))))) = (.pi (.pi (.pi (.lam (.cn .zero) (.pi (.sort 1) (.var 1))) (.app (.pi (.cn .nat) (.sort 1)) (.cn .nat))) (.lam (.pi (.lam (.sort 1) (.cn .nat)) (.app (.cn .zero) (.var 2))) (.sort 1))) (.app (.cn .nat) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .nat)))))) := by decide
example : subst (.sort 2) 3 (.pi (.pi (.pi (.lam (.cn .zero) (.pi (.sort 1) (.var 1))) (.app (.pi (.cn .nat) (.sort 1)) (.cn .nat))) (.lam (.pi (.lam (.sort 1) (.cn .nat)) (.app (.cn .zero) (.var 2))) (.sort 1))) (.app (.cn .nat) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .nat)))))) = (.pi (.pi (.pi (.lam (.cn .zero) (.pi (.sort 1) (.var 1))) (.app (.pi (.cn .nat) (.sort 1)) (.cn .nat))) (.lam (.pi (.lam (.sort 1) (.cn .nat)) (.app (.cn .zero) (.var 2))) (.sort 1))) (.app (.cn .nat) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .nat)))))) := by decide
example : lift 4 2 (.pi (.cn .zero) (.pi (.app (.pi (.pi (.var 2) (.cn .nat)) (.lam (.sort 1) (.cn .zero))) (.lam (.lam (.cn .nat) (.var 4)) (.app (.sort 0) (.cn .zero)))) (.sort 2))) = (.pi (.cn .zero) (.pi (.app (.pi (.pi (.var 2) (.cn .nat)) (.lam (.sort 1) (.cn .zero))) (.lam (.lam (.cn .nat) (.var 8)) (.app (.sort 0) (.cn .zero)))) (.sort 2))) := by decide
example : subst (.pi (.app (.sort 2) (.app (.pi (.var 0) (.cn .zero)) (.sort 0))) (.sort 1)) 0 (.pi (.cn .zero) (.pi (.app (.pi (.pi (.var 2) (.cn .nat)) (.lam (.sort 1) (.cn .zero))) (.lam (.lam (.cn .nat) (.var 4)) (.app (.sort 0) (.cn .zero)))) (.sort 2))) = (.pi (.cn .zero) (.pi (.app (.pi (.pi (.var 1) (.cn .nat)) (.lam (.sort 1) (.cn .zero))) (.lam (.lam (.cn .nat) (.var 3)) (.app (.sort 0) (.cn .zero)))) (.sort 2))) := by decide
example : lift 1 1 (.app (.app (.pi (.lam (.lam (.var 1) (.cn .zero)) (.sort 0)) (.cn .nat)) (.app (.sort 1) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 2) (.sort 0))))) (.app (.pi (.pi (.sort 1) (.sort 2)) (.lam (.cn .nat) (.cn .zero))) (.sort 0))) = (.app (.app (.pi (.lam (.lam (.var 2) (.cn .zero)) (.sort 0)) (.cn .nat)) (.app (.sort 1) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 2) (.sort 0))))) (.app (.pi (.pi (.sort 1) (.sort 2)) (.lam (.cn .nat) (.cn .zero))) (.sort 0))) := by decide
example : subst (.app (.pi (.app (.app (.cn .zero) (.sort 2)) (.pi (.cn .nat) (.cn .nat))) (.app (.var 0) (.var 0))) (.app (.lam (.pi (.sort 1) (.var 0)) (.lam (.cn .zero) (.sort 2))) (.app (.app (.cn .zero) (.sort 2)) (.app (.cn .nat) (.sort 1))))) 1 (.app (.app (.pi (.lam (.lam (.var 1) (.cn .zero)) (.sort 0)) (.cn .nat)) (.app (.sort 1) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 2) (.sort 0))))) (.app (.pi (.pi (.sort 1) (.sort 2)) (.lam (.cn .nat) (.cn .zero))) (.sort 0))) = (.app (.app (.pi (.lam (.lam (.app (.pi (.app (.app (.cn .zero) (.sort 2)) (.pi (.cn .nat) (.cn .nat))) (.app (.var 0) (.var 0))) (.app (.lam (.pi (.sort 1) (.var 0)) (.lam (.cn .zero) (.sort 2))) (.app (.app (.cn .zero) (.sort 2)) (.app (.cn .nat) (.sort 1))))) (.cn .zero)) (.sort 0)) (.cn .nat)) (.app (.sort 1) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 2) (.sort 0))))) (.app (.pi (.pi (.sort 1) (.sort 2)) (.lam (.cn .nat) (.cn .zero))) (.sort 0))) := by decide
example : lift 3 0 (.cn .zero) = (.cn .zero) := by decide
example : subst (.lam (.pi (.pi (.cn .zero) (.pi (.cn .nat) (.cn .zero))) (.app (.app (.cn .zero) (.cn .nat)) (.app (.sort 0) (.sort 0)))) (.var 0)) 4 (.cn .zero) = (.cn .zero) := by decide
example : lift 1 4 (.lam (.lam (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.cn .nat)) (.sort 1)) (.app (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 1)) (.var 1))) (.sort 2)) = (.lam (.lam (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.cn .nat)) (.sort 1)) (.app (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 1)) (.var 1))) (.sort 2)) := by decide
example : subst (.cn .nat) 1 (.lam (.lam (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.cn .nat)) (.sort 1)) (.app (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 1)) (.var 1))) (.sort 2)) = (.lam (.lam (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.cn .nat)) (.sort 1)) (.app (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 1)) (.var 1))) (.sort 2)) := by decide
example : lift 0 1 (.cn .nat) = (.cn .nat) := by decide
example : subst (.pi (.pi (.app (.lam (.sort 1) (.cn .zero)) (.pi (.var 0) (.cn .nat))) (.lam (.cn .nat) (.lam (.var 5) (.var 4)))) (.pi (.cn .nat) (.pi (.app (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 1))))) 2 (.cn .nat) = (.cn .nat) := by decide
example : lift 0 0 (.lam (.sort 1) (.lam (.lam (.cn .nat) (.cn .zero)) (.var 3))) = (.lam (.sort 1) (.lam (.lam (.cn .nat) (.cn .zero)) (.var 3))) := by decide
example : subst (.app (.cn .nat) (.lam (.cn .nat) (.pi (.app (.cn .zero) (.sort 0)) (.pi (.cn .zero) (.var 4))))) 2 (.lam (.sort 1) (.lam (.lam (.cn .nat) (.cn .zero)) (.var 3))) = (.lam (.sort 1) (.lam (.lam (.cn .nat) (.cn .zero)) (.var 3))) := by decide
example : lift 4 6 (.pi (.app (.app (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero)) (.pi (.pi (.var 4) (.cn .zero)) (.lam (.cn .nat) (.var 8)))) (.pi (.app (.lam (.var 3) (.sort 2)) (.cn .zero)) (.pi (.lam (.sort 0) (.var 2)) (.cn .nat)))) (.app (.pi (.lam (.app (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.app (.app (.sort 2) (.sort 2)) (.pi (.var 7) (.cn .nat)))) (.cn .nat))) = (.pi (.app (.app (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero)) (.pi (.pi (.var 4) (.cn .zero)) (.lam (.cn .nat) (.var 12)))) (.pi (.app (.lam (.var 3) (.sort 2)) (.cn .zero)) (.pi (.lam (.sort 0) (.var 2)) (.cn .nat)))) (.app (.pi (.lam (.app (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.app (.app (.sort 2) (.sort 2)) (.pi (.var 7) (.cn .nat)))) (.cn .nat))) := by decide
example : subst (.app (.sort 2) (.pi (.app (.pi (.sort 0) (.cn .zero)) (.cn .nat)) (.sort 2))) 2 (.pi (.app (.app (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero)) (.pi (.pi (.var 4) (.cn .zero)) (.lam (.cn .nat) (.var 8)))) (.pi (.app (.lam (.var 3) (.sort 2)) (.cn .zero)) (.pi (.lam (.sort 0) (.var 2)) (.cn .nat)))) (.app (.pi (.lam (.app (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.app (.app (.sort 2) (.sort 2)) (.pi (.var 7) (.cn .nat)))) (.cn .nat))) = (.pi (.app (.app (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero)) (.pi (.pi (.var 3) (.cn .zero)) (.lam (.cn .nat) (.var 7)))) (.pi (.app (.lam (.var 2) (.sort 2)) (.cn .zero)) (.pi (.lam (.sort 0) (.var 2)) (.cn .nat)))) (.app (.pi (.lam (.app (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.app (.app (.sort 2) (.sort 2)) (.pi (.var 6) (.cn .nat)))) (.cn .nat))) := by decide
example : lift 3 7 (.lam (.app (.pi (.pi (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .zero) (.sort 1))) (.pi (.lam (.var 5) (.cn .zero)) (.var 0))) (.lam (.lam (.app (.cn .nat) (.var 1)) (.cn .nat)) (.app (.sort 0) (.app (.cn .zero) (.sort 0))))) (.lam (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.app (.pi (.cn .zero) (.sort 1)) (.pi (.sort 0) (.cn .zero)))) (.sort 2))) = (.lam (.app (.pi (.pi (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .zero) (.sort 1))) (.pi (.lam (.var 5) (.cn .zero)) (.var 0))) (.lam (.lam (.app (.cn .nat) (.var 1)) (.cn .nat)) (.app (.sort 0) (.app (.cn .zero) (.sort 0))))) (.lam (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.app (.pi (.cn .zero) (.sort 1)) (.pi (.sort 0) (.cn .zero)))) (.sort 2))) := by decide
example : subst (.cn .nat) 0 (.lam (.app (.pi (.pi (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .zero) (.sort 1))) (.pi (.lam (.var 5) (.cn .zero)) (.var 0))) (.lam (.lam (.app (.cn .nat) (.var 1)) (.cn .nat)) (.app (.sort 0) (.app (.cn .zero) (.sort 0))))) (.lam (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.app (.pi (.cn .zero) (.sort 1)) (.pi (.sort 0) (.cn .zero)))) (.sort 2))) = (.lam (.app (.pi (.pi (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .zero) (.sort 1))) (.pi (.lam (.var 4) (.cn .zero)) (.var 0))) (.lam (.lam (.app (.cn .nat) (.var 0)) (.cn .nat)) (.app (.sort 0) (.app (.cn .zero) (.sort 0))))) (.lam (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.app (.pi (.cn .zero) (.sort 1)) (.pi (.sort 0) (.cn .zero)))) (.sort 2))) := by decide
example : lift 1 0 (.pi (.pi (.app (.app (.cn .nat) (.lam (.cn .zero) (.var 4))) (.sort 2)) (.var 3)) (.sort 2)) = (.pi (.pi (.app (.app (.cn .nat) (.lam (.cn .zero) (.var 5))) (.sort 2)) (.var 4)) (.sort 2)) := by decide
example : subst (.sort 2) 3 (.pi (.pi (.app (.app (.cn .nat) (.lam (.cn .zero) (.var 4))) (.sort 2)) (.var 3)) (.sort 2)) = (.pi (.pi (.app (.app (.cn .nat) (.lam (.cn .zero) (.sort 2))) (.sort 2)) (.var 3)) (.sort 2)) := by decide
example : lift 1 1 (.pi (.app (.pi (.app (.pi (.var 3) (.var 3)) (.app (.sort 1) (.var 1))) (.app (.app (.cn .nat) (.cn .zero)) (.cn .zero))) (.pi (.pi (.app (.var 0) (.cn .nat)) (.lam (.sort 1) (.var 1))) (.app (.lam (.var 4) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.lam (.lam (.lam (.cn .nat) (.sort 1)) (.var 4)) (.pi (.pi (.cn .zero) (.cn .zero)) (.sort 1))) (.lam (.lam (.pi (.cn .zero) (.var 2)) (.lam (.cn .zero) (.cn .nat))) (.lam (.lam (.sort 0) (.sort 2)) (.app (.sort 1) (.var 4)))))) = (.pi (.app (.pi (.app (.pi (.var 4) (.var 4)) (.app (.sort 1) (.var 2))) (.app (.app (.cn .nat) (.cn .zero)) (.cn .zero))) (.pi (.pi (.app (.var 0) (.cn .nat)) (.lam (.sort 1) (.var 1))) (.app (.lam (.var 5) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.lam (.lam (.lam (.cn .nat) (.sort 1)) (.var 5)) (.pi (.pi (.cn .zero) (.cn .zero)) (.sort 1))) (.lam (.lam (.pi (.cn .zero) (.var 2)) (.lam (.cn .zero) (.cn .nat))) (.lam (.lam (.sort 0) (.sort 2)) (.app (.sort 1) (.var 4)))))) := by decide
example : subst (.var 1) 2 (.pi (.app (.pi (.app (.pi (.var 3) (.var 3)) (.app (.sort 1) (.var 1))) (.app (.app (.cn .nat) (.cn .zero)) (.cn .zero))) (.pi (.pi (.app (.var 0) (.cn .nat)) (.lam (.sort 1) (.var 1))) (.app (.lam (.var 4) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.lam (.lam (.lam (.cn .nat) (.sort 1)) (.var 4)) (.pi (.pi (.cn .zero) (.cn .zero)) (.sort 1))) (.lam (.lam (.pi (.cn .zero) (.var 2)) (.lam (.cn .zero) (.cn .nat))) (.lam (.lam (.sort 0) (.sort 2)) (.app (.sort 1) (.var 4)))))) = (.pi (.app (.pi (.app (.pi (.var 2) (.var 4)) (.app (.sort 1) (.var 1))) (.app (.app (.cn .nat) (.cn .zero)) (.cn .zero))) (.pi (.pi (.app (.var 0) (.cn .nat)) (.lam (.sort 1) (.var 1))) (.app (.lam (.var 3) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.lam (.lam (.lam (.cn .nat) (.sort 1)) (.var 5)) (.pi (.pi (.cn .zero) (.cn .zero)) (.sort 1))) (.lam (.lam (.pi (.cn .zero) (.var 2)) (.lam (.cn .zero) (.cn .nat))) (.lam (.lam (.sort 0) (.sort 2)) (.app (.sort 1) (.var 4)))))) := by decide
example : lift 3 0 (.var 4) = (.var 7) := by decide
example : subst (.sort 2) 3 (.var 4) = (.var 3) := by decide
example : lift 0 7 (.cn .nat) = (.cn .nat) := by decide
example : subst (.lam (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.app (.cn .zero) (.cn .nat))) (.pi (.lam (.cn .nat) (.var 1)) (.app (.cn .nat) (.cn .zero)))) (.pi (.app (.pi (.var 2) (.cn .nat)) (.cn .zero)) (.sort 2))) 3 (.cn .nat) = (.cn .nat) := by decide
example : lift 3 7 (.cn .nat) = (.cn .nat) := by decide
example : subst (.app (.app (.sort 0) (.pi (.lam (.cn .nat) (.cn .zero)) (.var 2))) (.app (.cn .nat) (.pi (.cn .zero) (.sort 2)))) 4 (.cn .nat) = (.cn .nat) := by decide
example : lift 4 2 (.app (.pi (.pi (.var 3) (.cn .zero)) (.lam (.cn .zero) (.pi (.app (.sort 1) (.var 7)) (.lam (.sort 0) (.var 9))))) (.sort 1)) = (.app (.pi (.pi (.var 7) (.cn .zero)) (.lam (.cn .zero) (.pi (.app (.sort 1) (.var 11)) (.lam (.sort 0) (.var 13))))) (.sort 1)) := by decide
example : subst (.app (.app (.app (.pi (.sort 1) (.sort 2)) (.lam (.cn .zero) (.sort 0))) (.lam (.cn .nat) (.lam (.sort 1) (.var 0)))) (.lam (.var 0) (.lam (.pi (.cn .zero) (.sort 2)) (.cn .nat)))) 4 (.app (.pi (.pi (.var 3) (.cn .zero)) (.lam (.cn .zero) (.pi (.app (.sort 1) (.var 7)) (.lam (.sort 0) (.var 9))))) (.sort 1)) = (.app (.pi (.pi (.var 3) (.cn .zero)) (.lam (.cn .zero) (.pi (.app (.sort 1) (.var 6)) (.lam (.sort 0) (.var 8))))) (.sort 1)) := by decide
example : lift 1 3 (.app (.var 0) (.app (.lam (.app (.pi (.cn .nat) (.sort 0)) (.lam (.sort 1) (.cn .nat))) (.pi (.lam (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .zero)))) (.var 6))) = (.app (.var 0) (.app (.lam (.app (.pi (.cn .nat) (.sort 0)) (.lam (.sort 1) (.cn .nat))) (.pi (.lam (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .zero)))) (.var 7))) := by decide
example : subst (.cn .nat) 3 (.app (.var 0) (.app (.lam (.app (.pi (.cn .nat) (.sort 0)) (.lam (.sort 1) (.cn .nat))) (.pi (.lam (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .zero)))) (.var 6))) = (.app (.var 0) (.app (.lam (.app (.pi (.cn .nat) (.sort 0)) (.lam (.sort 1) (.cn .nat))) (.pi (.lam (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .zero)))) (.var 5))) := by decide
example : lift 0 3 (.pi (.pi (.pi (.app (.app (.var 2) (.sort 2)) (.sort 2)) (.pi (.pi (.cn .nat) (.sort 1)) (.app (.cn .zero) (.cn .zero)))) (.pi (.var 1) (.pi (.cn .zero) (.app (.cn .zero) (.cn .nat))))) (.lam (.cn .zero) (.cn .nat))) = (.pi (.pi (.pi (.app (.app (.var 2) (.sort 2)) (.sort 2)) (.pi (.pi (.cn .nat) (.sort 1)) (.app (.cn .zero) (.cn .zero)))) (.pi (.var 1) (.pi (.cn .zero) (.app (.cn .zero) (.cn .nat))))) (.lam (.cn .zero) (.cn .nat))) := by decide
example : subst (.pi (.pi (.pi (.pi (.cn .nat) (.var 6)) (.pi (.cn .nat) (.sort 1))) (.lam (.pi (.sort 1) (.cn .nat)) (.var 7))) (.app (.cn .nat) (.app (.app (.var 4) (.sort 2)) (.lam (.cn .nat) (.cn .zero))))) 2 (.pi (.pi (.pi (.app (.app (.var 2) (.sort 2)) (.sort 2)) (.pi (.pi (.cn .nat) (.sort 1)) (.app (.cn .zero) (.cn .zero)))) (.pi (.var 1) (.pi (.cn .zero) (.app (.cn .zero) (.cn .nat))))) (.lam (.cn .zero) (.cn .nat))) = (.pi (.pi (.pi (.app (.app (.pi (.pi (.pi (.pi (.cn .nat) (.var 8)) (.pi (.cn .nat) (.sort 1))) (.lam (.pi (.sort 1) (.cn .nat)) (.var 9))) (.app (.cn .nat) (.app (.app (.var 6) (.sort 2)) (.lam (.cn .nat) (.cn .zero))))) (.sort 2)) (.sort 2)) (.pi (.pi (.cn .nat) (.sort 1)) (.app (.cn .zero) (.cn .zero)))) (.pi (.var 1) (.pi (.cn .zero) (.app (.cn .zero) (.cn .nat))))) (.lam (.cn .zero) (.cn .nat))) := by decide
example : lift 4 3 (.lam (.lam (.lam (.app (.app (.sort 1) (.var 0)) (.lam (.cn .zero) (.cn .nat))) (.lam (.app (.cn .zero) (.cn .nat)) (.app (.cn .zero) (.var 7)))) (.pi (.lam (.lam (.var 1) (.cn .zero)) (.pi (.var 3) (.cn .nat))) (.pi (.cn .zero) (.cn .nat)))) (.lam (.app (.app (.app (.var 1) (.var 1)) (.sort 2)) (.pi (.pi (.cn .nat) (.cn .zero)) (.sort 1))) (.app (.pi (.app (.var 0) (.cn .zero)) (.app (.var 3) (.sort 1))) (.sort 1)))) = (.lam (.lam (.lam (.app (.app (.sort 1) (.var 0)) (.lam (.cn .zero) (.cn .nat))) (.lam (.app (.cn .zero) (.cn .nat)) (.app (.cn .zero) (.var 11)))) (.pi (.lam (.lam (.var 1) (.cn .zero)) (.pi (.var 3) (.cn .nat))) (.pi (.cn .zero) (.cn .nat)))) (.lam (.app (.app (.app (.var 1) (.var 1)) (.sort 2)) (.pi (.pi (.cn .nat) (.cn .zero)) (.sort 1))) (.app (.pi (.app (.var 0) (.cn .zero)) (.app (.var 3) (.sort 1))) (.sort 1)))) := by decide
example : subst (.app (.pi (.var 0) (.var 1)) (.app (.app (.app (.cn .zero) (.var 0)) (.cn .nat)) (.pi (.pi (.cn .zero) (.sort 1)) (.sort 0)))) 4 (.lam (.lam (.lam (.app (.app (.sort 1) (.var 0)) (.lam (.cn .zero) (.cn .nat))) (.lam (.app (.cn .zero) (.cn .nat)) (.app (.cn .zero) (.var 7)))) (.pi (.lam (.lam (.var 1) (.cn .zero)) (.pi (.var 3) (.cn .nat))) (.pi (.cn .zero) (.cn .nat)))) (.lam (.app (.app (.app (.var 1) (.var 1)) (.sort 2)) (.pi (.pi (.cn .nat) (.cn .zero)) (.sort 1))) (.app (.pi (.app (.var 0) (.cn .zero)) (.app (.var 3) (.sort 1))) (.sort 1)))) = (.lam (.lam (.lam (.app (.app (.sort 1) (.var 0)) (.lam (.cn .zero) (.cn .nat))) (.lam (.app (.cn .zero) (.cn .nat)) (.app (.cn .zero) (.var 6)))) (.pi (.lam (.lam (.var 1) (.cn .zero)) (.pi (.var 3) (.cn .nat))) (.pi (.cn .zero) (.cn .nat)))) (.lam (.app (.app (.app (.var 1) (.var 1)) (.sort 2)) (.pi (.pi (.cn .nat) (.cn .zero)) (.sort 1))) (.app (.pi (.app (.var 0) (.cn .zero)) (.app (.var 3) (.sort 1))) (.sort 1)))) := by decide
example : lift 3 2 (.cn .nat) = (.cn .nat) := by decide
example : subst (.app (.lam (.lam (.var 1) (.app (.cn .nat) (.var 1))) (.pi (.sort 1) (.cn .nat))) (.lam (.app (.lam (.sort 2) (.cn .zero)) (.app (.cn .nat) (.cn .zero))) (.app (.lam (.sort 1) (.cn .zero)) (.cn .zero)))) 0 (.cn .nat) = (.cn .nat) := by decide
example : lift 4 2 (.cn .nat) = (.cn .nat) := by decide
example : subst (.pi (.pi (.cn .nat) (.lam (.pi (.cn .nat) (.cn .zero)) (.app (.var 2) (.cn .nat)))) (.app (.pi (.sort 1) (.pi (.cn .zero) (.cn .nat))) (.pi (.pi (.cn .zero) (.var 0)) (.cn .nat)))) 0 (.cn .nat) = (.cn .nat) := by decide
example : lift 2 0 (.pi (.lam (.pi (.lam (.pi (.sort 0) (.var 2)) (.sort 2)) (.cn .nat)) (.app (.lam (.app (.sort 1) (.cn .zero)) (.app (.sort 1) (.var 0))) (.sort 0))) (.app (.lam (.lam (.app (.cn .nat) (.var 2)) (.lam (.cn .nat) (.var 0))) (.app (.lam (.cn .nat) (.cn .nat)) (.var 3))) (.app (.pi (.app (.var 0) (.cn .zero)) (.app (.sort 0) (.cn .nat))) (.pi (.app (.sort 0) (.cn .nat)) (.app (.cn .nat) (.cn .zero)))))) = (.pi (.lam (.pi (.lam (.pi (.sort 0) (.var 4)) (.sort 2)) (.cn .nat)) (.app (.lam (.app (.sort 1) (.cn .zero)) (.app (.sort 1) (.var 0))) (.sort 0))) (.app (.lam (.lam (.app (.cn .nat) (.var 4)) (.lam (.cn .nat) (.var 0))) (.app (.lam (.cn .nat) (.cn .nat)) (.var 5))) (.app (.pi (.app (.var 0) (.cn .zero)) (.app (.sort 0) (.cn .nat))) (.pi (.app (.sort 0) (.cn .nat)) (.app (.cn .nat) (.cn .zero)))))) := by decide
example : subst (.pi (.pi (.lam (.sort 2) (.pi (.cn .zero) (.cn .zero))) (.lam (.pi (.cn .zero) (.cn .zero)) (.lam (.sort 1) (.cn .zero)))) (.cn .nat)) 0 (.pi (.lam (.pi (.lam (.pi (.sort 0) (.var 2)) (.sort 2)) (.cn .nat)) (.app (.lam (.app (.sort 1) (.cn .zero)) (.app (.sort 1) (.var 0))) (.sort 0))) (.app (.lam (.lam (.app (.cn .nat) (.var 2)) (.lam (.cn .nat) (.var 0))) (.app (.lam (.cn .nat) (.cn .nat)) (.var 3))) (.app (.pi (.app (.var 0) (.cn .zero)) (.app (.sort 0) (.cn .nat))) (.pi (.app (.sort 0) (.cn .nat)) (.app (.cn .nat) (.cn .zero)))))) = (.pi (.lam (.pi (.lam (.pi (.sort 0) (.var 1)) (.sort 2)) (.cn .nat)) (.app (.lam (.app (.sort 1) (.cn .zero)) (.app (.sort 1) (.var 0))) (.sort 0))) (.app (.lam (.lam (.app (.cn .nat) (.var 1)) (.lam (.cn .nat) (.var 0))) (.app (.lam (.cn .nat) (.cn .nat)) (.var 2))) (.app (.pi (.app (.var 0) (.cn .zero)) (.app (.sort 0) (.cn .nat))) (.pi (.app (.sort 0) (.cn .nat)) (.app (.cn .nat) (.cn .zero)))))) := by decide
example : lift 0 0 (.app (.pi (.lam (.lam (.lam (.var 2) (.cn .nat)) (.app (.var 0) (.var 0))) (.app (.app (.var 3) (.cn .zero)) (.app (.var 2) (.cn .nat)))) (.app (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))) (.lam (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.var 3))))) (.cn .nat)) = (.app (.pi (.lam (.lam (.lam (.var 2) (.cn .nat)) (.app (.var 0) (.var 0))) (.app (.app (.var 3) (.cn .zero)) (.app (.var 2) (.cn .nat)))) (.app (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))) (.lam (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.var 3))))) (.cn .nat)) := by decide
example : subst (.cn .zero) 2 (.app (.pi (.lam (.lam (.lam (.var 2) (.cn .nat)) (.app (.var 0) (.var 0))) (.app (.app (.var 3) (.cn .zero)) (.app (.var 2) (.cn .nat)))) (.app (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))) (.lam (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.var 3))))) (.cn .nat)) = (.app (.pi (.lam (.lam (.lam (.cn .zero) (.cn .nat)) (.app (.var 0) (.var 0))) (.app (.app (.cn .zero) (.cn .zero)) (.app (.var 2) (.cn .nat)))) (.app (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))) (.lam (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.var 3))))) (.cn .nat)) := by decide
example : lift 3 2 (.cn .zero) = (.cn .zero) := by decide
example : subst (.pi (.cn .nat) (.cn .zero)) 0 (.cn .zero) = (.cn .zero) := by decide
example : lift 1 0 (.cn .zero) = (.cn .zero) := by decide
example : subst (.app (.app (.var 3) (.pi (.app (.cn .zero) (.sort 2)) (.lam (.cn .nat) (.cn .nat)))) (.lam (.app (.pi (.cn .zero) (.var 4)) (.app (.cn .nat) (.cn .nat))) (.lam (.app (.var 5) (.sort 0)) (.pi (.sort 2) (.sort 2))))) 3 (.cn .zero) = (.cn .zero) := by decide
example : lift 3 6 (.app (.app (.pi (.pi (.pi (.var 1) (.sort 1)) (.pi (.var 8) (.cn .nat))) (.sort 0)) (.app (.app (.lam (.var 3) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.cn .nat))) (.lam (.lam (.pi (.lam (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.cn .nat))) (.pi (.lam (.var 2) (.var 8)) (.lam (.sort 1) (.cn .zero)))) (.pi (.cn .nat) (.cn .zero)))) = (.app (.app (.pi (.pi (.pi (.var 1) (.sort 1)) (.pi (.var 11) (.cn .nat))) (.sort 0)) (.app (.app (.lam (.var 3) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.cn .nat))) (.lam (.lam (.pi (.lam (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.cn .nat))) (.pi (.lam (.var 2) (.var 11)) (.lam (.sort 1) (.cn .zero)))) (.pi (.cn .nat) (.cn .zero)))) := by decide
example : subst (.cn .nat) 2 (.app (.app (.pi (.pi (.pi (.var 1) (.sort 1)) (.pi (.var 8) (.cn .nat))) (.sort 0)) (.app (.app (.lam (.var 3) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.cn .nat))) (.lam (.lam (.pi (.lam (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.cn .nat))) (.pi (.lam (.var 2) (.var 8)) (.lam (.sort 1) (.cn .zero)))) (.pi (.cn .nat) (.cn .zero)))) = (.app (.app (.pi (.pi (.pi (.var 1) (.sort 1)) (.pi (.var 7) (.cn .nat))) (.sort 0)) (.app (.app (.lam (.var 2) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.cn .nat))) (.lam (.lam (.pi (.lam (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.cn .nat))) (.pi (.lam (.var 2) (.var 7)) (.lam (.sort 1) (.cn .zero)))) (.pi (.cn .nat) (.cn .zero)))) := by decide
example : lift 3 5 (.cn .zero) = (.cn .zero) := by decide
example : subst (.lam (.lam (.app (.lam (.sort 0) (.sort 1)) (.lam (.cn .nat) (.cn .nat))) (.pi (.app (.sort 1) (.sort 1)) (.app (.cn .zero) (.cn .nat)))) (.pi (.lam (.app (.var 4) (.cn .zero)) (.lam (.cn .nat) (.sort 2))) (.app (.lam (.sort 0) (.sort 1)) (.lam (.var 0) (.sort 2))))) 3 (.cn .zero) = (.cn .zero) := by decide
example : lift 1 3 (.app (.pi (.app (.app (.app (.cn .nat) (.sort 1)) (.app (.sort 1) (.cn .nat))) (.app (.lam (.sort 1) (.cn .zero)) (.app (.cn .nat) (.sort 0)))) (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 1)) (.app (.var 1) (.sort 0))))) (.pi (.app (.lam (.app (.cn .zero) (.cn .zero)) (.app (.var 2) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.sort 1))) (.sort 0)))) = (.app (.pi (.app (.app (.app (.cn .nat) (.sort 1)) (.app (.sort 1) (.cn .nat))) (.app (.lam (.sort 1) (.cn .zero)) (.app (.cn .nat) (.sort 0)))) (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 1)) (.app (.var 1) (.sort 0))))) (.pi (.app (.lam (.app (.cn .zero) (.cn .zero)) (.app (.var 2) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.sort 1))) (.sort 0)))) := by decide
example : subst (.cn .zero) 2 (.app (.pi (.app (.app (.app (.cn .nat) (.sort 1)) (.app (.sort 1) (.cn .nat))) (.app (.lam (.sort 1) (.cn .zero)) (.app (.cn .nat) (.sort 0)))) (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 1)) (.app (.var 1) (.sort 0))))) (.pi (.app (.lam (.app (.cn .zero) (.cn .zero)) (.app (.var 2) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.sort 1))) (.sort 0)))) = (.app (.pi (.app (.app (.app (.cn .nat) (.sort 1)) (.app (.sort 1) (.cn .nat))) (.app (.lam (.sort 1) (.cn .zero)) (.app (.cn .nat) (.sort 0)))) (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 1)) (.app (.var 1) (.sort 0))))) (.pi (.app (.lam (.app (.cn .zero) (.cn .zero)) (.app (.var 2) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.sort 1))) (.sort 0)))) := by decide
example : lift 3 3 (.cn .nat) = (.cn .nat) := by decide
example : subst (.pi (.lam (.pi (.app (.sort 2) (.cn .nat)) (.lam (.var 2) (.cn .zero))) (.sort 0)) (.app (.lam (.sort 2) (.pi (.sort 2) (.sort 0))) (.lam (.lam (.var 2) (.cn .zero)) (.cn .zero)))) 1 (.cn .nat) = (.cn .nat) := by decide
example : lift 4 0 (.pi (.lam (.pi (.lam (.pi (.sort 2) (.sort 0)) (.lam (.sort 2) (.sort 0))) (.app (.cn .nat) (.pi (.cn .zero) (.cn .zero)))) (.sort 0)) (.lam (.lam (.lam (.pi (.cn .nat) (.sort 1)) (.pi (.cn .nat) (.sort 1))) (.pi (.pi (.var 1) (.sort 1)) (.cn .zero))) (.app (.sort 1) (.app (.app (.sort 2) (.var 2)) (.sort 2))))) = (.pi (.lam (.pi (.lam (.pi (.sort 2) (.sort 0)) (.lam (.sort 2) (.sort 0))) (.app (.cn .nat) (.pi (.cn .zero) (.cn .zero)))) (.sort 0)) (.lam (.lam (.lam (.pi (.cn .nat) (.sort 1)) (.pi (.cn .nat) (.sort 1))) (.pi (.pi (.var 1) (.sort 1)) (.cn .zero))) (.app (.sort 1) (.app (.app (.sort 2) (.var 6)) (.sort 2))))) := by decide
example : subst (.sort 1) 0 (.pi (.lam (.pi (.lam (.pi (.sort 2) (.sort 0)) (.lam (.sort 2) (.sort 0))) (.app (.cn .nat) (.pi (.cn .zero) (.cn .zero)))) (.sort 0)) (.lam (.lam (.lam (.pi (.cn .nat) (.sort 1)) (.pi (.cn .nat) (.sort 1))) (.pi (.pi (.var 1) (.sort 1)) (.cn .zero))) (.app (.sort 1) (.app (.app (.sort 2) (.var 2)) (.sort 2))))) = (.pi (.lam (.pi (.lam (.pi (.sort 2) (.sort 0)) (.lam (.sort 2) (.sort 0))) (.app (.cn .nat) (.pi (.cn .zero) (.cn .zero)))) (.sort 0)) (.lam (.lam (.lam (.pi (.cn .nat) (.sort 1)) (.pi (.cn .nat) (.sort 1))) (.pi (.pi (.var 1) (.sort 1)) (.cn .zero))) (.app (.sort 1) (.app (.app (.sort 2) (.sort 1)) (.sort 2))))) := by decide
example : lift 2 4 (.pi (.lam (.app (.pi (.app (.cn .zero) (.cn .zero)) (.lam (.var 4) (.sort 1))) (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .zero)))) (.lam (.app (.pi (.cn .zero) (.cn .nat)) (.sort 2)) (.cn .nat))) (.pi (.var 5) (.lam (.sort 2) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.cn .zero) (.cn .nat)))))) = (.pi (.lam (.app (.pi (.app (.cn .zero) (.cn .zero)) (.lam (.var 4) (.sort 1))) (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .zero)))) (.lam (.app (.pi (.cn .zero) (.cn .nat)) (.sort 2)) (.cn .nat))) (.pi (.var 7) (.lam (.sort 2) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.cn .zero) (.cn .nat)))))) := by decide
example : subst (.app (.pi (.lam (.lam (.var 1) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.var 3)))) (.app (.pi (.lam (.cn .nat) (.sort 1)) (.lam (.sort 0) (.cn .zero))) (.app (.var 2) (.cn .zero)))) 4 (.pi (.lam (.app (.pi (.app (.cn .zero) (.cn .zero)) (.lam (.var 4) (.sort 1))) (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .zero)))) (.lam (.app (.pi (.cn .zero) (.cn .nat)) (.sort 2)) (.cn .nat))) (.pi (.var 5) (.lam (.sort 2) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.cn .zero) (.cn .nat)))))) = (.pi (.lam (.app (.pi (.app (.cn .zero) (.cn .zero)) (.lam (.var 4) (.sort 1))) (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .zero)))) (.lam (.app (.pi (.cn .zero) (.cn .nat)) (.sort 2)) (.cn .nat))) (.pi (.app (.pi (.lam (.lam (.var 6) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.var 8)))) (.app (.pi (.lam (.cn .nat) (.sort 1)) (.lam (.sort 0) (.cn .zero))) (.app (.var 7) (.cn .zero)))) (.lam (.sort 2) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.cn .zero) (.cn .nat)))))) := by decide
example : lift 0 2 (.pi (.lam (.var 5) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.app (.cn .zero) (.sort 2)) (.app (.var 9) (.cn .zero))) (.app (.sort 1) (.app (.sort 2) (.var 4)))))) = (.pi (.lam (.var 5) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.app (.cn .zero) (.sort 2)) (.app (.var 9) (.cn .zero))) (.app (.sort 1) (.app (.sort 2) (.var 4)))))) := by decide
example : subst (.pi (.lam (.pi (.lam (.sort 1) (.cn .nat)) (.cn .zero)) (.lam (.pi (.var 1) (.sort 1)) (.pi (.var 5) (.sort 0)))) (.lam (.cn .nat) (.pi (.app (.cn .nat) (.cn .nat)) (.cn .nat)))) 2 (.pi (.lam (.var 5) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.app (.cn .zero) (.sort 2)) (.app (.var 9) (.cn .zero))) (.app (.sort 1) (.app (.sort 2) (.var 4)))))) = (.pi (.lam (.var 4) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.app (.cn .zero) (.sort 2)) (.app (.var 8) (.cn .zero))) (.app (.sort 1) (.app (.sort 2) (.var 4)))))) := by decide
example : lift 2 5 (.app (.pi (.app (.pi (.sort 1) (.lam (.cn .zero) (.var 8))) (.cn .zero)) (.var 3)) (.lam (.lam (.sort 2) (.pi (.cn .zero) (.app (.var 2) (.sort 2)))) (.pi (.pi (.app (.var 3) (.sort 0)) (.app (.cn .nat) (.var 3))) (.lam (.app (.sort 1) (.sort 2)) (.app (.var 11) (.var 10)))))) = (.app (.pi (.app (.pi (.sort 1) (.lam (.cn .zero) (.var 10))) (.cn .zero)) (.var 3)) (.lam (.lam (.sort 2) (.pi (.cn .zero) (.app (.var 2) (.sort 2)))) (.pi (.pi (.app (.var 3) (.sort 0)) (.app (.cn .nat) (.var 3))) (.lam (.app (.sort 1) (.sort 2)) (.app (.var 13) (.var 12)))))) := by decide
example : subst (.pi (.lam (.app (.pi (.cn .zero) (.sort 0)) (.pi (.sort 0) (.cn .zero))) (.sort 2)) (.lam (.pi (.pi (.cn .zero) (.var 5)) (.pi (.var 1) (.cn .nat))) (.lam (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.sort 0))))) 2 (.app (.pi (.app (.pi (.sort 1) (.lam (.cn .zero) (.var 8))) (.cn .zero)) (.var 3)) (.lam (.lam (.sort 2) (.pi (.cn .zero) (.app (.var 2) (.sort 2)))) (.pi (.pi (.app (.var 3) (.sort 0)) (.app (.cn .nat) (.var 3))) (.lam (.app (.sort 1) (.sort 2)) (.app (.var 11) (.var 10)))))) = (.app (.pi (.app (.pi (.sort 1) (.lam (.cn .zero) (.var 7))) (.cn .zero)) (.pi (.lam (.app (.pi (.cn .zero) (.sort 0)) (.pi (.sort 0) (.cn .zero))) (.sort 2)) (.lam (.pi (.pi (.cn .zero) (.var 8)) (.pi (.var 1) (.cn .nat))) (.lam (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.sort 0)))))) (.lam (.lam (.sort 2) (.pi (.cn .zero) (.app (.var 2) (.sort 2)))) (.pi (.pi (.app (.pi (.lam (.app (.pi (.cn .zero) (.sort 0)) (.pi (.sort 0) (.cn .zero))) (.sort 2)) (.lam (.pi (.pi (.cn .zero) (.var 8)) (.pi (.var 1) (.cn .nat))) (.lam (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.sort 0))))) (.sort 0)) (.app (.cn .nat) (.var 3))) (.lam (.app (.sort 1) (.sort 2)) (.app (.var 10) (.var 9)))))) := by decide
example : recType 0 = (.pi (.pi (.cn .nat) (.sort 0)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) := by decide
example : recType 1 = (.pi (.pi (.cn .nat) (.sort 1)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) := by decide
example : recType 2 = (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) := by decide
example : recType 32 = (.pi (.pi (.cn .nat) (.sort 32)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) .nat) (.app .succ .zero)) (.arr (.arr (.arr .nat .nat) .nat) .nat) = true := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) .nat) (.app .succ .zero)) .nat = false := by decide
example : simpleCheck (.app (.lam .nat (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) .zero) (.lam (.arr .nat .nat) (.var 0)))) .zero) .nat = true := by decide
example : simpleCheck (.app (.lam .nat (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) .zero) (.lam (.arr .nat .nat) (.var 0)))) .zero) (.arr .nat .nat) = false := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.lam .nat (.lam .nat (.var 1)))) (.arr (.arr (.arr .nat .nat) (.arr .nat .nat)) (.arr .nat (.arr .nat .nat))) = true := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.lam .nat (.lam .nat (.var 1)))) .nat = false := by decide
example : simpleCheck .zero .nat = true := by decide
example : simpleCheck .zero (.arr .nat .nat) = false := by decide
example : simpleCheck (.lam .nat (.lam .nat (.lam .nat (.var 0)))) (.arr .nat (.arr .nat (.arr .nat .nat))) = true := by decide
example : simpleCheck (.lam .nat (.lam .nat (.lam .nat (.var 0)))) .nat = false := by decide
example : simpleCheck (.lam (.arr .nat (.arr .nat .nat)) (.lam (.arr .nat .nat) .succ)) (.arr (.arr .nat (.arr .nat .nat)) (.arr (.arr .nat .nat) (.arr .nat .nat))) = true := by decide
example : simpleCheck (.lam (.arr .nat (.arr .nat .nat)) (.lam (.arr .nat .nat) .succ)) .nat = false := by decide
example : simpleCheck (.lam (.arr .nat (.arr .nat .nat)) (.app (.lam (.arr (.arr .nat .nat) .nat) (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.var 1)) (.lam (.arr .nat .nat) (.var 0)))) (.app (.lam (.arr (.arr .nat .nat) .nat) (.var 0)) (.app (.lam (.arr .nat .nat) (.lam (.arr .nat .nat) .zero)) (.lam .nat (.var 0)))))) (.arr (.arr .nat (.arr .nat .nat)) (.arr (.arr .nat .nat) .nat)) = true := by decide
example : simpleCheck (.lam (.arr .nat (.arr .nat .nat)) (.app (.lam (.arr (.arr .nat .nat) .nat) (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.var 1)) (.lam (.arr .nat .nat) (.var 0)))) (.app (.lam (.arr (.arr .nat .nat) .nat) (.var 0)) (.app (.lam (.arr .nat .nat) (.lam (.arr .nat .nat) .zero)) (.lam .nat (.var 0)))))) .nat = false := by decide
example : simpleCheck .zero .nat = true := by decide
example : simpleCheck .zero (.arr .nat .nat) = false := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.var 0)) (.arr (.arr (.arr .nat .nat) (.arr .nat .nat)) (.arr (.arr .nat .nat) (.arr .nat .nat))) = true := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.var 0)) .nat = false := by decide
example : simpleCheck (.app (.lam .nat (.lam (.arr .nat .nat) (.app (.var 0) .zero))) .zero) (.arr (.arr .nat .nat) .nat) = true := by decide
example : simpleCheck (.app (.lam .nat (.lam (.arr .nat .nat) (.app (.var 0) .zero))) .zero) .nat = false := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.lam .nat .succ)) (.arr (.arr (.arr .nat .nat) (.arr .nat .nat)) (.arr .nat (.arr .nat .nat))) = true := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.lam .nat .succ)) .nat = false := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.app (.lam .nat (.lam .nat .succ)) (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) .zero) (.var 0)))) (.arr (.arr (.arr .nat .nat) (.arr .nat .nat)) (.arr .nat (.arr .nat .nat))) = true := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.app (.lam .nat (.lam .nat .succ)) (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) .zero) (.var 0)))) .nat = false := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.app (.lam .nat (.lam .nat (.lam .nat (.lam .nat .zero)))) (.app (.lam .nat .zero) .zero))) (.lam (.arr .nat .nat) (.lam .nat .zero))) (.arr .nat (.arr .nat (.arr .nat .nat))) = true := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.app (.lam .nat (.lam .nat (.lam .nat (.lam .nat .zero)))) (.app (.lam .nat .zero) .zero))) (.lam (.arr .nat .nat) (.lam .nat .zero))) .nat = false := by decide
example : simpleCheck .zero .nat = true := by decide
example : simpleCheck .zero (.arr .nat .nat) = false := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) .succ) (.lam (.arr .nat .nat) (.app (.lam .nat (.var 1)) .zero))) (.arr .nat .nat) = true := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) .succ) (.lam (.arr .nat .nat) (.app (.lam .nat (.var 1)) .zero))) .nat = false := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) .nat) (.lam (.arr .nat .nat) .zero)) (.arr (.arr (.arr .nat .nat) .nat) (.arr (.arr .nat .nat) .nat)) = true := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) .nat) (.lam (.arr .nat .nat) .zero)) .nat = false := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) .zero) (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.app (.lam .nat (.var 1)) .zero)) (.lam (.arr .nat .nat) .succ))) .nat = true := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) .zero) (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.app (.lam .nat (.var 1)) .zero)) (.lam (.arr .nat .nat) .succ))) (.arr .nat .nat) = false := by decide
example : simpleCheck (.lam (.arr .nat (.arr .nat .nat)) (.lam (.arr .nat .nat) (.lam .nat (.var 0)))) (.arr (.arr .nat (.arr .nat .nat)) (.arr (.arr .nat .nat) (.arr .nat .nat))) = true := by decide
example : simpleCheck (.lam (.arr .nat (.arr .nat .nat)) (.lam (.arr .nat .nat) (.lam .nat (.var 0)))) .nat = false := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.app (.lam (.arr .nat .nat) (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.var 2))) (.lam .nat (.var 0)))) (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.var 0)) (.lam (.arr .nat .nat) (.lam .nat .zero)))) (.arr (.arr (.arr .nat .nat) (.arr .nat .nat)) (.arr (.arr .nat .nat) (.arr .nat .nat))) = true := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.app (.lam (.arr .nat .nat) (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.var 2))) (.lam .nat (.var 0)))) (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.var 0)) (.lam (.arr .nat .nat) (.lam .nat .zero)))) .nat = false := by decide
example : simpleCheck .zero .nat = true := by decide
example : simpleCheck .zero (.arr .nat .nat) = false := by decide
example : simpleCheck .zero .nat = true := by decide
example : simpleCheck .zero (.arr .nat .nat) = false := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.app .succ .zero))) (.lam (.arr .nat .nat) .succ)) (.arr (.arr (.arr .nat .nat) (.arr .nat .nat)) .nat) = true := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) (.app .succ .zero))) (.lam (.arr .nat .nat) .succ)) .nat = false := by decide
example : simpleCheck .succ (.arr .nat .nat) = true := by decide
example : simpleCheck .succ .nat = false := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) .nat) (.lam (.arr .nat .nat) (.lam .nat .zero))) (.arr (.arr (.arr .nat .nat) .nat) (.arr (.arr .nat .nat) (.arr .nat .nat))) = true := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) .nat) (.lam (.arr .nat .nat) (.lam .nat .zero))) .nat = false := by decide
example : simpleCheck .zero .nat = true := by decide
example : simpleCheck .zero (.arr .nat .nat) = false := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) .nat) (.app (.app (.app (.lam (.arr .nat (.arr .nat .nat)) (.lam (.arr .nat .nat) (.lam (.arr (.arr .nat .nat) .nat) (.var 2)))) (.lam .nat (.lam .nat .zero))) (.lam .nat .zero)) (.lam (.arr .nat .nat) .zero))) (.arr (.arr (.arr .nat .nat) .nat) (.arr .nat (.arr .nat .nat))) = true := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) .nat) (.app (.app (.app (.lam (.arr .nat (.arr .nat .nat)) (.lam (.arr .nat .nat) (.lam (.arr (.arr .nat .nat) .nat) (.var 2)))) (.lam .nat (.lam .nat .zero))) (.lam .nat .zero)) (.lam (.arr .nat .nat) .zero))) .nat = false := by decide
example : simpleCheck (.app (.lam .nat (.lam (.arr (.arr .nat .nat) .nat) (.lam (.arr .nat .nat) (.lam .nat .zero)))) .zero) (.arr (.arr (.arr .nat .nat) .nat) (.arr (.arr .nat .nat) (.arr .nat .nat))) = true := by decide
example : simpleCheck (.app (.lam .nat (.lam (.arr (.arr .nat .nat) .nat) (.lam (.arr .nat .nat) (.lam .nat .zero)))) .zero) .nat = false := by decide
example : simpleCheck .zero .nat = true := by decide
example : simpleCheck .zero (.arr .nat .nat) = false := by decide
example : simpleCheck .succ (.arr .nat .nat) = true := by decide
example : simpleCheck .succ .nat = false := by decide
example : simpleCheck .zero .nat = true := by decide
example : simpleCheck .zero (.arr .nat .nat) = false := by decide
example : simpleCheck (.lam .nat (.lam (.arr .nat .nat) (.var 0))) (.arr .nat (.arr (.arr .nat .nat) (.arr .nat .nat))) = true := by decide
example : simpleCheck (.lam .nat (.lam (.arr .nat .nat) (.var 0))) .nat = false := by decide
example : simpleCheck (.lam (.arr .nat .nat) (.lam (.arr .nat .nat) .zero)) (.arr (.arr .nat .nat) (.arr (.arr .nat .nat) .nat)) = true := by decide
example : simpleCheck (.lam (.arr .nat .nat) (.lam (.arr .nat .nat) .zero)) .nat = false := by decide
example : simpleCheck .zero .nat = true := by decide
example : simpleCheck .zero (.arr .nat .nat) = false := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) .nat) (.app (.lam (.arr .nat (.arr .nat .nat)) (.lam (.arr .nat .nat) (.lam (.arr .nat .nat) (.var 0)))) (.lam .nat .succ))) (.lam (.arr .nat .nat) .zero)) (.arr (.arr .nat .nat) (.arr (.arr .nat .nat) (.arr .nat .nat))) = true := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) .nat) (.app (.lam (.arr .nat (.arr .nat .nat)) (.lam (.arr .nat .nat) (.lam (.arr .nat .nat) (.var 0)))) (.lam .nat .succ))) (.lam (.arr .nat .nat) .zero)) .nat = false := by decide
example : simpleCheck .zero .nat = true := by decide
example : simpleCheck .zero (.arr .nat .nat) = false := by decide
example : simpleCheck .zero .nat = true := by decide
example : simpleCheck .zero (.arr .nat .nat) = false := by decide
example : simpleCheck (.lam (.arr .nat (.arr .nat .nat)) .zero) (.arr (.arr .nat (.arr .nat .nat)) .nat) = true := by decide
example : simpleCheck (.lam (.arr .nat (.arr .nat .nat)) .zero) .nat = false := by decide
example : simpleCheck (.lam (.arr .nat .nat) (.lam .nat (.var 0))) (.arr (.arr .nat .nat) (.arr .nat .nat)) = true := by decide
example : simpleCheck (.lam (.arr .nat .nat) (.lam .nat (.var 0))) .nat = false := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) .nat) (.lam (.arr .nat .nat) (.lam .nat .zero))) (.arr (.arr (.arr .nat .nat) .nat) (.arr (.arr .nat .nat) (.arr .nat .nat))) = true := by decide
example : simpleCheck (.lam (.arr (.arr .nat .nat) .nat) (.lam (.arr .nat .nat) (.lam .nat .zero))) .nat = false := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) .nat) (.lam .nat (.lam (.arr .nat .nat) (.var 1)))) (.lam (.arr .nat .nat) (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) .zero) (.lam (.arr .nat .nat) (.var 0))))) (.arr .nat (.arr (.arr .nat .nat) .nat)) = true := by decide
example : simpleCheck (.app (.lam (.arr (.arr .nat .nat) .nat) (.lam .nat (.lam (.arr .nat .nat) (.var 1)))) (.lam (.arr .nat .nat) (.app (.lam (.arr (.arr .nat .nat) (.arr .nat .nat)) .zero) (.lam (.arr .nat .nat) (.var 0))))) .nat = false := by decide
example : simpleCheck (.app (.app (.lam (.arr .nat (.arr .nat .nat)) (.app (.lam .nat (.lam (.arr (.arr .nat .nat) .nat) (.lam .nat (.var 1)))) .zero)) (.app (.lam .nat (.lam .nat (.lam .nat .zero))) (.app .succ .zero))) (.lam (.arr .nat .nat) .zero)) (.arr .nat (.arr (.arr .nat .nat) .nat)) = true := by decide
example : simpleCheck (.app (.app (.lam (.arr .nat (.arr .nat .nat)) (.app (.lam .nat (.lam (.arr (.arr .nat .nat) .nat) (.lam .nat (.var 1)))) .zero)) (.app (.lam .nat (.lam .nat (.lam .nat .zero))) (.app .succ .zero))) (.lam (.arr .nat .nat) .zero)) .nat = false := by decide
example : simpleCheck .zero .nat = true := by decide
example : simpleCheck .zero (.arr .nat .nat) = false := by decide
example : simpleCheck (.app .succ (.app (.app (.lam .nat (.lam (.arr (.arr .nat .nat) .nat) .zero)) .zero) (.lam (.arr .nat .nat) (.app .succ .zero)))) .nat = true := by decide
example : simpleCheck (.app .succ (.app (.app (.lam .nat (.lam (.arr (.arr .nat .nat) .nat) .zero)) .zero) (.lam (.arr .nat .nat) (.app .succ .zero)))) (.arr .nat .nat) = false := by decide
example : simpleCheck .zero .nat = true := by decide
example : simpleCheck .zero (.arr .nat .nat) = false := by decide
example : simpleCheck (.lam (.arr .nat .nat) .succ) (.arr (.arr .nat .nat) (.arr .nat .nat)) = true := by decide
example : simpleCheck (.lam (.arr .nat .nat) .succ) .nat = false := by decide
example : preflight [] "bad" ⟨.defn, natT, .var 0⟩ = false := by decide
example : preflight [] "bad" ⟨.defn, natT, .cn (.user "missing")⟩ = false := by decide
example : preflight ["bad"] "bad" ⟨.defn, natT, zeroT⟩ = false := by decide
-- Structural preflight alone cannot establish type correctness.
example : preflight [] "wrongType" ⟨.defn, natT, .sort 0⟩ = true := by decide
end SeedLeanFormal
#eval IO.println "SEEDLEAN07_FORMAL_FIXTURES_COMPLETE"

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


namespace SeedLeanFormal.Dependent080
set_option maxHeartbeats 8000000
-- identity
example : exactType [] 101 [] (.lam (.sort 0) (.lam (.var 0) (.var 0))) = (some (.pi (.sort 0) (.pi (.var 0) (.var 1)))) := by decide
-- polymorphic_identity
example : exactType [] 101 [] (.lam (.sort 1) (.lam (.var 0) (.var 0))) = (some (.pi (.sort 1) (.pi (.var 0) (.var 1)))) := by decide
-- dependent_pi
example : exactType [] 101 [] (.pi (.sort 1) (.pi (.var 0) (.var 1))) = (some (.sort 2)) := by decide
-- impredicative_pi
example : exactType [] 101 [] (.pi (.sort 0) (.pi (.var 0) (.var 1))) = (some (.sort 0)) := by decide
-- instantiate_type
example : exactType [] 101 [] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) = (some (.pi (.cn .nat) (.cn .nat))) := by decide
-- instantiate_value
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- tail_context_inner
example : exactType [] 101 [(.var 0), (.sort 1)] (.var 0) = (some (.var 1)) := by decide
-- tail_context_outer
example : exactType [] 101 [(.var 0), (.sort 1)] (.var 1) = (some (.sort 1)) := by decide
-- same_depth_nat
example : exactType [] 101 [(.cn .nat)] (.var 0) = (some (.cn .nat)) := by decide
-- same_depth_universe
example : exactType [] 101 [(.sort 1)] (.var 0) = (some (.sort 1)) := by decide
-- scoped_but_not_welltyped_context
example : exactType [] 101 [(.cn .zero)] (.var 0) = (some (.cn .zero)) := by decide
-- dependent_outer_subst
example : exactType [] 101 [(.sort 1)] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.var 0)) = (some (.pi (.var 0) (.var 1))) := by decide
-- primitive_rec_u0
example : exactType [] 101 [] (.cn (.natRec 0)) = (some (.pi (.pi (.cn .nat) (.sort 0)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0))))))) := by decide
-- primitive_rec_u2
example : exactType [] 101 [] (.cn (.natRec 2)) = (some (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0))))))) := by decide
-- conversion_needed
example : exactType [] 101 [] (.app (.lam (.app (.lam (.sort 1) (.var 0)) (.cn .nat)) (.var 0)) (.cn .zero)) = none := by decide
-- nonfunction
example : exactType [] 101 [] (.app (.cn .zero) (.cn .zero)) = none := by decide
-- wrong_domain
example : exactType [] 101 [] (.app (.cn .succ) (.cn .nat)) = none := by decide
-- unknown_constant
example : exactType [] 101 [] (.cn (.user "missing")) = none := by decide
-- fuel_zero
example : exactType [] 0 [] (.cn .zero) = none := by decide
-- fuel_too_small
example : exactType [] 1 [] (.app (.cn .succ) (.cn .zero)) = none := by decide
-- fuel_exact
example : exactType [] 2 [] (.app (.cn .succ) (.cn .zero)) = (some (.cn .nat)) := by decide
-- prefix_const_before
example : exactType [] 101 [] (.cn (.user "base")) = none := by decide
-- prefix_const_after
example : exactType [("base", ⟨.defn, (.cn .nat), (.cn .zero)⟩)] 101 [] (.cn (.user "base")) = (some (.cn .nat)) := by decide
-- poly_101_0
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .succ) (.cn .zero)))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))) := by decide
-- poly_101_1
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.cn .zero))) = (some (.cn .nat)) := by decide
-- poly_101_2
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1))))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_101_3
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_101_4
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.var 0))))) = (some (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_101_5
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) = (some (.cn .nat)) := by decide
-- poly_101_6
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_101_7
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_102_0
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) = (some (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_102_1
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.var 0))))))) = (some (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) := by decide
-- poly_102_2
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_102_3
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_102_4
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.var 0) (.cn .zero)))) (.cn .zero))) = (some (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- poly_102_5
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0))))) = (some (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- poly_102_6
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.app (.app (.lam (.cn .nat) (.lam (.cn .nat) (.var 1))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))))) = (some (.cn .nat)) := by decide
-- poly_102_7
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_103_0
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ)))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_103_1
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.cn .succ))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.var 0))))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_103_2
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero))))) (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) = (some (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_103_3
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_103_4
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))))) = (some (.pi (.cn .nat) (.cn .nat))) := by decide
-- poly_103_5
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero))))) = (some (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_103_6
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) := by decide
-- poly_103_7
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero))) = (some (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) := by decide
-- poly_104_0
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) := by decide
-- poly_104_1
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))))) = (some (.cn .nat)) := by decide
-- poly_104_2
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0))))) = (some (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_104_3
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 2))) (.lam (.cn .nat) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_104_4
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_104_5
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.app (.lam (.cn .nat) (.var 0)) (.app (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .zero))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0))))))) = (some (.cn .nat)) := by decide
-- poly_104_6
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_104_7
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.cn .nat) (.app (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))))) = (some (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_105_0
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_105_1
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) := by decide
-- poly_105_2
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) = (some (.pi (.cn .nat) (.cn .nat))) := by decide
-- poly_105_3
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_105_4
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_105_5
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_105_6
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.cn .nat) (.var 0)))))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_105_7
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_106_0
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 2)))) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_106_1
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .zero))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_106_2
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_106_3
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) = (some (.pi (.cn .nat) (.cn .nat))) := by decide
-- poly_106_4
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_106_5
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 0)) (.app (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.var 0))))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) := by decide
-- poly_106_6
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 0))))) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_106_7
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_107_0
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) = (some (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_107_1
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) = (some (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) := by decide
-- poly_107_2
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_107_3
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.lam (.cn .nat) (.cn .succ)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) = (some (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_107_4
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_107_5
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1))))) = (some (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_107_6
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.var 0))))) = (some (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- poly_107_7
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) = (some (.pi (.cn .nat) (.cn .nat))) := by decide
-- poly_108_0
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_108_1
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero))) = (some (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) := by decide
-- poly_108_2
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0)))) = (some (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- poly_108_3
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) = (some (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_108_4
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))))) = (some (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) := by decide
-- poly_108_5
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.cn .zero))) = (some (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- poly_108_6
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.lam (.cn .nat) (.cn .succ))) = (some (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- poly_108_7
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_109_0
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.var 1)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) = (some (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) := by decide
-- poly_109_1
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_109_2
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.app (.cn .succ) (.app (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .zero))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.cn .succ) (.cn .zero)))))) = (some (.cn .nat)) := by decide
-- poly_109_3
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) = (some (.cn .nat)) := by decide
-- poly_109_4
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))) = (some (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- poly_109_5
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.cn .nat) (.app (.app (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.var 3))) (.lam (.cn .nat) (.var 1))))))) = (some (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_109_6
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.app (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) = (some (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) := by decide
-- poly_109_7
example : exactType [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.cn .succ))) = (some (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) := by decide
-- identity_decl
example : exactCheck [] 101 "identity" ⟨.thm, (.pi (.sort 0) (.pi (.var 0) (.var 1))), (.lam (.sort 0) (.lam (.var 0) (.var 0)))⟩ = true := by decide
-- polymorphic_decl
example : exactCheck [] 101 "poly" ⟨.defn, (.pi (.sort 1) (.pi (.var 0) (.var 1))), (.lam (.sort 1) (.lam (.var 0) (.var 0)))⟩ = true := by decide
-- nat_decl
example : exactCheck [] 101 "base" ⟨.defn, (.cn .nat), (.cn .zero)⟩ = true := by decide
-- nonprop_theorem
example : exactCheck [] 101 "bad" ⟨.thm, (.cn .nat), (.cn .zero)⟩ = false := by decide
-- false_type
example : exactCheck [] 101 "bad" ⟨.defn, (.cn .nat), (.sort 1)⟩ = false := by decide
-- conversion_only_decl
example : exactCheck [] 101 "alias_use" ⟨.defn, (.cn .nat), (.app (.lam (.app (.lam (.sort 1) (.var 0)) (.cn .nat)) (.var 0)) (.cn .zero))⟩ = false := by decide
-- fuel_failure
example : exactCheck [] 1 "identity" ⟨.thm, (.pi (.sort 0) (.pi (.var 0) (.var 1))), (.lam (.sort 0) (.lam (.var 0) (.var 0)))⟩ = false := by decide
-- missing_prefix
example : exactCheck [] 101 "use" ⟨.defn, (.cn .nat), (.cn (.user "base"))⟩ = false := by decide
-- valid_prefix
example : exactCheck [("base", ⟨.defn, (.cn .nat), (.cn .zero)⟩)] 101 "use" ⟨.defn, (.cn .nat), (.cn (.user "base"))⟩ = true := by decide
-- duplicate_prefix
example : exactCheck [("base", ⟨.defn, (.cn .nat), (.cn .zero)⟩)] 101 "base" ⟨.defn, (.cn .nat), (.cn .zero)⟩ = false := by decide
end SeedLeanFormal.Dependent080
#eval IO.println "SEEDLEAN080_DEPENDENT_FIXTURES_COMPLETE"
