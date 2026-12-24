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

/-! Additive v0.8.1 specification. Native checking is required before claiming
these candidates as established. All original HasType and Conv rules are frozen. -/
namespace SeedLeanFormal
namespace Context081

open Dependent080
set_option autoImplicit false
set_option linter.unusedVariables false
-- Suppress style-only simp-argument lint, not kernel diagnostics.
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

-- Simultaneous substitution; images refer to the target ambient context.
-- d counts protected local binders. The input function is total.
def mapAt (sigma : Nat → Term) (d : Nat) : Term → Term
  | .sort u => .sort u
  | .cn c => .cn c
  | .var i => if i < d then .var i else lift d 0 (sigma (i-d))
  | .pi a b => .pi (mapAt sigma d a) (mapAt sigma (d+1) b)
  | .lam a b => .lam (mapAt sigma d a) (mapAt sigma (d+1) b)
  | .app f x => .app (mapAt sigma d f) (mapAt sigma d x)

theorem map_scope (sigma : Nat → Term) (t : Term) (n m d : Nat)
    (hi : ∀ i, i < n → Scoped m (sigma i))
    (h : Scoped (n+d) t) : Scoped (m+d) (mapAt sigma d t) := by
  induction t generalizing d with
  | sort u => trivial
  | cn c => trivial
  | var i =>
    simp only [Scoped] at h
    by_cases hb : i < d
    · simp only [mapAt, hb, ite_true, Scoped]
      omega
    · have hs := hi (i-d) (by omega)
      simpa only [mapAt, hb, ite_false] using lift_scope (sigma (i-d)) m d 0 hs
  | pi a b ia ib =>
    exact ⟨ia d h.1, ib (d+1) h.2⟩
  | lam a b ia ib =>
    exact ⟨ia d h.1, ib (d+1) h.2⟩
  | app f x ihf ix =>
    exact ⟨ihf d h.1, ix d h.2⟩

theorem map_above_scope (sigma : Nat → Term) (t : Term) (d : Nat)
    (h : Scoped d t) : mapAt sigma d t = t := by
  induction t generalizing d with
  | sort u => rfl
  | cn c => rfl
  | var i =>
    simp only [Scoped] at h
    simp [mapAt, h]
  | pi a b ia ib =>
    simp only [mapAt, ia d h.1, ib (d+1) h.2]
  | lam a b ia ib =>
    simp only [mapAt, ia d h.1, ib (d+1) h.2]
  | app f x ihf ix =>
    simp only [mapAt, ihf d h.1, ix d h.2]

theorem map_lift (t : Term) (a d : Nat) :
    mapAt (fun i => .var (i+a)) d t = lift a d t := by
  induction t generalizing d with
  | sort u => rfl
  | cn c => rfl
  | var i =>
    by_cases h : i < d
    · have h' : ¬ d ≤ i := by omega
      simp [mapAt, lift, h, h']
    · have h' : d ≤ i := by omega
      simp only [mapAt, h, ite_false, lift, Nat.zero_le, ite_true, h']
      congr 1 <;> omega
  | pi t b it ib => simp only [mapAt, lift, it d, ib (d+1)]
  | lam t b it ib => simp only [mapAt, lift, it d, ib (d+1)]
  | app f x ihf ix => simp only [mapAt, lift, ihf d, ix d]

theorem map_identity (t : Term) (d : Nat) :
    mapAt Term.var d t = t := by
  simpa only [Nat.add_zero, lift_zero] using map_lift t 0 d

def headImage (arg : Term) : Nat → Term
  | 0 => arg
  | i+1 => .var i

theorem map_head_subst (arg t : Term) (d : Nat) :
    mapAt (headImage arg) d t = subst arg d t := by
  induction t generalizing d with
  | sort u => rfl
  | cn c => rfl
  | var i =>
    by_cases h : i < d
    · have he : i ≠ d := by omega
      have hg : ¬ d < i := by omega
      simp [mapAt, subst, h, he, hg]
    · by_cases he : i = d
      · subst i
        simp [mapAt, subst, headImage]
      · have hg : d < i := by omega
        have hd : i-d = (i-d-1)+1 := by omega
        simp only [mapAt, h, ite_false, subst, he, hg, ite_true]
        rw [hd]
        simp only [headImage, lift, Nat.zero_le, ite_true]
        congr 1 <;> omega
  | pi a b ia ib => simp only [mapAt, subst, ia d, ib (d+1)]
  | lam a b ia ib => simp only [mapAt, subst, ia d, ib (d+1)]
  | app f x ihf ix => simp only [mapAt, subst, ihf d, ix d]

-- Genuine context weakening at the older tail. Existing variable indices
-- and lifted lookup types do not change. This is not head insertion.
theorem ctxLookup_append (g extra : Ctx) (i : Nat) (a : Term)
    (h : ctxLookup g i = some a) : ctxLookup (g ++ extra) i = some a := by
  induction g generalizing i with
  | nil => simp [ctxLookup] at h
  | cons b g ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih i h

theorem typing_tail_weakening (e : Env) (g extra : Ctx) (t a : Term)
    (ht : HasType e g t a) : HasType e (g ++ extra) t a := by
  induction ht with
  | sort g u => exact HasType.sort (g ++ extra) u
  | var g i a h => exact HasType.var (g ++ extra) i a (ctxLookup_append g extra i a h)
  | cn g c a h => exact HasType.cn (g ++ extra) c a h
  | pi ha hb ia ib => exact HasType.pi ia ib
  | lam ha hb ia ib => exact HasType.lam ia ib
  | app hf hx ihf ihx => exact HasType.app ihf ihx
  | conv ht hc hb it ib => exact HasType.conv it hc ib

theorem wellformed_tail_append (e : Env) (g extra : Ctx)
    (hg : WellFormedCtx e g) (he : WellFormedCtx e extra) :
    WellFormedCtx e (g ++ extra) := by
  induction hg with
  | empty => exact he
  | @push g a u hg ha ih =>
    exact WellFormedCtx.push ih (typing_tail_weakening e g extra a (.sort u) ha)

-- Inserting a fresh slot then substituting it away is the identity,
-- independently of the replacement. No normalization or typing premise.
theorem subst_lift_cancel (arg t : Term) (d : Nat) :
    subst arg d (lift 1 d t) = t := by
  induction t generalizing d with
  | sort u => rfl
  | cn c => rfl
  | var i =>
    by_cases h : d ≤ i
    · have he : i+1 ≠ d := by omega
      have hl : d < i+1 := by omega
      simp [lift, subst, h, he, hl]
    · have he : i ≠ d := by omega
      have hl : ¬ d < i := by omega
      simp [lift, subst, h, he, hl]
  | pi a b ia ib => simp only [lift, subst, ia d, ib (d+1)]
  | lam a b ia ib => simp only [lift, subst, ia d, ib (d+1)]
  | app f x ihf ix => simp only [lift, subst, ihf d, ix d]

-- Actual typed beta preservation for the identity body, including dependent
-- domain a in an arbitrary ambient context. No target recheck assumption.
theorem head_variable_beta (e : Env) (g : Ctx) (a x : Term) (u : Nat)
    (ha : HasType e g a (.sort u)) (hx : HasType e g x a) :
    TypedConversion e g (.app (.lam a (.var 0)) x) x a := by
  have hv : HasType e (a::g) (.var 0) (lift 1 0 a) := HasType.var (a::g) 0 a rfl
  have hr := HasType.app (HasType.lam ha hv) hx
  rw [subst_lift_cancel x a 0] at hr
  exact ⟨hr,hx,by simpa [subst, lift_zero] using Conv.beta a (.var 0) x⟩

-- Local constructor transport, not a global substitution lemma. In particular
-- the app commutation equation is an explicit obligation.
theorem map_sort (e : Env) (h : Ctx) (sigma : Nat → Term) (d u : Nat) :
    HasType e h (mapAt sigma d (.sort u)) (mapAt sigma d (.sort (u+1))) :=
  HasType.sort h u

theorem map_constant (e : Env) (h : Ctx) (sigma : Nat → Term) (d : Nat)
    (c : Constant) (a : Term) (hc : globalType e c = some a) (hs : Scoped 0 a) :
    HasType e h (mapAt sigma d (.cn c)) (mapAt sigma d a) := by
  rw [map_above_scope sigma a d (scope_mono a 0 d hs (Nat.zero_le d))]
  exact HasType.cn h c a hc

theorem map_pi (e : Env) (h : Ctx) (sigma : Nat → Term) (d u v : Nat)
    (a b : Term)
    (ha : HasType e h (mapAt sigma d a) (.sort u))
    (hb : HasType e (mapAt sigma d a::h) (mapAt sigma (d+1) b) (.sort v)) :
    HasType e h (mapAt sigma d (.pi a b)) (.sort (piLevel u v)) :=
  HasType.pi ha hb

theorem map_lam (e : Env) (h : Ctx) (sigma : Nat → Term) (d u : Nat)
    (a b t : Term)
    (ha : HasType e h (mapAt sigma d a) (.sort u))
    (hb : HasType e (mapAt sigma d a::h) (mapAt sigma (d+1) b)
       (mapAt sigma (d+1) t)) :
    HasType e h (mapAt sigma d (.lam a b)) (mapAt sigma d (.pi a t)) :=
  HasType.lam ha hb

theorem map_app (e : Env) (h : Ctx) (sigma : Nat → Term) (d : Nat)
    (f x a b : Term)
    (hf : HasType e h (mapAt sigma d f) (mapAt sigma d (.pi a b)))
    (hx : HasType e h (mapAt sigma d x) (mapAt sigma d a))
    (comm : mapAt sigma d (subst x 0 b) =
      subst (mapAt sigma d x) 0 (mapAt sigma (d+1) b)) :
    HasType e h (mapAt sigma d (.app f x)) (mapAt sigma d (subst x 0 b)) := by
  rw [comm]
  exact HasType.app hf hx

theorem map_conv (e : Env) (h : Ctx) (sigma : Nat → Term) (d u : Nat)
    (t a b : Term)
    (ht : HasType e h (mapAt sigma d t) (mapAt sigma d a))
    (hc : Conv e (mapAt sigma d a) (mapAt sigma d b))
    (hb : HasType e h (mapAt sigma d b) (.sort u)) :
    HasType e h (mapAt sigma d t) (mapAt sigma d b) :=
  HasType.conv ht hc hb

-- Executable checks are intentionally exact, with no normalization search.
def exactAt (e : Env) (fuel : Nat) (g : Ctx) (t a : Term) : Bool :=
  decide (exactType e fuel g t = some a)

theorem exactAt_sound (e : Env) (fuel : Nat) (g : Ctx) (t a : Term)
    (h : exactAt e fuel g t a = true) : HasType e g t a :=
  exact_infer_sound e fuel g t a (of_decide_eq_true h)

def exactForm (e : Env) (fuel : Nat) (g : Ctx) (a : Term) : Bool :=
  match exactType e fuel g a with
  | some (.sort _) => true
  | _ => false

theorem exactForm_sound (e : Env) (fuel : Nat) (g : Ctx) (a : Term)
    (h : exactForm e fuel g a = true) : ∃ u, HasType e g a (.sort u) := by
  cases ht : exactType e fuel g a with
  | none => simp [exactForm, ht] at h
  | some t =>
    cases t with
    | sort u => exact ⟨u, exact_infer_sound e fuel g a (.sort u) ht⟩
    | var i => simp [exactForm, ht] at h
    | cn c => simp [exactForm, ht] at h
    | pi a b => simp [exactForm, ht] at h
    | lam a b => simp [exactForm, ht] at h
    | app f x => simp [exactForm, ht] at h

def exactWF (e : Env) (fuel : Nat) : Ctx → Bool
  | [] => true
  | a::g => exactWF e fuel g && exactForm e fuel g a

theorem exactWF_sound (e : Env) (fuel : Nat) (g : Ctx)
    (h : exactWF e fuel g = true) : WellFormedCtx e g := by
  induction g with
  | nil => exact WellFormedCtx.empty
  | cons a g ih =>
    simp only [exactWF, Bool.and_eq_true] at h
    obtain ⟨u,hu⟩ := exactForm_sound e fuel g a h.2
    exact WellFormedCtx.push (ih h.1) hu

def imageFn (images : List Term) (i : Nat) : Term :=
  (ctxLookup images i).getD (.var i)

-- Tail-relative type at source index i is lifted into the full source first.
-- The entire simultaneous map is then applied to this full type.
def imageType (images : List Term) (i : Nat) (a : Term) : Term :=
  mapAt (imageFn images) 0 (lift (i+1) 0 a)

def ImagesTyped (e : Env) (g h : Ctx) (images : List Term) :
    Nat → List Term → Prop
  | _, [] => True
  | i, x::xs =>
    (∃ a, ctxLookup g i = some a ∧ HasType e h x (imageType images i a) ∧
      ∃ u, HasType e h (imageType images i a) (.sort u)) ∧
      ImagesTyped e g h images (i+1) xs

def checkImages (e : Env) (fuel : Nat) (g h : Ctx) (images : List Term) :
    Nat → List Term → Bool
  | _, [] => true
  | i, x::xs =>
    match ctxLookup g i with
    | none => false
    | some a => exactAt e fuel h x (imageType images i a) &&
      (exactForm e fuel h (imageType images i a) && checkImages e fuel g h images (i+1) xs)

theorem checkImages_sound (e : Env) (fuel : Nat) (g h : Ctx)
    (images xs : List Term) (i : Nat)
    (hc : checkImages e fuel g h images i xs = true) :
    ImagesTyped e g h images i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    cases hl : ctxLookup g i with
    | none => simp [checkImages, hl] at hc
    | some a =>
      simp only [checkImages, hl, Bool.and_eq_true] at hc
      exact ⟨⟨a, hl, exactAt_sound e fuel h x (imageType images i a) hc.1,
        exactForm_sound e fuel h (imageType images i a) hc.2.1⟩,
        ih (i+1) hc.2.2⟩

theorem checked_image_lookup (e : Env) (g h : Ctx) (images xs : List Term)
    (i j : Nat) (x a : Term)
    (ht : ImagesTyped e g h images i xs)
    (hx : ctxLookup xs j = some x)
    (ha : ctxLookup g (i+j) = some a) :
    HasType e h x (imageType images (i+j) a) := by
  induction xs generalizing i j with
  | nil => simp [ctxLookup] at hx
  | cons y ys ih =>
    cases j with
    | zero =>
      simp [ctxLookup] at hx
      subst x
      obtain ⟨b,hb,hv,hf⟩ := ht.1
      have he : b = a := by
        rw [Nat.add_zero] at ha
        rw [ha] at hb
        exact (Option.some.inj hb).symm
      subst b
      simpa only [Nat.add_zero] using hv
    | succ j =>
      have he : i + (j+1) = (i+1)+j := by omega
      rw [he] at ha ⊢
      exact ih (i+1) j ht.2 hx ha

-- A sufficient, decidable certificate contract for exact typed transport.
-- Target endpoint is checked: this is NOT a proof that all well-typed
-- substitutions preserve typing without rechecking.
def mapCheck (e : Env) (fuel : Nat) (g h : Ctx) (images : List Term)
    (t a : Term) : Bool :=
  exactWF e fuel g && (exactWF e fuel h &&
  (decide (images.length = g.length) &&
  (checkImages e fuel g h images 0 images &&
  (exactForm e fuel g a && (exactAt e fuel g t a &&
  (exactForm e fuel h (mapAt (imageFn images) 0 a) &&
   exactAt e fuel h (mapAt (imageFn images) 0 t) (mapAt (imageFn images) 0 a)))))))

structure MapEvidence (e : Env) (g h : Ctx) (images : List Term) (t a : Term) : Prop where
  sourceWF : WellFormedCtx e g
  targetWF : WellFormedCtx e h
  fullImages : images.length = g.length
  typedImages : ImagesTyped e g h images 0 images
  sourceForm : ∃ u, HasType e g a (.sort u)
  sourceTyping : HasType e g t a
  targetForm : ∃ u, HasType e h (mapAt (imageFn images) 0 a) (.sort u)
  targetTyping : HasType e h (mapAt (imageFn images) 0 t) (mapAt (imageFn images) 0 a)

theorem mapCheck_sound (e : Env) (fuel : Nat) (g h : Ctx) (images : List Term)
    (t a : Term) (hc : mapCheck e fuel g h images t a = true) :
    MapEvidence e g h images t a := by
  simp only [mapCheck, Bool.and_eq_true] at hc
  rcases hc with ⟨hg,hh,hl,hi,hf,ht,hf',ht'⟩
  exact ⟨exactWF_sound e fuel g hg, exactWF_sound e fuel h hh,
    of_decide_eq_true hl, checkImages_sound e fuel g h images images 0 hi,
    exactForm_sound e fuel g a hf, exactAt_sound e fuel g t a ht,
    exactForm_sound e fuel h _ hf', exactAt_sound e fuel h _ _ ht'⟩

theorem checked_map_variable (e : Env) (g h : Ctx) (images : List Term)
    (t a b x : Term) (i : Nat) (hm : MapEvidence e g h images t a)
    (hb : ctxLookup g i = some b) (hx : ctxLookup images i = some x) :
    HasType e h (mapAt (imageFn images) 0 (.var i)) (imageType images i b) := by
  have hv := checked_image_lookup e g h images images 0 i x b hm.typedImages hx
    (by simpa only [Nat.zero_add] using hb)
  simp only [Nat.zero_add] at hv
  simpa [mapAt, imageFn, hx, lift_zero] using hv

theorem checked_map_regularity (e : Env) (g h : Ctx) (images : List Term)
    (t a : Term) (hm : MapEvidence e g h images t a) :
    (∃ u, HasType e g a (.sort u)) ∧
    (∃ u, HasType e h (mapAt (imageFn images) 0 a) (.sort u)) :=
  ⟨hm.sourceForm,hm.targetForm⟩

theorem checked_map_scopes (e : Env) (g h : Ctx) (images : List Term)
    (t a : Term) (hm : MapEvidence e g h images t a) :
    Scoped g.length t ∧ Scoped g.length a ∧
    Scoped h.length (mapAt (imageFn images) 0 t) ∧
    Scoped h.length (mapAt (imageFn images) 0 a) := by
  obtain ⟨u,hu⟩ := hm.sourceForm
  obtain ⟨v,hv⟩ := hm.targetForm
  exact ⟨typing_term_scope e g _ _ hm.sourceTyping, typing_term_scope e g _ _ hu,
    typing_term_scope e h _ _ hm.targetTyping, typing_term_scope e h _ _ hv⟩

-- A direct exact head-beta certificate. A successful check witnesses the
-- redex and contractum at the same substituted result type.
def betaCheck (e : Env) (fuel : Nat) (g : Ctx) (a b t x : Term) : Bool :=
  exactWF e fuel g && (exactForm e fuel g a &&
  (exactAt e fuel g x a && (exactAt e fuel (a::g) b t &&
  (exactForm e fuel (a::g) t &&
  (exactForm e fuel g (subst x 0 t) &&
   exactAt e fuel g (subst x 0 b) (subst x 0 t))))))

theorem betaCheck_sound (e : Env) (fuel : Nat) (g : Ctx) (a b t x : Term)
    (hc : betaCheck e fuel g a b t x = true) :
    TypedConversion e g (.app (.lam a b) x) (subst x 0 b) (subst x 0 t) := by
  simp only [betaCheck, Bool.and_eq_true] at hc
  rcases hc with ⟨hg,ha,hx,hb,ht,hf,hr⟩
  obtain ⟨u,hu⟩ := exactForm_sound e fuel g a ha
  exact ⟨HasType.app (HasType.lam hu (exactAt_sound e fuel (a::g) b t hb))
      (exactAt_sound e fuel g x a hx),
    exactAt_sound e fuel g (subst x 0 b) (subst x 0 t) hr,
    Conv.beta a b x⟩

-- Scope alone does not license a context or a typed substitution image.
theorem scoped_bad_context :
    ContextScoped [zeroT] ∧ HasType [] [zeroT] (.var 0) zeroT ∧
      exactWF [] 101 [zeroT] = false := by
  constructor
  · exact ⟨trivial,trivial⟩
  constructor
  · exact HasType.var [zeroT] 0 zeroT rfl
  · decide

theorem wrong_typed_image :
    mapCheck [] 101 [natT] [] [natT] (.var 0) natT = false := by decide

end Context081
end SeedLeanFormal


#print axioms SeedLeanFormal.Context081.map_scope
#print axioms SeedLeanFormal.Context081.map_above_scope
#print axioms SeedLeanFormal.Context081.map_lift
#print axioms SeedLeanFormal.Context081.map_identity
#print axioms SeedLeanFormal.Context081.map_head_subst
#print axioms SeedLeanFormal.Context081.ctxLookup_append
#print axioms SeedLeanFormal.Context081.typing_tail_weakening
#print axioms SeedLeanFormal.Context081.wellformed_tail_append
#print axioms SeedLeanFormal.Context081.subst_lift_cancel
#print axioms SeedLeanFormal.Context081.head_variable_beta
#print axioms SeedLeanFormal.Context081.map_sort
#print axioms SeedLeanFormal.Context081.map_constant
#print axioms SeedLeanFormal.Context081.map_pi
#print axioms SeedLeanFormal.Context081.map_lam
#print axioms SeedLeanFormal.Context081.map_app
#print axioms SeedLeanFormal.Context081.map_conv
#print axioms SeedLeanFormal.Context081.exactAt_sound
#print axioms SeedLeanFormal.Context081.exactForm_sound
#print axioms SeedLeanFormal.Context081.exactWF_sound
#print axioms SeedLeanFormal.Context081.checkImages_sound
#print axioms SeedLeanFormal.Context081.checked_image_lookup
#print axioms SeedLeanFormal.Context081.mapCheck_sound
#print axioms SeedLeanFormal.Context081.checked_map_variable
#print axioms SeedLeanFormal.Context081.checked_map_regularity
#print axioms SeedLeanFormal.Context081.checked_map_scopes
#print axioms SeedLeanFormal.Context081.betaCheck_sound
#print axioms SeedLeanFormal.Context081.scoped_bad_context
#print axioms SeedLeanFormal.Context081.wrong_typed_image
#eval IO.println "SEEDLEAN081_CONTEXT_SPEC_COMPLETE"


namespace SeedLeanFormal.Context081
set_option maxHeartbeats 8000000
-- dependent_close
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- dependent_open
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.cn .nat)] [(.var 0), (.cn .nat)] (.lam (.var 1) (.var 1)) (.pi (.var 1) (.var 2)) = true := by decide
-- dependent_weakening
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.cn .nat), (.var 0), (.sort 1)] [(.var 1), (.var 2)] (.var 0) (.var 1) = true := by decide
-- exchange
example : mapCheck [] 101 [(.cn .nat), (.sort 1)] [(.sort 1), (.cn .nat)] [(.var 1), (.var 0)] (.var 0) (.cn .nat) = true := by decide
-- contraction
example : mapCheck [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat)] [(.var 0), (.var 0)] (.app (.cn .succ) (.var 1)) (.cn .nat) = true := by decide
-- identity_map
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.var 0), (.sort 1)] [(.var 0), (.var 1)] (.var 0) (.var 1) = true := by decide
-- dependent_pi
example : mapCheck [] 101 [(.sort 1)] [] [(.cn .nat)] (.pi (.var 0) (.var 1)) (.sort 1) = true := by decide
-- dependent_app
example : mapCheck [] 101 [(.sort 1)] [] [(.cn .nat)] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.var 0)) (.pi (.var 0) (.var 1)) = true := by decide
-- primitive_recursor
example : mapCheck [] 101 [] [(.cn .nat)] [] (.cn (.natRec 0)) (.pi (.pi (.cn .nat) (.sort 0)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) = true := by decide
-- beta_nat
example : betaCheck [] 101 [] (.cn .nat) (.app (.cn .succ) (.var 0)) (.cn .nat) (.cn .zero) = true := by decide
-- beta_dependent_type
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- beta_open_capture
example : betaCheck [] 101 [(.cn .nat)] (.cn .nat) (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (.var 0) = true := by decide
-- beta_nested_capture
example : betaCheck [] 101 [(.cn .nat)] (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.var 2))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.var 0) = true := by decide
-- beta_dependent_open
example : betaCheck [] 101 [(.sort 1)] (.var 0) (.var 0) (.var 1) (.var 1) = false := by decide
-- bad_scoped_context
example : mapCheck [] 101 [(.cn .zero)] [] [(.cn .zero)] (.var 0) (.cn .zero) = false := by decide
-- bad_image_type
example : mapCheck [] 101 [(.cn .nat)] [] [(.cn .nat)] (.var 0) (.cn .nat) = false := by decide
-- wrong_dependent_image
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .nat), (.cn .nat)] (.var 0) (.var 1) = false := by decide
-- unused_bad_image
example : mapCheck [] 101 [(.cn .nat)] [] [(.cn .nat)] (.cn .zero) (.cn .nat) = false := by decide
-- wrong_image_count
example : mapCheck [] 101 [(.cn .nat)] [] [] (.var 0) (.cn .nat) = false := by decide
-- extra_image
example : mapCheck [] 101 [] [] [(.cn .zero)] (.cn .zero) (.cn .nat) = false := by decide
-- wrong_source_type
example : mapCheck [] 101 [(.cn .nat)] [] [(.cn .zero)] (.var 0) (.sort 1) = false := by decide
-- conversion_boundary
example : mapCheck [] 101 [] [] [] (.app (.lam (.app (.lam (.sort 1) (.var 0)) (.cn .nat)) (.var 0)) (.cn .zero)) (.cn .nat) = false := by decide
-- wrong_beta_argument
example : betaCheck [] 101 [] (.cn .nat) (.var 0) (.cn .nat) (.cn .nat) = false := by decide
-- wrong_beta_type
example : betaCheck [] 101 [] (.cn .nat) (.var 0) (.sort 1) (.cn .zero) = false := by decide
-- seed_beta_101_0
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) = true := by decide
-- seed_map_101_0
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .succ) (.cn .zero))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] (.var 0) (.var 1) = true := by decide
-- seed_beta_101_1
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_101_1
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.cn .zero)), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_101_2
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_101_2
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_101_3
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_101_3
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_101_4
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_101_4
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.var 0)))), (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_101_5
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_101_5
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_102_0
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_102_0
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_102_1
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
-- seed_map_102_1
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.var 0)))))), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.var 1) = true := by decide
-- seed_beta_102_2
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_102_2
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_102_3
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_102_3
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_102_4
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) = true := by decide
-- seed_map_102_4
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.var 0) (.cn .zero)))) (.cn .zero)), (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))] (.var 0) (.var 1) = true := by decide
-- seed_beta_102_5
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) = true := by decide
-- seed_map_102_5
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0)))), (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))] (.var 0) (.var 1) = true := by decide
-- seed_beta_103_0
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_103_0
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_103_1
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_103_1
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.cn .succ))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.var 0)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_103_2
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_103_2
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero))))) (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))), (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_103_3
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_103_3
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_103_4
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.cn .nat) (.cn .nat)) = true := by decide
-- seed_map_103_4
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero)))), (.pi (.cn .nat) (.cn .nat))] (.var 0) (.var 1) = true := by decide
-- seed_beta_103_5
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_103_5
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_104_0
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
-- seed_map_104_0
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.var 1) = true := by decide
-- seed_beta_104_1
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_104_1
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_104_2
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_104_2
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0)))), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_104_3
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_104_3
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 2))) (.lam (.cn .nat) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_104_4
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_104_4
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_104_5
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_104_5
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.cn .nat) (.var 0)) (.app (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .zero))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))))), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_105_0
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_105_0
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_105_1
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = true := by decide
-- seed_map_105_1
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.var 0) (.var 1) = true := by decide
-- seed_beta_105_2
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.cn .nat) (.cn .nat)) = true := by decide
-- seed_map_105_2
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .succ), (.pi (.cn .nat) (.cn .nat))] (.var 0) (.var 1) = true := by decide
-- seed_beta_105_3
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_105_3
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_105_4
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_105_4
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_105_5
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_105_5
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_106_0
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_106_0
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 2)))) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_106_1
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_106_1
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .zero)), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_106_2
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_106_2
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_106_3
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.cn .nat) (.cn .nat)) = true := by decide
-- seed_map_106_3
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .succ), (.pi (.cn .nat) (.cn .nat))] (.var 0) (.var 1) = true := by decide
-- seed_beta_106_4
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_106_4
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_106_5
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = true := by decide
-- seed_map_106_5
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 0)) (.app (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.var 0)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.var 0) (.var 1) = true := by decide
-- seed_beta_107_0
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_107_0
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0))), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_107_1
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
-- seed_map_107_1
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.var 1) = true := by decide
-- seed_beta_107_2
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_107_2
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_107_3
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_107_3
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.lam (.cn .nat) (.cn .succ)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_107_4
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_107_4
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_107_5
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_107_5
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1)))), (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_108_0
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_108_0
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_108_1
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = true := by decide
-- seed_map_108_1
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.var 0) (.var 1) = true := by decide
-- seed_beta_108_2
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) = true := by decide
-- seed_map_108_2
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0))), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.var 0) (.var 1) = true := by decide
-- seed_beta_108_3
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_108_3
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- seed_beta_108_4
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
-- seed_map_108_4
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0))))), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.var 1) = true := by decide
-- seed_beta_108_5
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) = true := by decide
-- seed_map_108_5
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.cn .zero)), (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))] (.var 0) (.var 1) = true := by decide
-- seed_beta_109_0
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
-- seed_map_109_0
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.var 1)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.var 1) = true := by decide
-- seed_beta_109_1
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_109_1
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_109_2
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_109_2
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.app (.cn .succ) (.app (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .zero))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.cn .succ) (.cn .zero))))), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_109_3
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.cn .nat) = true := by decide
-- seed_map_109_3
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
-- seed_beta_109_4
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) = true := by decide
-- seed_map_109_4
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.var 0) (.var 1) = true := by decide
-- seed_beta_109_5
example : betaCheck [] 101 [] (.sort 1) (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
-- seed_map_109_5
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.lam (.cn .nat) (.app (.app (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.var 3))) (.lam (.cn .nat) (.var 1)))))), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
-- syntax 101/0
example : mapAt (imageFn [(.pi (.pi (.cn .zero) (.cn .nat)) (.pi (.app (.pi (.cn .nat) (.var 4)) (.cn .nat)) (.var 3))), (.pi (.cn .zero) (.cn .zero)), (.lam (.app (.lam (.app (.var 1) (.sort 2)) (.app (.var 3) (.var 0))) (.lam (.pi (.sort 0) (.sort 2)) (.pi (.var 0) (.cn .nat)))) (.sort 2))]) 0 (.app (.pi (.app (.cn .zero) (.lam (.app (.cn .nat) (.sort 1)) (.lam (.var 2) (.sort 1)))) (.lam (.lam (.pi (.cn .nat) (.sort 2)) (.app (.var 3) (.var 2))) (.lam (.pi (.var 3) (.cn .zero)) (.cn .zero)))) (.lam (.pi (.pi (.lam (.cn .zero) (.var 3)) (.pi (.sort 1) (.sort 2))) (.lam (.lam (.var 0) (.cn .nat)) (.lam (.cn .nat) (.var 4)))) (.lam (.app (.lam (.cn .nat) (.sort 2)) (.var 3)) (.app (.pi (.sort 1) (.sort 2)) (.lam (.var 1) (.var 2)))))) = (.app (.pi (.app (.cn .zero) (.lam (.app (.cn .nat) (.sort 1)) (.lam (.pi (.cn .zero) (.cn .zero)) (.sort 1)))) (.lam (.lam (.pi (.cn .nat) (.sort 2)) (.app (.pi (.cn .zero) (.cn .zero)) (.pi (.pi (.cn .zero) (.cn .nat)) (.pi (.app (.pi (.cn .nat) (.var 6)) (.cn .nat)) (.var 5))))) (.lam (.pi (.pi (.cn .zero) (.cn .zero)) (.cn .zero)) (.cn .zero)))) (.lam (.pi (.pi (.lam (.cn .zero) (.lam (.app (.lam (.app (.var 2) (.sort 2)) (.app (.var 4) (.var 0))) (.lam (.pi (.sort 0) (.sort 2)) (.pi (.var 0) (.cn .nat)))) (.sort 2))) (.pi (.sort 1) (.sort 2))) (.lam (.lam (.var 0) (.cn .nat)) (.lam (.cn .nat) (.pi (.cn .zero) (.cn .zero))))) (.lam (.app (.lam (.cn .nat) (.sort 2)) (.lam (.app (.lam (.app (.var 2) (.sort 2)) (.app (.var 4) (.var 0))) (.lam (.pi (.sort 0) (.sort 2)) (.pi (.var 0) (.cn .nat)))) (.sort 2))) (.app (.pi (.sort 1) (.sort 2)) (.lam (.var 1) (.var 2)))))) := by decide
-- syntax 101/1
example : mapAt (imageFn []) 0 (.sort 2) = (.sort 2) := by decide
-- syntax 101/2
example : mapAt (imageFn []) 0 (.lam (.app (.app (.pi (.app (.cn .nat) (.sort 1)) (.lam (.var 0) (.sort 0))) (.pi (.pi (.sort 2) (.sort 2)) (.lam (.var 0) (.cn .zero)))) (.app (.cn .zero) (.app (.app (.sort 1) (.cn .nat)) (.app (.sort 0) (.cn .nat))))) (.lam (.cn .nat) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.pi (.sort 0) (.sort 1))) (.app (.app (.cn .nat) (.sort 0)) (.pi (.sort 1) (.var 0)))))) = (.lam (.app (.app (.pi (.app (.cn .nat) (.sort 1)) (.lam (.var 0) (.sort 0))) (.pi (.pi (.sort 2) (.sort 2)) (.lam (.var 0) (.cn .zero)))) (.app (.cn .zero) (.app (.app (.sort 1) (.cn .nat)) (.app (.sort 0) (.cn .nat))))) (.lam (.cn .nat) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.pi (.sort 0) (.sort 1))) (.app (.app (.cn .nat) (.sort 0)) (.pi (.sort 1) (.var 0)))))) := by decide
-- syntax 101/3
example : mapAt (imageFn [(.pi (.app (.pi (.app (.var 0) (.cn .nat)) (.sort 0)) (.sort 1)) (.pi (.cn .zero) (.pi (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.cn .zero)))))]) 0 (.lam (.app (.pi (.app (.pi (.sort 2) (.sort 0)) (.var 0)) (.app (.app (.sort 2) (.sort 0)) (.app (.sort 0) (.var 1)))) (.var 0)) (.lam (.pi (.cn .nat) (.pi (.pi (.sort 0) (.sort 1)) (.app (.cn .nat) (.sort 1)))) (.pi (.var 1) (.app (.app (.cn .nat) (.cn .zero)) (.pi (.sort 0) (.cn .zero)))))) = (.lam (.app (.pi (.app (.pi (.sort 2) (.sort 0)) (.pi (.app (.pi (.app (.var 0) (.cn .nat)) (.sort 0)) (.sort 1)) (.pi (.cn .zero) (.pi (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.cn .zero)))))) (.app (.app (.sort 2) (.sort 0)) (.app (.sort 0) (.pi (.app (.pi (.app (.var 1) (.cn .nat)) (.sort 0)) (.sort 1)) (.pi (.cn .zero) (.pi (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.cn .zero)))))))) (.pi (.app (.pi (.app (.var 0) (.cn .nat)) (.sort 0)) (.sort 1)) (.pi (.cn .zero) (.pi (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.cn .zero)))))) (.lam (.pi (.cn .nat) (.pi (.pi (.sort 0) (.sort 1)) (.app (.cn .nat) (.sort 1)))) (.pi (.var 1) (.app (.app (.cn .nat) (.cn .zero)) (.pi (.sort 0) (.cn .zero)))))) := by decide
-- syntax 101/4
example : mapAt (imageFn [(.lam (.app (.lam (.lam (.cn .nat) (.sort 1)) (.cn .nat)) (.app (.lam (.cn .nat) (.sort 0)) (.cn .zero))) (.var 1)), (.pi (.app (.cn .zero) (.pi (.lam (.sort 1) (.cn .zero)) (.app (.cn .zero) (.sort 2)))) (.app (.lam (.lam (.sort 1) (.var 0)) (.sort 1)) (.lam (.lam (.sort 2) (.cn .nat)) (.app (.sort 1) (.cn .nat))))), (.cn .nat)]) 0 (.pi (.lam (.pi (.app (.pi (.var 0) (.sort 1)) (.app (.cn .nat) (.sort 2))) (.app (.cn .nat) (.var 2))) (.lam (.lam (.var 3) (.pi (.var 3) (.sort 0))) (.app (.sort 2) (.lam (.cn .zero) (.sort 1))))) (.cn .zero)) = (.pi (.lam (.pi (.app (.pi (.lam (.app (.lam (.lam (.cn .nat) (.sort 1)) (.cn .nat)) (.app (.lam (.cn .nat) (.sort 0)) (.cn .zero))) (.var 1)) (.sort 1)) (.app (.cn .nat) (.sort 2))) (.app (.cn .nat) (.pi (.app (.cn .zero) (.pi (.lam (.sort 1) (.cn .zero)) (.app (.cn .zero) (.sort 2)))) (.app (.lam (.lam (.sort 1) (.var 0)) (.sort 1)) (.lam (.lam (.sort 2) (.cn .nat)) (.app (.sort 1) (.cn .nat))))))) (.lam (.lam (.cn .nat) (.pi (.pi (.app (.cn .zero) (.pi (.lam (.sort 1) (.cn .zero)) (.app (.cn .zero) (.sort 2)))) (.app (.lam (.lam (.sort 1) (.var 0)) (.sort 1)) (.lam (.lam (.sort 2) (.cn .nat)) (.app (.sort 1) (.cn .nat))))) (.sort 0))) (.app (.sort 2) (.lam (.cn .zero) (.sort 1))))) (.cn .zero)) := by decide
-- syntax 101/5
example : mapAt (imageFn [(.app (.lam (.cn .zero) (.lam (.lam (.var 1) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.pi (.pi (.app (.cn .nat) (.sort 1)) (.cn .zero)) (.cn .zero))), (.lam (.app (.lam (.app (.cn .zero) (.var 0)) (.lam (.var 1) (.cn .nat))) (.lam (.var 0) (.cn .nat))) (.lam (.app (.pi (.cn .nat) (.cn .zero)) (.var 1)) (.cn .nat))), (.lam (.pi (.lam (.sort 1) (.sort 2)) (.var 0)) (.var 1))]) 0 (.pi (.pi (.app (.pi (.pi (.sort 0) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.lam (.app (.cn .zero) (.var 0)) (.lam (.cn .zero) (.var 3)))) (.app (.var 0) (.lam (.pi (.sort 1) (.cn .nat)) (.lam (.cn .nat) (.sort 2))))) (.app (.pi (.pi (.cn .zero) (.cn .nat)) (.lam (.pi (.cn .zero) (.cn .nat)) (.pi (.sort 0) (.var 1)))) (.lam (.pi (.pi (.var 1) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))) (.app (.sort 2) (.lam (.var 4) (.var 3)))))) = (.pi (.pi (.app (.pi (.pi (.sort 0) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.lam (.app (.cn .zero) (.app (.lam (.cn .zero) (.lam (.lam (.var 1) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.pi (.pi (.app (.cn .nat) (.sort 1)) (.cn .zero)) (.cn .zero)))) (.lam (.cn .zero) (.lam (.app (.lam (.app (.cn .zero) (.var 2)) (.lam (.var 3) (.cn .nat))) (.lam (.var 2) (.cn .nat))) (.lam (.app (.pi (.cn .nat) (.cn .zero)) (.var 3)) (.cn .nat)))))) (.app (.var 0) (.lam (.pi (.sort 1) (.cn .nat)) (.lam (.cn .nat) (.sort 2))))) (.app (.pi (.pi (.cn .zero) (.cn .nat)) (.lam (.pi (.cn .zero) (.cn .nat)) (.pi (.sort 0) (.var 1)))) (.lam (.pi (.pi (.app (.lam (.cn .zero) (.lam (.lam (.var 2) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.pi (.pi (.app (.cn .nat) (.sort 1)) (.cn .zero)) (.cn .zero))) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))) (.app (.sort 2) (.lam (.lam (.pi (.lam (.sort 1) (.sort 2)) (.var 0)) (.var 3)) (.app (.lam (.cn .zero) (.lam (.lam (.var 4) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.pi (.pi (.app (.cn .nat) (.sort 1)) (.cn .zero)) (.cn .zero)))))))) := by decide
-- syntax 101/6
example : mapAt (imageFn [(.sort 1), (.app (.lam (.sort 2) (.pi (.sort 1) (.lam (.var 0) (.cn .nat)))) (.app (.sort 2) (.lam (.lam (.cn .nat) (.var 0)) (.sort 0))))]) 0 (.cn .nat) = (.cn .nat) := by decide
-- syntax 101/7
example : mapAt (imageFn [(.app (.app (.lam (.app (.sort 1) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.var 2) (.sort 2)) (.lam (.sort 2) (.var 0)))) (.sort 0)), (.pi (.app (.cn .zero) (.lam (.var 0) (.app (.cn .zero) (.var 2)))) (.app (.lam (.var 5) (.pi (.cn .zero) (.var 7))) (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))))), (.lam (.lam (.app (.lam (.sort 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.app (.sort 0) (.sort 0))) (.app (.pi (.lam (.var 5) (.cn .nat)) (.pi (.sort 0) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 0)) (.var 2)))), (.app (.lam (.sort 2) (.app (.pi (.sort 1) (.cn .nat)) (.cn .nat))) (.cn .nat)), (.sort 1)]) 0 (.pi (.var 1) (.pi (.app (.lam (.lam (.cn .nat) (.var 3)) (.lam (.var 6) (.cn .nat))) (.sort 1)) (.app (.lam (.pi (.cn .zero) (.var 3)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 1))))) = (.pi (.pi (.app (.cn .zero) (.lam (.var 0) (.app (.cn .zero) (.var 2)))) (.app (.lam (.var 5) (.pi (.cn .zero) (.var 7))) (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))))) (.pi (.app (.lam (.lam (.cn .nat) (.pi (.app (.cn .zero) (.lam (.var 2) (.app (.cn .zero) (.var 4)))) (.app (.lam (.var 7) (.pi (.cn .zero) (.var 9))) (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat)))))) (.lam (.sort 1) (.cn .nat))) (.sort 1)) (.app (.lam (.pi (.cn .zero) (.app (.app (.lam (.app (.sort 1) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.var 5) (.sort 2)) (.lam (.sort 2) (.var 0)))) (.sort 0))) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 1))))) := by decide
-- syntax 102/0
example : mapAt (imageFn [(.app (.pi (.lam (.lam (.cn .zero) (.cn .nat)) (.pi (.var 1) (.cn .nat))) (.pi (.pi (.cn .zero) (.cn .zero)) (.pi (.cn .zero) (.cn .nat)))) (.lam (.pi (.pi (.cn .zero) (.sort 2)) (.pi (.cn .zero) (.sort 0))) (.pi (.app (.sort 1) (.var 4)) (.lam (.cn .zero) (.var 1))))), (.cn .zero), (.pi (.app (.pi (.app (.var 4) (.var 1)) (.pi (.sort 1) (.cn .nat))) (.app (.app (.cn .nat) (.sort 0)) (.pi (.sort 2) (.cn .nat)))) (.pi (.pi (.app (.var 1) (.cn .zero)) (.lam (.sort 1) (.cn .nat))) (.var 6))), (.app (.app (.app (.sort 1) (.cn .zero)) (.app (.lam (.cn .zero) (.cn .nat)) (.app (.var 4) (.cn .nat)))) (.cn .zero))]) 0 (.pi (.sort 0) (.lam (.app (.lam (.app (.cn .nat) (.var 0)) (.lam (.sort 2) (.var 2))) (.cn .zero)) (.sort 1))) = (.pi (.sort 0) (.lam (.app (.lam (.app (.cn .nat) (.var 0)) (.lam (.sort 2) (.var 2))) (.cn .zero)) (.sort 1))) := by decide
-- syntax 102/1
example : mapAt (imageFn []) 0 (.pi (.lam (.sort 0) (.lam (.pi (.lam (.sort 1) (.cn .zero)) (.pi (.cn .zero) (.cn .nat))) (.app (.var 1) (.app (.cn .zero) (.cn .nat))))) (.app (.lam (.app (.lam (.cn .nat) (.sort 2)) (.pi (.var 0) (.cn .nat))) (.lam (.lam (.sort 2) (.cn .nat)) (.var 2))) (.pi (.lam (.pi (.cn .nat) (.var 1)) (.cn .zero)) (.app (.var 0) (.lam (.cn .nat) (.cn .nat)))))) = (.pi (.lam (.sort 0) (.lam (.pi (.lam (.sort 1) (.cn .zero)) (.pi (.cn .zero) (.cn .nat))) (.app (.var 1) (.app (.cn .zero) (.cn .nat))))) (.app (.lam (.app (.lam (.cn .nat) (.sort 2)) (.pi (.var 0) (.cn .nat))) (.lam (.lam (.sort 2) (.cn .nat)) (.var 2))) (.pi (.lam (.pi (.cn .nat) (.var 1)) (.cn .zero)) (.app (.var 0) (.lam (.cn .nat) (.cn .nat)))))) := by decide
-- syntax 102/2
example : mapAt (imageFn []) 0 (.pi (.cn .nat) (.app (.lam (.app (.var 0) (.pi (.sort 1) (.cn .zero))) (.lam (.cn .zero) (.lam (.cn .nat) (.cn .zero)))) (.cn .zero))) = (.pi (.cn .nat) (.app (.lam (.app (.var 0) (.pi (.sort 1) (.cn .zero))) (.lam (.cn .zero) (.lam (.cn .nat) (.cn .zero)))) (.cn .zero))) := by decide
-- syntax 102/3
example : mapAt (imageFn [(.pi (.app (.cn .nat) (.lam (.lam (.sort 2) (.cn .nat)) (.pi (.cn .zero) (.cn .zero)))) (.app (.cn .nat) (.app (.pi (.sort 1) (.cn .zero)) (.var 2)))), (.pi (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.pi (.sort 1) (.var 2))) (.lam (.lam (.var 0) (.cn .zero)) (.pi (.var 3) (.cn .nat)))) (.app (.pi (.lam (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .nat))) (.sort 1))), (.pi (.pi (.cn .nat) (.lam (.pi (.var 1) (.cn .nat)) (.pi (.cn .zero) (.cn .nat)))) (.pi (.app (.app (.var 2) (.cn .zero)) (.app (.cn .zero) (.cn .nat))) (.pi (.app (.sort 0) (.cn .zero)) (.lam (.cn .nat) (.var 3))))), (.pi (.sort 0) (.lam (.lam (.pi (.cn .zero) (.cn .nat)) (.lam (.sort 0) (.cn .zero))) (.cn .nat))), (.app (.pi (.cn .zero) (.app (.app (.sort 1) (.sort 1)) (.pi (.var 0) (.var 0)))) (.cn .nat))]) 0 (.var 1) = (.pi (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.pi (.sort 1) (.var 2))) (.lam (.lam (.var 0) (.cn .zero)) (.pi (.var 3) (.cn .nat)))) (.app (.pi (.lam (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .nat))) (.sort 1))) := by decide
-- syntax 102/4
example : mapAt (imageFn [(.app (.lam (.pi (.lam (.sort 2) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.lam (.cn .nat) (.cn .zero))) (.cn .nat))]) 0 (.var 0) = (.app (.lam (.pi (.lam (.sort 2) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.lam (.cn .nat) (.cn .zero))) (.cn .nat)) := by decide
-- syntax 102/5
example : mapAt (imageFn [(.cn .zero), (.cn .zero), (.app (.var 1) (.app (.app (.lam (.cn .zero) (.cn .zero)) (.cn .nat)) (.pi (.app (.cn .nat) (.sort 2)) (.pi (.var 3) (.sort 2))))), (.pi (.cn .nat) (.app (.pi (.pi (.sort 2) (.cn .nat)) (.app (.var 1) (.cn .nat))) (.lam (.lam (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.var 2)))))]) 0 (.app (.pi (.pi (.lam (.pi (.sort 1) (.sort 2)) (.pi (.var 4) (.sort 2))) (.sort 1)) (.app (.sort 1) (.cn .nat))) (.lam (.app (.lam (.lam (.sort 2) (.cn .nat)) (.pi (.sort 2) (.cn .zero))) (.sort 2)) (.app (.app (.app (.cn .zero) (.cn .nat)) (.var 1)) (.var 0)))) = (.app (.pi (.pi (.lam (.pi (.sort 1) (.sort 2)) (.pi (.pi (.cn .nat) (.app (.pi (.pi (.sort 2) (.cn .nat)) (.app (.var 1) (.cn .nat))) (.lam (.lam (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.var 2))))) (.sort 2))) (.sort 1)) (.app (.sort 1) (.cn .nat))) (.lam (.app (.lam (.lam (.sort 2) (.cn .nat)) (.pi (.sort 2) (.cn .zero))) (.sort 2)) (.app (.app (.app (.cn .zero) (.cn .nat)) (.cn .zero)) (.var 0)))) := by decide
-- syntax 102/6
example : mapAt (imageFn [(.pi (.app (.app (.cn .zero) (.cn .zero)) (.app (.app (.var 1) (.cn .zero)) (.lam (.cn .nat) (.sort 1)))) (.cn .nat)), (.pi (.cn .nat) (.pi (.pi (.app (.sort 1) (.cn .zero)) (.var 5)) (.pi (.pi (.var 1) (.cn .zero)) (.var 0)))), (.lam (.app (.lam (.app (.sort 0) (.cn .zero)) (.sort 1)) (.app (.app (.cn .nat) (.cn .zero)) (.cn .nat))) (.pi (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.cn .zero) (.cn .zero))) (.app (.cn .nat) (.var 0)))), (.lam (.pi (.pi (.app (.cn .zero) (.sort 0)) (.app (.cn .nat) (.cn .zero))) (.app (.pi (.cn .zero) (.sort 2)) (.pi (.cn .zero) (.var 0)))) (.app (.pi (.pi (.cn .zero) (.cn .nat)) (.app (.var 2) (.cn .nat))) (.app (.pi (.var 5) (.cn .nat)) (.var 0))))]) 0 (.pi (.lam (.app (.cn .zero) (.lam (.lam (.cn .zero) (.var 4)) (.cn .nat))) (.app (.app (.app (.sort 0) (.var 0)) (.app (.var 3) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.var 5))))) (.lam (.pi (.app (.app (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.sort 2))) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))) (.sort 2))) = (.pi (.lam (.app (.cn .zero) (.lam (.lam (.cn .zero) (.lam (.pi (.pi (.app (.cn .zero) (.sort 0)) (.app (.cn .nat) (.cn .zero))) (.app (.pi (.cn .zero) (.sort 2)) (.pi (.cn .zero) (.var 0)))) (.app (.pi (.pi (.cn .zero) (.cn .nat)) (.app (.var 3) (.cn .nat))) (.app (.pi (.var 6) (.cn .nat)) (.var 0))))) (.cn .nat))) (.app (.app (.app (.sort 0) (.var 0)) (.app (.lam (.app (.lam (.app (.sort 0) (.cn .zero)) (.sort 1)) (.app (.app (.cn .nat) (.cn .zero)) (.cn .nat))) (.pi (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.cn .zero) (.cn .zero))) (.app (.cn .nat) (.var 0)))) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.lam (.app (.lam (.app (.sort 0) (.cn .zero)) (.sort 1)) (.app (.app (.cn .nat) (.cn .zero)) (.cn .nat))) (.pi (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.cn .zero) (.cn .zero))) (.app (.cn .nat) (.var 0)))))))) (.lam (.pi (.app (.app (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.sort 2))) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))) (.sort 2))) := by decide
-- syntax 102/7
example : mapAt (imageFn [(.pi (.cn .zero) (.app (.lam (.pi (.cn .zero) (.cn .nat)) (.app (.sort 1) (.sort 0))) (.app (.app (.sort 0) (.var 2)) (.app (.cn .zero) (.sort 1))))), (.lam (.app (.pi (.app (.cn .nat) (.var 2)) (.pi (.var 4) (.cn .nat))) (.pi (.lam (.sort 1) (.sort 1)) (.lam (.cn .nat) (.sort 0)))) (.lam (.pi (.app (.sort 1) (.cn .zero)) (.app (.cn .zero) (.var 4))) (.lam (.app (.cn .nat) (.var 6)) (.app (.cn .nat) (.var 5)))))]) 0 (.pi (.lam (.lam (.cn .nat) (.lam (.app (.var 2) (.var 2)) (.app (.cn .zero) (.var 1)))) (.pi (.lam (.pi (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.app (.cn .zero) (.sort 0))))) (.cn .zero)) = (.pi (.lam (.lam (.cn .nat) (.lam (.app (.lam (.app (.pi (.app (.cn .nat) (.var 3)) (.pi (.var 5) (.cn .nat))) (.pi (.lam (.sort 1) (.sort 1)) (.lam (.cn .nat) (.sort 0)))) (.lam (.pi (.app (.sort 1) (.cn .zero)) (.app (.cn .zero) (.var 5))) (.lam (.app (.cn .nat) (.var 7)) (.app (.cn .nat) (.var 6))))) (.lam (.app (.pi (.app (.cn .nat) (.var 3)) (.pi (.var 5) (.cn .nat))) (.pi (.lam (.sort 1) (.sort 1)) (.lam (.cn .nat) (.sort 0)))) (.lam (.pi (.app (.sort 1) (.cn .zero)) (.app (.cn .zero) (.var 5))) (.lam (.app (.cn .nat) (.var 7)) (.app (.cn .nat) (.var 6)))))) (.app (.cn .zero) (.var 1)))) (.pi (.lam (.pi (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.app (.cn .zero) (.sort 0))))) (.cn .zero)) := by decide
-- syntax 103/0
example : mapAt (imageFn []) 0 (.lam (.app (.app (.app (.app (.sort 1) (.sort 1)) (.sort 0)) (.pi (.app (.sort 1) (.cn .zero)) (.app (.var 0) (.sort 1)))) (.cn .nat)) (.pi (.pi (.sort 1) (.cn .nat)) (.app (.cn .nat) (.sort 2)))) = (.lam (.app (.app (.app (.app (.sort 1) (.sort 1)) (.sort 0)) (.pi (.app (.sort 1) (.cn .zero)) (.app (.var 0) (.sort 1)))) (.cn .nat)) (.pi (.pi (.sort 1) (.cn .nat)) (.app (.cn .nat) (.sort 2)))) := by decide
-- syntax 103/1
example : mapAt (imageFn [(.sort 0), (.var 1), (.pi (.app (.pi (.var 0) (.app (.var 1) (.cn .nat))) (.sort 0)) (.cn .nat))]) 0 (.lam (.lam (.app (.lam (.pi (.cn .nat) (.sort 1)) (.pi (.var 2) (.sort 0))) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 2) (.cn .zero)))) (.pi (.lam (.pi (.cn .nat) (.var 4)) (.pi (.var 1) (.sort 0))) (.lam (.lam (.cn .nat) (.sort 2)) (.pi (.var 1) (.sort 1))))) (.sort 1)) = (.lam (.lam (.app (.lam (.pi (.cn .nat) (.sort 1)) (.pi (.var 2) (.sort 0))) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 2) (.cn .zero)))) (.pi (.lam (.pi (.cn .nat) (.pi (.app (.pi (.var 2) (.app (.var 3) (.cn .nat))) (.sort 0)) (.cn .nat))) (.pi (.var 1) (.sort 0))) (.lam (.lam (.cn .nat) (.sort 2)) (.pi (.var 1) (.sort 1))))) (.sort 1)) := by decide
-- syntax 103/2
example : mapAt (imageFn [(.app (.app (.lam (.cn .nat) (.pi (.var 5) (.cn .nat))) (.app (.app (.sort 1) (.var 4)) (.pi (.cn .nat) (.cn .zero)))) (.lam (.lam (.lam (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 2))))), (.lam (.app (.var 2) (.pi (.cn .nat) (.lam (.var 4) (.var 1)))) (.lam (.app (.lam (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.pi (.var 2) (.pi (.var 1) (.sort 1)))))]) 0 (.app (.app (.app (.lam (.cn .nat) (.app (.var 1) (.sort 1))) (.lam (.app (.cn .zero) (.sort 0)) (.lam (.sort 0) (.sort 1)))) (.pi (.cn .nat) (.lam (.app (.cn .zero) (.sort 1)) (.pi (.cn .zero) (.var 2))))) (.pi (.app (.app (.lam (.cn .zero) (.cn .nat)) (.sort 0)) (.app (.pi (.var 1) (.cn .zero)) (.lam (.var 1) (.sort 0)))) (.pi (.cn .nat) (.var 2)))) = (.app (.app (.app (.lam (.cn .nat) (.app (.app (.app (.lam (.cn .nat) (.pi (.var 6) (.cn .nat))) (.app (.app (.sort 1) (.var 5)) (.pi (.cn .nat) (.cn .zero)))) (.lam (.lam (.lam (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 2))))) (.sort 1))) (.lam (.app (.cn .zero) (.sort 0)) (.lam (.sort 0) (.sort 1)))) (.pi (.cn .nat) (.lam (.app (.cn .zero) (.sort 1)) (.pi (.cn .zero) (.var 2))))) (.pi (.app (.app (.lam (.cn .zero) (.cn .nat)) (.sort 0)) (.app (.pi (.lam (.app (.var 2) (.pi (.cn .nat) (.lam (.var 4) (.var 1)))) (.lam (.app (.lam (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.pi (.var 2) (.pi (.var 1) (.sort 1))))) (.cn .zero)) (.lam (.lam (.app (.var 2) (.pi (.cn .nat) (.lam (.var 4) (.var 1)))) (.lam (.app (.lam (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.pi (.var 2) (.pi (.var 1) (.sort 1))))) (.sort 0)))) (.pi (.cn .nat) (.app (.app (.lam (.cn .nat) (.pi (.var 7) (.cn .nat))) (.app (.app (.sort 1) (.var 6)) (.pi (.cn .nat) (.cn .zero)))) (.lam (.lam (.lam (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 2)))))))) := by decide
-- syntax 103/3
example : mapAt (imageFn []) 0 (.pi (.lam (.cn .zero) (.pi (.lam (.app (.var 0) (.cn .nat)) (.pi (.sort 2) (.var 2))) (.app (.var 0) (.app (.cn .zero) (.cn .nat))))) (.lam (.sort 2) (.app (.sort 0) (.pi (.pi (.cn .nat) (.cn .zero)) (.var 1))))) = (.pi (.lam (.cn .zero) (.pi (.lam (.app (.var 0) (.cn .nat)) (.pi (.sort 2) (.var 2))) (.app (.var 0) (.app (.cn .zero) (.cn .nat))))) (.lam (.sort 2) (.app (.sort 0) (.pi (.pi (.cn .nat) (.cn .zero)) (.var 1))))) := by decide
-- syntax 103/4
example : mapAt (imageFn [(.lam (.lam (.app (.cn .nat) (.app (.cn .zero) (.cn .zero))) (.pi (.pi (.cn .zero) (.cn .nat)) (.cn .nat))) (.pi (.lam (.pi (.cn .zero) (.sort 0)) (.pi (.sort 0) (.sort 1))) (.sort 0))), (.app (.app (.pi (.pi (.var 3) (.cn .zero)) (.app (.cn .nat) (.sort 1))) (.pi (.app (.cn .zero) (.sort 1)) (.app (.cn .nat) (.sort 2)))) (.pi (.lam (.pi (.var 4) (.cn .nat)) (.app (.cn .zero) (.var 2))) (.app (.pi (.sort 0) (.sort 2)) (.app (.sort 1) (.var 4)))))]) 0 (.app (.lam (.pi (.pi (.sort 1) (.app (.cn .zero) (.cn .nat))) (.lam (.sort 1) (.app (.cn .zero) (.sort 1)))) (.app (.cn .nat) (.pi (.lam (.cn .zero) (.cn .zero)) (.var 2)))) (.lam (.var 1) (.lam (.pi (.pi (.cn .zero) (.cn .zero)) (.app (.var 2) (.sort 1))) (.var 3)))) = (.app (.lam (.pi (.pi (.sort 1) (.app (.cn .zero) (.cn .nat))) (.lam (.sort 1) (.app (.cn .zero) (.sort 1)))) (.app (.cn .nat) (.pi (.lam (.cn .zero) (.cn .zero)) (.lam (.lam (.app (.cn .nat) (.app (.cn .zero) (.cn .zero))) (.pi (.pi (.cn .zero) (.cn .nat)) (.cn .nat))) (.pi (.lam (.pi (.cn .zero) (.sort 0)) (.pi (.sort 0) (.sort 1))) (.sort 0)))))) (.lam (.app (.app (.pi (.pi (.var 3) (.cn .zero)) (.app (.cn .nat) (.sort 1))) (.pi (.app (.cn .zero) (.sort 1)) (.app (.cn .nat) (.sort 2)))) (.pi (.lam (.pi (.var 4) (.cn .nat)) (.app (.cn .zero) (.var 2))) (.app (.pi (.sort 0) (.sort 2)) (.app (.sort 1) (.var 4))))) (.lam (.pi (.pi (.cn .zero) (.cn .zero)) (.app (.lam (.lam (.app (.cn .nat) (.app (.cn .zero) (.cn .zero))) (.pi (.pi (.cn .zero) (.cn .nat)) (.cn .nat))) (.pi (.lam (.pi (.cn .zero) (.sort 0)) (.pi (.sort 0) (.sort 1))) (.sort 0))) (.sort 1))) (.app (.app (.pi (.pi (.var 5) (.cn .zero)) (.app (.cn .nat) (.sort 1))) (.pi (.app (.cn .zero) (.sort 1)) (.app (.cn .nat) (.sort 2)))) (.pi (.lam (.pi (.var 6) (.cn .nat)) (.app (.cn .zero) (.var 4))) (.app (.pi (.sort 0) (.sort 2)) (.app (.sort 1) (.var 6)))))))) := by decide
-- syntax 103/5
example : mapAt (imageFn []) 0 (.sort 0) = (.sort 0) := by decide
-- syntax 103/6
example : mapAt (imageFn [(.lam (.pi (.lam (.lam (.cn .zero) (.var 5)) (.pi (.var 5) (.var 5))) (.pi (.pi (.sort 2) (.cn .nat)) (.pi (.sort 0) (.cn .zero)))) (.app (.pi (.pi (.var 3) (.cn .zero)) (.cn .zero)) (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat)))), (.lam (.app (.cn .zero) (.pi (.var 4) (.app (.sort 1) (.cn .zero)))) (.lam (.pi (.var 1) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.pi (.sort 0) (.var 0)))))]) 0 (.lam (.var 1) (.cn .zero)) = (.lam (.lam (.app (.cn .zero) (.pi (.var 4) (.app (.sort 1) (.cn .zero)))) (.lam (.pi (.var 1) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.pi (.sort 0) (.var 0))))) (.cn .zero)) := by decide
-- syntax 103/7
example : mapAt (imageFn [(.pi (.pi (.pi (.lam (.cn .nat) (.sort 2)) (.lam (.sort 2) (.sort 1))) (.sort 1)) (.app (.sort 0) (.sort 0))), (.pi (.sort 1) (.pi (.lam (.app (.sort 1) (.var 0)) (.pi (.cn .nat) (.var 2))) (.var 1))), (.app (.pi (.sort 0) (.cn .nat)) (.pi (.pi (.pi (.cn .nat) (.var 0)) (.var 1)) (.pi (.app (.cn .nat) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))))), (.var 0), (.pi (.lam (.lam (.sort 2) (.lam (.var 1) (.var 1))) (.sort 2)) (.pi (.lam (.pi (.sort 2) (.var 2)) (.pi (.sort 2) (.sort 2))) (.lam (.app (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.cn .nat)))))]) 0 (.app (.pi (.pi (.lam (.pi (.var 3) (.cn .nat)) (.lam (.var 3) (.var 5))) (.lam (.lam (.cn .nat) (.cn .nat)) (.sort 1))) (.pi (.app (.app (.cn .nat) (.cn .zero)) (.app (.cn .nat) (.var 5))) (.var 0))) (.pi (.pi (.pi (.app (.sort 0) (.sort 0)) (.app (.cn .zero) (.cn .nat))) (.app (.pi (.var 4) (.sort 2)) (.cn .zero))) (.var 2))) = (.app (.pi (.pi (.lam (.pi (.var 0) (.cn .nat)) (.lam (.app (.pi (.sort 0) (.cn .nat)) (.pi (.pi (.pi (.cn .nat) (.var 0)) (.var 2)) (.pi (.app (.cn .nat) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))))) (.var 2))) (.lam (.lam (.cn .nat) (.cn .nat)) (.sort 1))) (.pi (.app (.app (.cn .nat) (.cn .zero)) (.app (.cn .nat) (.pi (.lam (.lam (.sort 2) (.lam (.var 2) (.var 1))) (.sort 2)) (.pi (.lam (.pi (.sort 2) (.var 3)) (.pi (.sort 2) (.sort 2))) (.lam (.app (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.cn .nat))))))) (.var 0))) (.pi (.pi (.pi (.app (.sort 0) (.sort 0)) (.app (.cn .zero) (.cn .nat))) (.app (.pi (.var 1) (.sort 2)) (.cn .zero))) (.pi (.sort 1) (.pi (.lam (.app (.sort 1) (.var 0)) (.pi (.cn .nat) (.var 2))) (.var 1))))) := by decide
-- syntax 104/0
example : mapAt (imageFn []) 0 (.cn .zero) = (.cn .zero) := by decide
-- syntax 104/1
example : mapAt (imageFn [(.pi (.lam (.lam (.sort 1) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.var 1) (.var 0)) (.lam (.cn .zero) (.var 2)))) (.cn .nat))]) 0 (.lam (.lam (.cn .zero) (.pi (.pi (.lam (.var 1) (.cn .nat)) (.pi (.cn .zero) (.sort 2))) (.var 2))) (.lam (.lam (.lam (.pi (.cn .zero) (.cn .nat)) (.var 1)) (.pi (.cn .zero) (.lam (.sort 1) (.cn .zero)))) (.lam (.var 0) (.app (.lam (.cn .zero) (.cn .nat)) (.var 3))))) = (.lam (.lam (.cn .zero) (.pi (.pi (.lam (.pi (.lam (.lam (.sort 1) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.var 2) (.var 0)) (.lam (.cn .zero) (.var 2)))) (.cn .nat)) (.cn .nat)) (.pi (.cn .zero) (.sort 2))) (.pi (.lam (.lam (.sort 1) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.var 3) (.var 0)) (.lam (.cn .zero) (.var 2)))) (.cn .nat)))) (.lam (.lam (.lam (.pi (.cn .zero) (.cn .nat)) (.var 1)) (.pi (.cn .zero) (.lam (.sort 1) (.cn .zero)))) (.lam (.var 0) (.app (.lam (.cn .zero) (.cn .nat)) (.pi (.lam (.lam (.sort 1) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.var 4) (.var 0)) (.lam (.cn .zero) (.var 2)))) (.cn .nat)))))) := by decide
-- syntax 104/2
example : mapAt (imageFn [(.app (.lam (.lam (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .nat) (.sort 2))) (.app (.lam (.var 2) (.sort 2)) (.pi (.cn .zero) (.cn .nat)))) (.pi (.var 1) (.lam (.lam (.cn .zero) (.sort 1)) (.lam (.sort 1) (.sort 0))))), (.pi (.app (.pi (.pi (.sort 1) (.cn .zero)) (.app (.var 1) (.var 0))) (.lam (.pi (.cn .nat) (.sort 0)) (.pi (.cn .nat) (.sort 1)))) (.app (.lam (.sort 2) (.sort 2)) (.pi (.app (.sort 2) (.var 0)) (.lam (.sort 2) (.var 1))))), (.var 2), (.lam (.pi (.sort 2) (.app (.sort 2) (.app (.cn .nat) (.cn .nat)))) (.pi (.pi (.app (.cn .nat) (.var 0)) (.var 1)) (.app (.app (.cn .zero) (.cn .zero)) (.pi (.sort 2) (.cn .nat))))), (.app (.pi (.lam (.pi (.sort 1) (.cn .zero)) (.pi (.cn .zero) (.cn .nat))) (.pi (.app (.cn .nat) (.var 0)) (.var 4))) (.app (.lam (.sort 1) (.cn .nat)) (.app (.var 2) (.var 0))))]) 0 (.lam (.cn .nat) (.lam (.pi (.app (.lam (.var 4) (.var 6)) (.var 5)) (.pi (.app (.sort 0) (.var 4)) (.pi (.sort 0) (.cn .nat)))) (.var 5))) = (.lam (.cn .nat) (.lam (.pi (.app (.lam (.lam (.pi (.sort 2) (.app (.sort 2) (.app (.cn .nat) (.cn .nat)))) (.pi (.pi (.app (.cn .nat) (.var 0)) (.var 1)) (.app (.app (.cn .zero) (.cn .zero)) (.pi (.sort 2) (.cn .nat))))) (.app (.pi (.lam (.pi (.sort 1) (.cn .zero)) (.pi (.cn .zero) (.cn .nat))) (.pi (.app (.cn .nat) (.var 0)) (.var 6))) (.app (.lam (.sort 1) (.cn .nat)) (.app (.var 4) (.var 2))))) (.app (.pi (.lam (.pi (.sort 1) (.cn .zero)) (.pi (.cn .zero) (.cn .nat))) (.pi (.app (.cn .nat) (.var 0)) (.var 5))) (.app (.lam (.sort 1) (.cn .nat)) (.app (.var 3) (.var 1))))) (.pi (.app (.sort 0) (.var 4)) (.pi (.sort 0) (.cn .nat)))) (.lam (.pi (.sort 2) (.app (.sort 2) (.app (.cn .nat) (.cn .nat)))) (.pi (.pi (.app (.cn .nat) (.var 0)) (.var 1)) (.app (.app (.cn .zero) (.cn .zero)) (.pi (.sort 2) (.cn .nat))))))) := by decide
-- syntax 104/3
example : mapAt (imageFn []) 0 (.cn .zero) = (.cn .zero) := by decide
-- syntax 104/4
example : mapAt (imageFn [(.pi (.cn .zero) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.var 1) (.app (.cn .zero) (.cn .nat))))), (.app (.lam (.app (.pi (.cn .zero) (.var 1)) (.app (.var 0) (.cn .nat))) (.app (.lam (.var 2) (.sort 2)) (.lam (.sort 1) (.cn .zero)))) (.pi (.cn .zero) (.app (.lam (.sort 2) (.var 3)) (.pi (.sort 0) (.sort 2))))), (.cn .zero)]) 0 (.app (.var 0) (.sort 2)) = (.app (.pi (.cn .zero) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.var 1) (.app (.cn .zero) (.cn .nat))))) (.sort 2)) := by decide
-- syntax 104/5
example : mapAt (imageFn []) 0 (.app (.sort 0) (.pi (.app (.app (.lam (.cn .zero) (.var 0)) (.lam (.cn .nat) (.cn .nat))) (.lam (.lam (.cn .zero) (.sort 1)) (.app (.cn .nat) (.cn .nat)))) (.app (.app (.app (.sort 0) (.sort 2)) (.sort 1)) (.app (.lam (.sort 1) (.var 1)) (.cn .zero))))) = (.app (.sort 0) (.pi (.app (.app (.lam (.cn .zero) (.var 0)) (.lam (.cn .nat) (.cn .nat))) (.lam (.lam (.cn .zero) (.sort 1)) (.app (.cn .nat) (.cn .nat)))) (.app (.app (.app (.sort 0) (.sort 2)) (.sort 1)) (.app (.lam (.sort 1) (.var 1)) (.cn .zero))))) := by decide
-- syntax 104/6
example : mapAt (imageFn [(.sort 1), (.app (.lam (.var 1) (.cn .nat)) (.cn .nat)), (.lam (.app (.cn .nat) (.app (.lam (.cn .nat) (.var 3)) (.app (.cn .nat) (.var 1)))) (.app (.app (.var 4) (.lam (.sort 0) (.var 6))) (.var 1))), (.lam (.cn .zero) (.var 3)), (.lam (.pi (.pi (.pi (.cn .zero) (.sort 2)) (.sort 2)) (.cn .nat)) (.pi (.pi (.lam (.cn .nat) (.var 2)) (.lam (.var 0) (.cn .nat))) (.cn .nat)))]) 0 (.pi (.lam (.cn .zero) (.app (.cn .zero) (.app (.lam (.cn .nat) (.cn .nat)) (.app (.sort 1) (.sort 1))))) (.lam (.pi (.var 2) (.pi (.pi (.var 3) (.cn .zero)) (.sort 2))) (.lam (.lam (.lam (.var 1) (.var 7)) (.cn .zero)) (.lam (.pi (.sort 0) (.var 5)) (.app (.cn .nat) (.cn .zero)))))) = (.pi (.lam (.cn .zero) (.app (.cn .zero) (.app (.lam (.cn .nat) (.cn .nat)) (.app (.sort 1) (.sort 1))))) (.lam (.pi (.app (.lam (.var 2) (.cn .nat)) (.cn .nat)) (.pi (.pi (.app (.lam (.var 3) (.cn .nat)) (.cn .nat)) (.cn .zero)) (.sort 2))) (.lam (.lam (.lam (.var 1) (.lam (.pi (.pi (.pi (.cn .zero) (.sort 2)) (.sort 2)) (.cn .nat)) (.pi (.pi (.lam (.cn .nat) (.var 5)) (.lam (.var 0) (.cn .nat))) (.cn .nat)))) (.cn .zero)) (.lam (.pi (.sort 0) (.app (.lam (.var 5) (.cn .nat)) (.cn .nat))) (.app (.cn .nat) (.cn .zero)))))) := by decide
-- syntax 104/7
example : mapAt (imageFn [(.lam (.lam (.lam (.lam (.cn .zero) (.sort 2)) (.lam (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .zero)) (.cn .nat))) (.var 0)), (.pi (.app (.app (.app (.sort 1) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.app (.app (.cn .zero) (.cn .nat)) (.app (.sort 0) (.cn .nat)))) (.app (.cn .nat) (.app (.lam (.sort 1) (.cn .nat)) (.cn .zero)))), (.lam (.app (.lam (.sort 0) (.var 0)) (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.var 1)))) (.app (.cn .zero) (.pi (.pi (.cn .nat) (.var 0)) (.var 1)))), (.app (.app (.pi (.lam (.sort 1) (.sort 0)) (.lam (.cn .zero) (.cn .nat))) (.sort 1)) (.app (.lam (.lam (.sort 2) (.var 0)) (.cn .nat)) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .nat))))), (.pi (.pi (.app (.sort 0) (.sort 0)) (.app (.lam (.cn .nat) (.var 0)) (.pi (.cn .zero) (.cn .nat)))) (.pi (.pi (.pi (.sort 0) (.sort 2)) (.lam (.sort 1) (.var 1))) (.cn .nat)))]) 0 (.sort 2) = (.sort 2) := by decide
-- syntax 105/0
example : mapAt (imageFn [(.cn .zero)]) 0 (.cn .zero) = (.cn .zero) := by decide
-- syntax 105/1
example : mapAt (imageFn [(.var 2), (.pi (.cn .nat) (.cn .nat))]) 0 (.pi (.cn .zero) (.cn .nat)) = (.pi (.cn .zero) (.cn .nat)) := by decide
-- syntax 105/2
example : mapAt (imageFn [(.lam (.cn .zero) (.cn .nat)), (.pi (.pi (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.cn .nat))) (.pi (.pi (.var 1) (.cn .zero)) (.app (.var 2) (.cn .nat)))) (.pi (.sort 0) (.pi (.var 1) (.app (.sort 0) (.var 1)))))]) 0 (.lam (.pi (.lam (.lam (.cn .zero) (.var 0)) (.app (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 1)))) (.app (.pi (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 0) (.sort 0))) (.lam (.sort 2) (.app (.cn .zero) (.cn .nat))))) (.cn .zero)) = (.lam (.pi (.lam (.lam (.cn .zero) (.var 0)) (.app (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 1)))) (.app (.pi (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 0) (.sort 0))) (.lam (.sort 2) (.app (.cn .zero) (.cn .nat))))) (.cn .zero)) := by decide
-- syntax 105/3
example : mapAt (imageFn [(.pi (.cn .zero) (.sort 2)), (.lam (.lam (.app (.cn .zero) (.cn .zero)) (.lam (.app (.cn .zero) (.cn .nat)) (.pi (.sort 0) (.cn .nat)))) (.sort 2)), (.lam (.app (.app (.cn .zero) (.app (.var 3) (.var 0))) (.lam (.lam (.var 1) (.cn .nat)) (.pi (.cn .zero) (.cn .nat)))) (.sort 1)), (.app (.pi (.lam (.lam (.cn .nat) (.sort 2)) (.cn .nat)) (.var 0)) (.lam (.sort 2) (.pi (.cn .zero) (.app (.sort 0) (.sort 1)))))]) 0 (.app (.lam (.app (.sort 0) (.app (.cn .zero) (.pi (.sort 2) (.cn .nat)))) (.pi (.pi (.pi (.sort 2) (.cn .zero)) (.cn .nat)) (.app (.lam (.cn .nat) (.sort 2)) (.app (.cn .zero) (.cn .zero))))) (.pi (.var 3) (.app (.app (.pi (.sort 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.var 5)))))) = (.app (.lam (.app (.sort 0) (.app (.cn .zero) (.pi (.sort 2) (.cn .nat)))) (.pi (.pi (.pi (.sort 2) (.cn .zero)) (.cn .nat)) (.app (.lam (.cn .nat) (.sort 2)) (.app (.cn .zero) (.cn .zero))))) (.pi (.app (.pi (.lam (.lam (.cn .nat) (.sort 2)) (.cn .nat)) (.var 0)) (.lam (.sort 2) (.pi (.cn .zero) (.app (.sort 0) (.sort 1))))) (.app (.app (.pi (.sort 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.lam (.app (.app (.cn .zero) (.app (.var 6) (.var 3))) (.lam (.lam (.var 4) (.cn .nat)) (.pi (.cn .zero) (.cn .nat)))) (.sort 1))))))) := by decide
-- syntax 105/4
example : mapAt (imageFn []) 0 (.sort 1) = (.sort 1) := by decide
-- syntax 105/5
example : mapAt (imageFn [(.sort 2)]) 0 (.cn .nat) = (.cn .nat) := by decide
-- syntax 105/6
example : mapAt (imageFn [(.var 0), (.cn .zero), (.app (.lam (.app (.sort 1) (.app (.cn .nat) (.var 1))) (.cn .zero)) (.sort 1)), (.pi (.app (.app (.lam (.cn .nat) (.cn .nat)) (.var 1)) (.cn .nat)) (.pi (.lam (.app (.cn .zero) (.sort 1)) (.app (.var 1) (.var 1))) (.app (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.sort 1))))), (.lam (.pi (.cn .nat) (.app (.lam (.var 2) (.cn .nat)) (.lam (.sort 1) (.var 3)))) (.app (.cn .zero) (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .zero)))))]) 0 (.var 3) = (.pi (.app (.app (.lam (.cn .nat) (.cn .nat)) (.var 1)) (.cn .nat)) (.pi (.lam (.app (.cn .zero) (.sort 1)) (.app (.var 1) (.var 1))) (.app (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.sort 1))))) := by decide
-- syntax 105/7
example : mapAt (imageFn []) 0 (.lam (.pi (.lam (.sort 1) (.lam (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat)))) (.lam (.app (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))) (.var 0))) (.pi (.cn .zero) (.pi (.pi (.pi (.var 1) (.cn .nat)) (.pi (.cn .zero) (.var 3))) (.pi (.cn .nat) (.var 3))))) = (.lam (.pi (.lam (.sort 1) (.lam (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat)))) (.lam (.app (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))) (.var 0))) (.pi (.cn .zero) (.pi (.pi (.pi (.var 1) (.cn .nat)) (.pi (.cn .zero) (.var 3))) (.pi (.cn .nat) (.var 3))))) := by decide
-- syntax 106/0
example : mapAt (imageFn [(.pi (.pi (.app (.pi (.cn .nat) (.var 0)) (.pi (.var 3) (.var 3))) (.lam (.sort 1) (.cn .nat))) (.cn .nat)), (.app (.pi (.pi (.pi (.var 2) (.sort 0)) (.app (.var 3) (.cn .zero))) (.lam (.pi (.var 4) (.sort 1)) (.cn .zero))) (.cn .nat)), (.pi (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 3)), (.lam (.pi (.app (.app (.sort 0) (.cn .zero)) (.cn .nat)) (.pi (.pi (.cn .zero) (.cn .zero)) (.cn .zero))) (.lam (.sort 1) (.pi (.cn .zero) (.var 3)))), (.pi (.app (.lam (.pi (.var 1) (.cn .nat)) (.app (.sort 0) (.cn .nat))) (.lam (.pi (.sort 0) (.sort 0)) (.lam (.sort 1) (.cn .zero)))) (.pi (.app (.cn .nat) (.pi (.sort 1) (.var 5))) (.sort 1)))]) 0 (.cn .zero) = (.cn .zero) := by decide
-- syntax 106/1
example : mapAt (imageFn []) 0 (.cn .nat) = (.cn .nat) := by decide
-- syntax 106/2
example : mapAt (imageFn [(.pi (.lam (.app (.pi (.sort 1) (.var 3)) (.pi (.sort 2) (.cn .zero))) (.pi (.cn .zero) (.cn .zero))) (.app (.cn .zero) (.lam (.sort 1) (.sort 0))))]) 0 (.lam (.app (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.pi (.var 1) (.lam (.var 2) (.cn .nat)))) (.cn .nat)) (.pi (.var 1) (.pi (.lam (.cn .nat) (.cn .zero)) (.sort 1)))) = (.lam (.app (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.pi (.pi (.lam (.app (.pi (.sort 1) (.var 4)) (.pi (.sort 2) (.cn .zero))) (.pi (.cn .zero) (.cn .zero))) (.app (.cn .zero) (.lam (.sort 1) (.sort 0)))) (.lam (.pi (.lam (.app (.pi (.sort 1) (.var 5)) (.pi (.sort 2) (.cn .zero))) (.pi (.cn .zero) (.cn .zero))) (.app (.cn .zero) (.lam (.sort 1) (.sort 0)))) (.cn .nat)))) (.cn .nat)) (.pi (.pi (.lam (.app (.pi (.sort 1) (.var 4)) (.pi (.sort 2) (.cn .zero))) (.pi (.cn .zero) (.cn .zero))) (.app (.cn .zero) (.lam (.sort 1) (.sort 0)))) (.pi (.lam (.cn .nat) (.cn .zero)) (.sort 1)))) := by decide
-- syntax 106/3
example : mapAt (imageFn []) 0 (.app (.lam (.lam (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.var 0) (.cn .nat)) (.app (.cn .zero) (.cn .zero)))) (.app (.lam (.cn .nat) (.cn .zero)) (.pi (.pi (.sort 0) (.sort 2)) (.cn .zero)))) (.app (.cn .nat) (.pi (.lam (.lam (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .zero)))))) = (.app (.lam (.lam (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.var 0) (.cn .nat)) (.app (.cn .zero) (.cn .zero)))) (.app (.lam (.cn .nat) (.cn .zero)) (.pi (.pi (.sort 0) (.sort 2)) (.cn .zero)))) (.app (.cn .nat) (.pi (.lam (.lam (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .zero)))))) := by decide
-- syntax 106/4
example : mapAt (imageFn [(.pi (.var 3) (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 1)) (.var 0))))]) 0 (.lam (.lam (.app (.pi (.lam (.var 0) (.cn .nat)) (.app (.var 1) (.var 1))) (.pi (.app (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 2)))) (.cn .zero)) (.pi (.cn .zero) (.lam (.cn .zero) (.lam (.app (.var 1) (.sort 2)) (.pi (.cn .zero) (.cn .zero)))))) = (.lam (.lam (.app (.pi (.lam (.pi (.var 3) (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 1)) (.var 0)))) (.cn .nat)) (.app (.pi (.var 4) (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 1)) (.var 0)))) (.pi (.var 4) (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 1)) (.var 0)))))) (.pi (.app (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 2)))) (.cn .zero)) (.pi (.cn .zero) (.lam (.cn .zero) (.lam (.app (.var 1) (.sort 2)) (.pi (.cn .zero) (.cn .zero)))))) := by decide
-- syntax 106/5
example : mapAt (imageFn [(.app (.lam (.pi (.app (.var 2) (.cn .zero)) (.cn .nat)) (.var 0)) (.app (.pi (.app (.cn .nat) (.sort 0)) (.cn .zero)) (.app (.pi (.var 1) (.var 2)) (.lam (.var 1) (.cn .nat)))))]) 0 (.pi (.cn .nat) (.app (.sort 0) (.lam (.sort 2) (.pi (.app (.sort 2) (.var 1)) (.lam (.cn .nat) (.cn .nat)))))) = (.pi (.cn .nat) (.app (.sort 0) (.lam (.sort 2) (.pi (.app (.sort 2) (.var 1)) (.lam (.cn .nat) (.cn .nat)))))) := by decide
-- syntax 106/6
example : mapAt (imageFn [(.lam (.cn .zero) (.cn .nat)), (.lam (.app (.app (.lam (.cn .zero) (.cn .zero)) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.pi (.sort 2) (.cn .zero)) (.sort 1)) (.lam (.var 0) (.pi (.cn .nat) (.var 3))))), (.pi (.cn .zero) (.cn .zero)), (.app (.app (.app (.app (.cn .nat) (.sort 1)) (.app (.cn .zero) (.sort 0))) (.pi (.app (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.var 0)))) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.cn .zero)) (.cn .zero)))]) 0 (.cn .nat) = (.cn .nat) := by decide
-- syntax 106/7
example : mapAt (imageFn [(.pi (.pi (.app (.lam (.cn .zero) (.sort 0)) (.sort 1)) (.lam (.sort 1) (.var 2))) (.lam (.lam (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))) (.cn .nat))), (.pi (.app (.pi (.app (.sort 1) (.var 0)) (.app (.sort 1) (.cn .nat))) (.app (.var 0) (.pi (.cn .nat) (.sort 1)))) (.app (.app (.pi (.sort 1) (.var 3)) (.cn .nat)) (.lam (.lam (.sort 0) (.sort 2)) (.pi (.sort 1) (.cn .nat))))), (.cn .nat), (.lam (.app (.var 0) (.app (.app (.sort 0) (.sort 2)) (.pi (.cn .zero) (.cn .zero)))) (.var 0)), (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.app (.sort 0) (.cn .nat)) (.lam (.cn .nat) (.var 2)))) (.lam (.app (.app (.sort 0) (.cn .zero)) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.cn .zero) (.sort 2)) (.cn .nat))))]) 0 (.app (.app (.var 2) (.lam (.pi (.var 2) (.app (.var 4) (.cn .nat))) (.cn .zero))) (.pi (.cn .nat) (.lam (.app (.pi (.var 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.sort 2)))) = (.app (.app (.cn .nat) (.lam (.pi (.cn .nat) (.app (.lam (.app (.var 1) (.app (.app (.sort 0) (.sort 2)) (.pi (.cn .zero) (.cn .zero)))) (.var 0)) (.cn .nat))) (.cn .zero))) (.pi (.cn .nat) (.lam (.app (.pi (.var 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.sort 2)))) := by decide
-- syntax 107/0
example : mapAt (imageFn [(.pi (.lam (.pi (.sort 2) (.app (.sort 0) (.sort 0))) (.var 3)) (.lam (.var 2) (.lam (.pi (.var 4) (.cn .nat)) (.lam (.sort 0) (.sort 1))))), (.lam (.pi (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.var 4)) (.app (.sort 2) (.sort 2)))) (.cn .zero)), (.pi (.sort 2) (.lam (.pi (.pi (.cn .zero) (.var 2)) (.cn .nat)) (.lam (.pi (.var 2) (.cn .zero)) (.app (.cn .zero) (.cn .zero))))), (.var 1)]) 0 (.var 0) = (.pi (.lam (.pi (.sort 2) (.app (.sort 0) (.sort 0))) (.var 3)) (.lam (.var 2) (.lam (.pi (.var 4) (.cn .nat)) (.lam (.sort 0) (.sort 1))))) := by decide
-- syntax 107/1
example : mapAt (imageFn [(.app (.sort 0) (.lam (.pi (.pi (.cn .nat) (.var 1)) (.app (.cn .zero) (.var 2))) (.app (.cn .nat) (.app (.cn .zero) (.cn .zero))))), (.pi (.sort 1) (.pi (.cn .nat) (.pi (.app (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.var 7))))), (.app (.app (.lam (.pi (.var 2) (.var 1)) (.lam (.var 0) (.var 4))) (.lam (.sort 1) (.pi (.cn .nat) (.var 0)))) (.lam (.app (.sort 0) (.cn .nat)) (.var 3))), (.pi (.sort 1) (.pi (.sort 0) (.cn .zero)))]) 0 (.pi (.sort 1) (.pi (.cn .nat) (.pi (.var 3) (.pi (.lam (.sort 1) (.var 3)) (.cn .zero))))) = (.pi (.sort 1) (.pi (.cn .nat) (.pi (.pi (.sort 1) (.pi (.cn .nat) (.pi (.app (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.var 9))))) (.pi (.lam (.sort 1) (.var 3)) (.cn .zero))))) := by decide
-- syntax 107/2
example : mapAt (imageFn []) 0 (.app (.lam (.app (.lam (.pi (.cn .zero) (.cn .zero)) (.lam (.cn .zero) (.sort 1))) (.app (.lam (.sort 0) (.cn .zero)) (.app (.cn .zero) (.sort 1)))) (.sort 1)) (.app (.sort 1) (.app (.cn .zero) (.lam (.lam (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.cn .zero)))))) = (.app (.lam (.app (.lam (.pi (.cn .zero) (.cn .zero)) (.lam (.cn .zero) (.sort 1))) (.app (.lam (.sort 0) (.cn .zero)) (.app (.cn .zero) (.sort 1)))) (.sort 1)) (.app (.sort 1) (.app (.cn .zero) (.lam (.lam (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.cn .zero)))))) := by decide
-- syntax 107/3
example : mapAt (imageFn [(.var 3), (.pi (.lam (.pi (.lam (.cn .zero) (.sort 1)) (.cn .nat)) (.app (.cn .nat) (.lam (.cn .nat) (.var 4)))) (.lam (.app (.lam (.sort 0) (.cn .nat)) (.app (.sort 2) (.var 5))) (.pi (.var 5) (.app (.var 6) (.sort 2))))), (.sort 0), (.cn .zero), (.sort 0)]) 0 (.lam (.sort 0) (.app (.lam (.pi (.lam (.sort 1) (.cn .nat)) (.var 6)) (.lam (.app (.sort 0) (.sort 0)) (.app (.sort 2) (.cn .zero)))) (.app (.sort 2) (.pi (.app (.var 5) (.cn .nat)) (.lam (.sort 2) (.var 0)))))) = (.lam (.sort 0) (.app (.lam (.pi (.lam (.sort 1) (.cn .nat)) (.sort 0)) (.lam (.app (.sort 0) (.sort 0)) (.app (.sort 2) (.cn .zero)))) (.app (.sort 2) (.pi (.app (.sort 0) (.cn .nat)) (.lam (.sort 2) (.var 0)))))) := by decide
-- syntax 107/4
example : mapAt (imageFn [(.app (.app (.cn .nat) (.var 2)) (.lam (.lam (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))) (.pi (.pi (.cn .nat) (.var 1)) (.lam (.cn .zero) (.var 1)))))]) 0 (.app (.pi (.lam (.pi (.lam (.var 0) (.var 0)) (.pi (.var 1) (.sort 0))) (.app (.app (.cn .zero) (.cn .nat)) (.cn .nat))) (.lam (.pi (.app (.var 0) (.cn .zero)) (.pi (.sort 2) (.cn .zero))) (.app (.app (.cn .nat) (.var 1)) (.cn .zero)))) (.app (.app (.cn .zero) (.pi (.lam (.sort 2) (.cn .zero)) (.app (.cn .zero) (.var 0)))) (.app (.lam (.lam (.var 0) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.pi (.cn .nat) (.cn .zero)))))) = (.app (.pi (.lam (.pi (.lam (.app (.app (.cn .nat) (.var 2)) (.lam (.lam (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))) (.pi (.pi (.cn .nat) (.var 1)) (.lam (.cn .zero) (.var 1))))) (.var 0)) (.pi (.app (.app (.cn .nat) (.var 3)) (.lam (.lam (.pi (.var 1) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))) (.pi (.pi (.cn .nat) (.var 1)) (.lam (.cn .zero) (.var 1))))) (.sort 0))) (.app (.app (.cn .zero) (.cn .nat)) (.cn .nat))) (.lam (.pi (.app (.var 0) (.cn .zero)) (.pi (.sort 2) (.cn .zero))) (.app (.app (.cn .nat) (.var 1)) (.cn .zero)))) (.app (.app (.cn .zero) (.pi (.lam (.sort 2) (.cn .zero)) (.app (.cn .zero) (.var 0)))) (.app (.lam (.lam (.app (.app (.cn .nat) (.var 2)) (.lam (.lam (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))) (.pi (.pi (.cn .nat) (.var 1)) (.lam (.cn .zero) (.var 1))))) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.pi (.cn .nat) (.cn .zero)))))) := by decide
-- syntax 107/5
example : mapAt (imageFn [(.pi (.app (.cn .zero) (.cn .nat)) (.var 1)), (.app (.pi (.pi (.cn .zero) (.pi (.cn .nat) (.cn .nat))) (.app (.app (.var 0) (.cn .nat)) (.lam (.var 0) (.sort 0)))) (.app (.pi (.app (.var 0) (.sort 1)) (.pi (.cn .zero) (.cn .zero))) (.app (.var 0) (.pi (.cn .nat) (.cn .nat)))))]) 0 (.pi (.var 0) (.pi (.pi (.lam (.var 0) (.pi (.cn .nat) (.sort 0))) (.app (.pi (.cn .nat) (.sort 1)) (.cn .nat))) (.pi (.lam (.lam (.sort 0) (.sort 2)) (.sort 2)) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.sort 0)))))) = (.pi (.pi (.app (.cn .zero) (.cn .nat)) (.var 1)) (.pi (.pi (.lam (.var 0) (.pi (.cn .nat) (.sort 0))) (.app (.pi (.cn .nat) (.sort 1)) (.cn .nat))) (.pi (.lam (.lam (.sort 0) (.sort 2)) (.sort 2)) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.sort 0)))))) := by decide
-- syntax 107/6
example : mapAt (imageFn []) 0 (.pi (.pi (.pi (.app (.app (.sort 0) (.sort 0)) (.cn .nat)) (.app (.lam (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .zero)))) (.pi (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.cn .nat))) (.app (.pi (.var 1) (.cn .nat)) (.lam (.var 1) (.cn .zero))))) (.lam (.lam (.pi (.app (.var 0) (.sort 0)) (.lam (.var 0) (.cn .nat))) (.lam (.app (.var 1) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.lam (.lam (.pi (.sort 1) (.sort 2)) (.app (.cn .nat) (.var 2))) (.app (.lam (.cn .nat) (.cn .nat)) (.pi (.var 0) (.cn .zero)))))) = (.pi (.pi (.pi (.app (.app (.sort 0) (.sort 0)) (.cn .nat)) (.app (.lam (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .zero)))) (.pi (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.cn .nat))) (.app (.pi (.var 1) (.cn .nat)) (.lam (.var 1) (.cn .zero))))) (.lam (.lam (.pi (.app (.var 0) (.sort 0)) (.lam (.var 0) (.cn .nat))) (.lam (.app (.var 1) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.lam (.lam (.pi (.sort 1) (.sort 2)) (.app (.cn .nat) (.var 2))) (.app (.lam (.cn .nat) (.cn .nat)) (.pi (.var 0) (.cn .zero)))))) := by decide
-- syntax 107/7
example : mapAt (imageFn [(.lam (.lam (.lam (.pi (.sort 0) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.lam (.sort 0) (.sort 0))) (.app (.app (.cn .zero) (.pi (.var 2) (.cn .zero))) (.pi (.lam (.sort 0) (.sort 0)) (.pi (.cn .nat) (.sort 0))))), (.pi (.pi (.pi (.app (.cn .zero) (.var 1)) (.sort 0)) (.lam (.pi (.cn .zero) (.sort 0)) (.var 2))) (.lam (.lam (.lam (.sort 0) (.cn .nat)) (.pi (.sort 0) (.var 5))) (.app (.app (.sort 0) (.cn .nat)) (.var 2)))), (.pi (.lam (.app (.app (.sort 2) (.cn .nat)) (.pi (.cn .zero) (.cn .zero))) (.app (.lam (.cn .nat) (.var 2)) (.pi (.cn .nat) (.var 5)))) (.sort 1))]) 0 (.lam (.lam (.pi (.pi (.app (.sort 0) (.cn .zero)) (.app (.sort 2) (.sort 1))) (.lam (.pi (.var 2) (.var 3)) (.pi (.cn .nat) (.cn .nat)))) (.app (.pi (.lam (.sort 1) (.var 1)) (.app (.cn .nat) (.var 1))) (.cn .zero))) (.pi (.var 2) (.sort 0))) = (.lam (.lam (.pi (.pi (.app (.sort 0) (.cn .zero)) (.app (.sort 2) (.sort 1))) (.lam (.pi (.pi (.pi (.pi (.app (.cn .zero) (.var 2)) (.sort 0)) (.lam (.pi (.cn .zero) (.sort 0)) (.var 3))) (.lam (.lam (.lam (.sort 0) (.cn .nat)) (.pi (.sort 0) (.var 6))) (.app (.app (.sort 0) (.cn .nat)) (.var 3)))) (.pi (.pi (.pi (.app (.cn .zero) (.var 3)) (.sort 0)) (.lam (.pi (.cn .zero) (.sort 0)) (.var 4))) (.lam (.lam (.lam (.sort 0) (.cn .nat)) (.pi (.sort 0) (.var 7))) (.app (.app (.sort 0) (.cn .nat)) (.var 4))))) (.pi (.cn .nat) (.cn .nat)))) (.app (.pi (.lam (.sort 1) (.var 1)) (.app (.cn .nat) (.var 1))) (.cn .zero))) (.pi (.pi (.pi (.pi (.app (.cn .zero) (.var 2)) (.sort 0)) (.lam (.pi (.cn .zero) (.sort 0)) (.var 3))) (.lam (.lam (.lam (.sort 0) (.cn .nat)) (.pi (.sort 0) (.var 6))) (.app (.app (.sort 0) (.cn .nat)) (.var 3)))) (.sort 0))) := by decide
-- syntax 108/0
example : mapAt (imageFn [(.pi (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.var 1)) (.pi (.var 5) (.cn .nat))) (.cn .zero)), (.var 4), (.sort 0), (.var 1), (.lam (.lam (.app (.pi (.cn .nat) (.sort 0)) (.app (.var 4) (.cn .nat))) (.lam (.pi (.var 4) (.cn .zero)) (.pi (.cn .nat) (.sort 2)))) (.pi (.app (.cn .zero) (.app (.var 2) (.cn .nat))) (.app (.cn .nat) (.cn .nat))))]) 0 (.lam (.app (.lam (.pi (.lam (.var 3) (.cn .nat)) (.pi (.sort 0) (.cn .nat))) (.app (.cn .zero) (.pi (.cn .zero) (.var 4)))) (.lam (.app (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.var 1))) (.cn .nat))) (.app (.lam (.var 0) (.lam (.lam (.var 0) (.cn .nat)) (.lam (.sort 2) (.var 3)))) (.pi (.app (.pi (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.sort 1)) (.sort 2))))) = (.lam (.app (.lam (.pi (.lam (.var 1) (.cn .nat)) (.pi (.sort 0) (.cn .nat))) (.app (.cn .zero) (.pi (.cn .zero) (.sort 0)))) (.lam (.app (.pi (.pi (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.var 1)) (.pi (.var 5) (.cn .nat))) (.cn .zero)) (.cn .nat)) (.pi (.cn .zero) (.pi (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.var 2)) (.pi (.var 6) (.cn .nat))) (.cn .zero)))) (.cn .nat))) (.app (.lam (.var 0) (.lam (.lam (.var 0) (.cn .nat)) (.lam (.sort 2) (.var 3)))) (.pi (.app (.pi (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.sort 1)) (.sort 2))))) := by decide
-- syntax 108/1
example : mapAt (imageFn []) 0 (.app (.app (.cn .nat) (.app (.cn .zero) (.sort 2))) (.pi (.lam (.app (.cn .zero) (.lam (.cn .zero) (.var 0))) (.app (.app (.cn .nat) (.cn .zero)) (.cn .zero))) (.app (.cn .nat) (.lam (.var 0) (.lam (.cn .zero) (.cn .nat)))))) = (.app (.app (.cn .nat) (.app (.cn .zero) (.sort 2))) (.pi (.lam (.app (.cn .zero) (.lam (.cn .zero) (.var 0))) (.app (.app (.cn .nat) (.cn .zero)) (.cn .zero))) (.app (.cn .nat) (.lam (.var 0) (.lam (.cn .zero) (.cn .nat)))))) := by decide
-- syntax 108/2
example : mapAt (imageFn [(.pi (.pi (.lam (.lam (.cn .zero) (.var 5)) (.app (.var 4) (.sort 0))) (.lam (.pi (.cn .zero) (.var 5)) (.app (.cn .nat) (.sort 2)))) (.lam (.var 2) (.app (.lam (.var 5) (.var 4)) (.sort 0)))), (.app (.pi (.lam (.app (.var 1) (.sort 1)) (.lam (.cn .nat) (.sort 1))) (.app (.pi (.var 4) (.cn .zero)) (.pi (.cn .nat) (.sort 1)))) (.cn .nat))]) 0 (.pi (.lam (.pi (.lam (.pi (.var 1) (.cn .zero)) (.lam (.sort 1) (.sort 0))) (.pi (.app (.sort 0) (.var 1)) (.cn .zero))) (.pi (.cn .nat) (.lam (.lam (.cn .nat) (.var 1)) (.app (.cn .zero) (.cn .nat))))) (.pi (.pi (.cn .nat) (.sort 2)) (.lam (.app (.app (.cn .zero) (.cn .nat)) (.sort 1)) (.app (.app (.cn .zero) (.cn .nat)) (.app (.sort 0) (.var 0)))))) = (.pi (.lam (.pi (.lam (.pi (.app (.pi (.lam (.app (.var 1) (.sort 1)) (.lam (.cn .nat) (.sort 1))) (.app (.pi (.var 4) (.cn .zero)) (.pi (.cn .nat) (.sort 1)))) (.cn .nat)) (.cn .zero)) (.lam (.sort 1) (.sort 0))) (.pi (.app (.sort 0) (.pi (.pi (.lam (.lam (.cn .zero) (.var 6)) (.app (.var 5) (.sort 0))) (.lam (.pi (.cn .zero) (.var 6)) (.app (.cn .nat) (.sort 2)))) (.lam (.var 3) (.app (.lam (.var 6) (.var 5)) (.sort 0))))) (.cn .zero))) (.pi (.cn .nat) (.lam (.lam (.cn .nat) (.var 1)) (.app (.cn .zero) (.cn .nat))))) (.pi (.pi (.cn .nat) (.sort 2)) (.lam (.app (.app (.cn .zero) (.cn .nat)) (.sort 1)) (.app (.app (.cn .zero) (.cn .nat)) (.app (.sort 0) (.var 0)))))) := by decide
-- syntax 108/3
example : mapAt (imageFn [(.pi (.lam (.sort 0) (.pi (.lam (.var 0) (.var 0)) (.sort 0))) (.cn .zero))]) 0 (.pi (.pi (.lam (.lam (.lam (.sort 0) (.var 0)) (.pi (.cn .nat) (.cn .zero))) (.lam (.lam (.cn .nat) (.sort 0)) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.sort 1)) (.lam (.cn .nat) (.sort 0))) (.pi (.lam (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.cn .zero))))) (.sort 1)) = (.pi (.pi (.lam (.lam (.lam (.sort 0) (.var 0)) (.pi (.cn .nat) (.cn .zero))) (.lam (.lam (.cn .nat) (.sort 0)) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.sort 1)) (.lam (.cn .nat) (.sort 0))) (.pi (.lam (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.cn .zero))))) (.sort 1)) := by decide
-- syntax 108/4
example : mapAt (imageFn []) 0 (.pi (.lam (.app (.cn .nat) (.lam (.app (.cn .zero) (.sort 0)) (.lam (.cn .nat) (.cn .zero)))) (.lam (.app (.pi (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.sort 2))) (.lam (.lam (.var 1) (.var 0)) (.var 0)))) (.sort 2)) = (.pi (.lam (.app (.cn .nat) (.lam (.app (.cn .zero) (.sort 0)) (.lam (.cn .nat) (.cn .zero)))) (.lam (.app (.pi (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.sort 2))) (.lam (.lam (.var 1) (.var 0)) (.var 0)))) (.sort 2)) := by decide
-- syntax 108/5
example : mapAt (imageFn [(.lam (.cn .zero) (.pi (.app (.app (.var 0) (.var 0)) (.cn .zero)) (.sort 0))), (.app (.app (.pi (.pi (.cn .zero) (.cn .zero)) (.sort 0)) (.pi (.app (.cn .zero) (.cn .nat)) (.pi (.var 0) (.cn .zero)))) (.sort 1)), (.sort 1)]) 0 (.pi (.app (.cn .nat) (.var 0)) (.var 2)) = (.pi (.app (.cn .nat) (.lam (.cn .zero) (.pi (.app (.app (.var 0) (.var 0)) (.cn .zero)) (.sort 0)))) (.app (.app (.pi (.pi (.cn .zero) (.cn .zero)) (.sort 0)) (.pi (.app (.cn .zero) (.cn .nat)) (.pi (.var 0) (.cn .zero)))) (.sort 1))) := by decide
-- syntax 108/6
example : mapAt (imageFn [(.app (.app (.sort 1) (.lam (.lam (.var 0) (.cn .nat)) (.lam (.cn .nat) (.cn .nat)))) (.pi (.lam (.app (.cn .nat) (.var 1)) (.app (.sort 0) (.var 3))) (.lam (.pi (.sort 1) (.cn .nat)) (.pi (.cn .zero) (.cn .zero))))), (.pi (.pi (.pi (.lam (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.cn .nat))) (.var 2)) (.sort 2))]) 0 (.lam (.cn .zero) (.sort 1)) = (.lam (.cn .zero) (.sort 1)) := by decide
-- syntax 108/7
example : mapAt (imageFn [(.lam (.lam (.lam (.lam (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 0))) (.lam (.pi (.sort 1) (.var 4)) (.pi (.sort 2) (.sort 0)))) (.sort 2)), (.cn .zero), (.app (.lam (.pi (.var 2) (.pi (.cn .zero) (.sort 0))) (.app (.pi (.sort 0) (.sort 1)) (.lam (.sort 0) (.cn .nat)))) (.pi (.sort 0) (.cn .zero))), (.lam (.app (.app (.sort 0) (.cn .zero)) (.lam (.cn .zero) (.app (.cn .zero) (.var 0)))) (.app (.app (.lam (.sort 0) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.cn .zero))), (.pi (.lam (.app (.pi (.sort 0) (.cn .zero)) (.cn .zero)) (.app (.lam (.cn .nat) (.sort 2)) (.app (.sort 2) (.cn .zero)))) (.cn .zero))]) 0 (.app (.var 3) (.pi (.app (.lam (.lam (.var 0) (.cn .zero)) (.pi (.cn .nat) (.var 4))) (.app (.var 3) (.lam (.cn .nat) (.var 1)))) (.pi (.lam (.cn .zero) (.var 1)) (.pi (.sort 2) (.sort 0))))) = (.app (.lam (.app (.app (.sort 0) (.cn .zero)) (.lam (.cn .zero) (.app (.cn .zero) (.var 0)))) (.app (.app (.lam (.sort 0) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.cn .zero))) (.pi (.app (.lam (.lam (.lam (.lam (.lam (.lam (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 0))) (.lam (.pi (.sort 1) (.var 4)) (.pi (.sort 2) (.sort 0)))) (.sort 2)) (.cn .zero)) (.pi (.cn .nat) (.app (.lam (.pi (.var 4) (.pi (.cn .zero) (.sort 0))) (.app (.pi (.sort 0) (.sort 1)) (.lam (.sort 0) (.cn .nat)))) (.pi (.sort 0) (.cn .zero))))) (.app (.lam (.app (.app (.sort 0) (.cn .zero)) (.lam (.cn .zero) (.app (.cn .zero) (.var 0)))) (.app (.app (.lam (.sort 0) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.cn .zero))) (.lam (.cn .nat) (.lam (.lam (.lam (.lam (.var 1) (.sort 1)) (.lam (.cn .zero) (.var 0))) (.lam (.pi (.sort 1) (.var 5)) (.pi (.sort 2) (.sort 0)))) (.sort 2))))) (.pi (.lam (.cn .zero) (.var 1)) (.pi (.sort 2) (.sort 0))))) := by decide
-- syntax 109/0
example : mapAt (imageFn [(.lam (.app (.lam (.app (.cn .nat) (.sort 1)) (.lam (.sort 2) (.var 3))) (.app (.lam (.sort 0) (.cn .nat)) (.app (.cn .nat) (.var 3)))) (.app (.lam (.var 2) (.lam (.sort 1) (.sort 1))) (.sort 1))), (.lam (.lam (.lam (.pi (.cn .zero) (.cn .nat)) (.cn .zero)) (.lam (.cn .zero) (.pi (.var 0) (.cn .nat)))) (.sort 2)), (.app (.sort 0) (.sort 0)), (.app (.app (.sort 2) (.lam (.app (.cn .nat) (.var 1)) (.pi (.var 4) (.cn .zero)))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.sort 0) (.cn .nat))) (.pi (.var 0) (.pi (.cn .zero) (.cn .nat))))), (.lam (.pi (.pi (.app (.cn .zero) (.var 2)) (.pi (.sort 1) (.cn .nat))) (.app (.pi (.cn .nat) (.var 4)) (.lam (.sort 0) (.cn .nat)))) (.lam (.lam (.var 3) (.app (.cn .nat) (.cn .nat))) (.lam (.lam (.sort 0) (.var 6)) (.pi (.var 1) (.sort 2)))))]) 0 (.app (.app (.app (.cn .nat) (.pi (.app (.sort 2) (.cn .zero)) (.lam (.cn .nat) (.var 5)))) (.app (.app (.pi (.cn .zero) (.cn .nat)) (.var 2)) (.cn .zero))) (.cn .zero)) = (.app (.app (.app (.cn .nat) (.pi (.app (.sort 2) (.cn .zero)) (.lam (.cn .nat) (.app (.app (.sort 2) (.lam (.app (.cn .nat) (.var 3)) (.pi (.var 6) (.cn .zero)))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.sort 0) (.cn .nat))) (.pi (.var 0) (.pi (.cn .zero) (.cn .nat)))))))) (.app (.app (.pi (.cn .zero) (.cn .nat)) (.app (.sort 0) (.sort 0))) (.cn .zero))) (.cn .zero)) := by decide
-- syntax 109/1
example : mapAt (imageFn []) 0 (.app (.cn .zero) (.cn .nat)) = (.app (.cn .zero) (.cn .nat)) := by decide
-- syntax 109/2
example : mapAt (imageFn [(.app (.lam (.app (.var 0) (.app (.cn .zero) (.var 2))) (.app (.pi (.cn .zero) (.sort 0)) (.pi (.var 1) (.cn .nat)))) (.sort 2)), (.pi (.lam (.cn .nat) (.cn .zero)) (.lam (.pi (.pi (.sort 2) (.cn .zero)) (.pi (.var 2) (.cn .zero))) (.app (.var 1) (.pi (.sort 0) (.cn .nat))))), (.pi (.cn .zero) (.lam (.cn .zero) (.lam (.cn .nat) (.lam (.sort 0) (.var 5)))))]) 0 (.lam (.pi (.var 0) (.lam (.lam (.pi (.cn .nat) (.cn .zero)) (.cn .zero)) (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.sort 1))))) (.app (.sort 2) (.pi (.lam (.pi (.cn .zero) (.sort 2)) (.lam (.cn .nat) (.var 1))) (.lam (.pi (.cn .nat) (.sort 1)) (.var 0))))) = (.lam (.pi (.app (.lam (.app (.var 0) (.app (.cn .zero) (.var 2))) (.app (.pi (.cn .zero) (.sort 0)) (.pi (.var 1) (.cn .nat)))) (.sort 2)) (.lam (.lam (.pi (.cn .nat) (.cn .zero)) (.cn .zero)) (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.sort 1))))) (.app (.sort 2) (.pi (.lam (.pi (.cn .zero) (.sort 2)) (.lam (.cn .nat) (.var 1))) (.lam (.pi (.cn .nat) (.sort 1)) (.var 0))))) := by decide
-- syntax 109/3
example : mapAt (imageFn []) 0 (.pi (.lam (.cn .zero) (.app (.app (.cn .zero) (.lam (.var 0) (.cn .zero))) (.lam (.lam (.cn .zero) (.cn .zero)) (.pi (.var 1) (.var 1))))) (.lam (.pi (.sort 2) (.lam (.pi (.sort 2) (.cn .zero)) (.app (.var 0) (.sort 0)))) (.app (.app (.cn .nat) (.pi (.cn .zero) (.var 2))) (.lam (.pi (.cn .zero) (.var 1)) (.var 1))))) = (.pi (.lam (.cn .zero) (.app (.app (.cn .zero) (.lam (.var 0) (.cn .zero))) (.lam (.lam (.cn .zero) (.cn .zero)) (.pi (.var 1) (.var 1))))) (.lam (.pi (.sort 2) (.lam (.pi (.sort 2) (.cn .zero)) (.app (.var 0) (.sort 0)))) (.app (.app (.cn .nat) (.pi (.cn .zero) (.var 2))) (.lam (.pi (.cn .zero) (.var 1)) (.var 1))))) := by decide
-- syntax 109/4
example : mapAt (imageFn [(.lam (.app (.pi (.lam (.sort 2) (.var 0)) (.cn .nat)) (.pi (.lam (.sort 0) (.var 0)) (.app (.var 0) (.cn .zero)))) (.cn .zero)), (.app (.pi (.app (.app (.cn .zero) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.lam (.var 0) (.lam (.sort 1) (.var 1)))) (.lam (.pi (.sort 1) (.app (.var 0) (.sort 0))) (.pi (.pi (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))), (.app (.sort 1) (.pi (.lam (.cn .nat) (.cn .zero)) (.app (.lam (.sort 2) (.sort 0)) (.lam (.cn .zero) (.sort 0))))), (.sort 0)]) 0 (.cn .nat) = (.cn .nat) := by decide
-- syntax 109/5
example : mapAt (imageFn [(.app (.cn .nat) (.cn .zero)), (.app (.lam (.cn .zero) (.lam (.pi (.var 0) (.sort 2)) (.sort 0))) (.app (.lam (.app (.cn .zero) (.sort 1)) (.cn .nat)) (.sort 0)))]) 0 (.pi (.pi (.pi (.var 0) (.cn .zero)) (.lam (.lam (.app (.sort 1) (.var 1)) (.cn .nat)) (.sort 0))) (.var 0)) = (.pi (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.cn .zero)) (.lam (.lam (.app (.sort 1) (.app (.cn .nat) (.cn .zero))) (.cn .nat)) (.sort 0))) (.var 0)) := by decide
-- syntax 109/6
example : mapAt (imageFn [(.pi (.lam (.var 1) (.app (.sort 1) (.lam (.cn .zero) (.var 3)))) (.app (.app (.pi (.cn .zero) (.var 1)) (.app (.cn .nat) (.cn .nat))) (.app (.pi (.var 0) (.var 3)) (.pi (.cn .nat) (.cn .zero))))), (.cn .zero)]) 0 (.lam (.app (.pi (.app (.pi (.sort 2) (.var 1)) (.pi (.var 1) (.cn .zero))) (.lam (.sort 0) (.lam (.cn .zero) (.cn .nat)))) (.cn .nat)) (.app (.app (.lam (.lam (.cn .zero) (.cn .zero)) (.app (.sort 0) (.sort 1))) (.lam (.cn .zero) (.pi (.var 0) (.var 0)))) (.var 1))) = (.lam (.app (.pi (.app (.pi (.sort 2) (.pi (.lam (.var 2) (.app (.sort 1) (.lam (.cn .zero) (.var 4)))) (.app (.app (.pi (.cn .zero) (.var 1)) (.app (.cn .nat) (.cn .nat))) (.app (.pi (.var 0) (.var 4)) (.pi (.cn .nat) (.cn .zero)))))) (.pi (.cn .zero) (.cn .zero))) (.lam (.sort 0) (.lam (.cn .zero) (.cn .nat)))) (.cn .nat)) (.app (.app (.lam (.lam (.cn .zero) (.cn .zero)) (.app (.sort 0) (.sort 1))) (.lam (.cn .zero) (.pi (.var 0) (.var 0)))) (.pi (.lam (.var 2) (.app (.sort 1) (.lam (.cn .zero) (.var 4)))) (.app (.app (.pi (.cn .zero) (.var 1)) (.app (.cn .nat) (.cn .nat))) (.app (.pi (.var 0) (.var 4)) (.pi (.cn .nat) (.cn .zero))))))) := by decide
-- syntax 109/7
example : mapAt (imageFn [(.lam (.app (.cn .nat) (.lam (.cn .nat) (.lam (.var 0) (.cn .zero)))) (.app (.cn .zero) (.pi (.lam (.cn .zero) (.var 0)) (.lam (.sort 0) (.cn .nat))))), (.app (.cn .nat) (.sort 2))]) 0 (.lam (.lam (.app (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.var 2) (.cn .nat))) (.app (.lam (.sort 0) (.sort 0)) (.app (.cn .zero) (.cn .zero)))) (.sort 0)) (.lam (.lam (.pi (.var 2) (.app (.var 1) (.cn .nat))) (.sort 0)) (.sort 2))) = (.lam (.lam (.app (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.app (.cn .nat) (.sort 2)) (.cn .nat))) (.app (.lam (.sort 0) (.sort 0)) (.app (.cn .zero) (.cn .zero)))) (.sort 0)) (.lam (.lam (.pi (.app (.cn .nat) (.sort 2)) (.app (.var 1) (.cn .nat))) (.sort 0)) (.sort 2))) := by decide
end SeedLeanFormal.Context081
#eval IO.println "SEEDLEAN081_CONTEXT_FIXTURES_COMPLETE"

/-! Additive syntax algebra. All previous typing and conversion rules are frozen.
The transport conclusions are local, not a general dependent substitution theorem. -/
namespace SeedLeanFormal.Naturality082
open SeedLeanFormal Context081 Dependent080
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def upRen (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

def ren (r : Nat → Nat) : Term → Term
  | .sort u => .sort u
  | .cn c => .cn c
  | .var i => .var (r i)
  | .pi a b => .pi (ren r a) (ren (upRen r) b)
  | .lam a b => .lam (ren r a) (ren (upRen r) b)
  | .app f x => .app (ren r f) (ren r x)

def upSub (s : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i+1 => ren Nat.succ (s i)

def psub (s : Nat → Term) : Term → Term
  | .sort u => .sort u
  | .cn c => .cn c
  | .var i => s i
  | .pi a b => .pi (psub s a) (psub (upSub s) b)
  | .lam a b => .lam (psub s a) (psub (upSub s) b)
  | .app f x => .app (psub s f) (psub s x)

theorem ren_congr (t : Term) (r q : Nat → Nat) (h : ∀ i, r i = q i) :
    ren r t = ren q t := by rw [funext h]

theorem psub_congr (t : Term) (s q : Nat → Term) (h : ∀ i, s i = q i) :
    psub s t = psub q t := by rw [funext h]

theorem upRen_comp (r q : Nat → Nat) :
    (fun i => upRen q (upRen r i)) = upRen (fun i => q (r i)) := by
  funext i
  cases i <;> rfl

theorem ren_comp (t : Term) (r q : Nat → Nat) :
    ren q (ren r t) = ren (fun i => q (r i)) t := by
  induction t generalizing r q with
  | sort u => rfl
  | cn c => rfl
  | var i => rfl
  | pi a b ia ib => simp only [ren, ia, ib, upRen_comp]
  | lam a b ia ib => simp only [ren, ia, ib, upRen_comp]
  | app f x ihf ix => simp only [ren, ihf, ix]

theorem ren_shift_up (t : Term) (r : Nat → Nat) :
    ren (upRen r) (ren Nat.succ t) = ren Nat.succ (ren r t) := by
  calc
    ren (upRen r) (ren Nat.succ t) = ren (fun i => upRen r (Nat.succ i)) t :=
      ren_comp t Nat.succ (upRen r)
    _ = ren Nat.succ (ren r t) := (ren_comp t r Nat.succ).symm

theorem upSub_ren (s : Nat → Term) (r : Nat → Nat) :
    (fun i => upSub s (upRen r i)) = upSub (fun i => s (r i)) := by
  funext i
  cases i <;> rfl

theorem psub_ren (t : Term) (s : Nat → Term) (r : Nat → Nat) :
    psub s (ren r t) = psub (fun i => s (r i)) t := by
  induction t generalizing s r with
  | sort u => rfl
  | cn c => rfl
  | var i => rfl
  | pi a b ia ib => simp only [ren, psub, ia, ib, upSub_ren]
  | lam a b ia ib => simp only [ren, psub, ia, ib, upSub_ren]
  | app f x ihf ix => simp only [ren, psub, ihf, ix]

theorem upRen_sub (r : Nat → Nat) (s : Nat → Term) :
    (fun i => ren (upRen r) (upSub s i)) = upSub (fun i => ren r (s i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact ren_shift_up (s i) r

theorem ren_psub (t : Term) (r : Nat → Nat) (s : Nat → Term) :
    ren r (psub s t) = psub (fun i => ren r (s i)) t := by
  induction t generalizing r s with
  | sort u => rfl
  | cn c => rfl
  | var i => rfl
  | pi a b ia ib => simp only [ren, psub, ia, ib, upRen_sub]
  | lam a b ia ib => simp only [ren, psub, ia, ib, upRen_sub]
  | app f x ihf ix => simp only [ren, psub, ihf, ix]

theorem psub_shift_up (t : Term) (s : Nat → Term) :
    psub (upSub s) (ren Nat.succ t) = ren Nat.succ (psub s t) := by
  calc
    psub (upSub s) (ren Nat.succ t) = psub (fun i => upSub s (Nat.succ i)) t :=
      psub_ren t (upSub s) Nat.succ
    _ = ren Nat.succ (psub s t) := (ren_psub t Nat.succ s).symm

theorem upSub_comp (s q : Nat → Term) :
    (fun i => psub (upSub q) (upSub s i)) = upSub (fun i => psub q (s i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact psub_shift_up (s i) q

theorem psub_comp (t : Term) (s q : Nat → Term) :
    psub q (psub s t) = psub (fun i => psub q (s i)) t := by
  induction t generalizing s q with
  | sort u => rfl
  | cn c => rfl
  | var i => rfl
  | pi a b ia ib => simp only [psub, ia, ib, upSub_comp]
  | lam a b ia ib => simp only [psub, ia, ib, upSub_comp]
  | app f x ihf ix => simp only [psub, ihf, ix]

theorem upSub_id : upSub Term.var = Term.var := by
  funext i
  cases i <;> rfl

theorem psub_id (t : Term) : psub Term.var t = t := by
  induction t with
  | sort u => rfl
  | cn c => rfl
  | var i => rfl
  | pi a b ia ib => simp only [psub, upSub_id, ia, ib]
  | lam a b ia ib => simp only [psub, upSub_id, ia, ib]
  | app f x ihf ix => simp only [psub, ihf, ix]

theorem composition_assoc (s q v : Nat → Term) :
    (fun i => psub v (psub q (s i))) =
    (fun i => psub (fun j => psub v (q j)) (s i)) := by
  funext i
  exact psub_comp (s i) q v

def renAt (r : Nat → Nat) (d i : Nat) : Nat :=
  if i < d then i else r (i-d)+d

theorem upRen_at (r : Nat → Nat) (d : Nat) :
    upRen (renAt r d) = renAt r (d+1) := by
  funext i
  cases i with
  | zero => simp [upRen, renAt]
  | succ i =>
    have he : i+1-(d+1) = i-d := by omega
    by_cases h : i < d
    · have h' : i+1 < d+1 := by omega
      simp [upRen, renAt, h, h']
    · have h' : ¬ i+1 < d+1 := by omega
      simp [upRen, renAt, h, h', he, Nat.add_assoc]

theorem ren_lift (t : Term) (a d : Nat) :
    ren (renAt (fun i => i+a) d) t = lift a d t := by
  induction t generalizing d with
  | sort u => rfl
  | cn c => rfl
  | var i =>
    by_cases h : i < d
    · have h' : ¬ d ≤ i := by omega
      simp [ren, renAt, lift, h, h']
    · have h' : d ≤ i := by omega
      simp only [ren, renAt, lift, h, h', ite_true, ite_false]
      congr 1 <;> omega
  | pi a b ia ib => simp only [ren, lift, upRen_at, ia, ib]
  | lam a b ia ib => simp only [ren, lift, upRen_at, ia, ib]
  | app f x ihf ix => simp only [ren, lift, ihf, ix]

theorem ren_succ (t : Term) : ren Nat.succ t = lift 1 0 t := by
  have h : renAt (fun i => i+1) 0 = Nat.succ := by
    funext i
    simp [renAt, Nat.succ_eq_add_one]
  rw [← h]
  exact ren_lift t 1 0

theorem lift_same_cutoff (t : Term) (a b d : Nat) :
    lift a d (lift b d t) = lift (b+a) d t := by
  induction t generalizing d with
  | sort u => rfl
  | cn c => rfl
  | var i =>
    by_cases h : d ≤ i
    · have h' : d ≤ i+b := by omega
      simp [lift, h, h', Nat.add_assoc]
    · simp [lift, h]
  | pi a b ia ib => simp only [lift, ia, ib]
  | lam a b ia ib => simp only [lift, ia, ib]
  | app f x ihf ix => simp only [lift, ihf, ix]

def subAt (s : Nat → Term) (d i : Nat) : Term :=
  if i < d then .var i else lift d 0 (s (i-d))

theorem upSub_at (s : Nat → Term) (d : Nat) :
    upSub (subAt s d) = subAt s (d+1) := by
  funext i
  cases i with
  | zero => simp [upSub, subAt]
  | succ i =>
    have he : i+1-(d+1) = i-d := by omega
    by_cases h : i < d
    · have h' : i+1 < d+1 := by omega
      simp [upSub, subAt, h, h', ren]
    · have h' : ¬ i+1 < d+1 := by omega
      simp only [upSub, subAt, h, h', ite_false, he, ren_succ, lift_same_cutoff]

theorem subAt_zero (s : Nat → Term) : subAt s 0 = s := by
  funext i
  simp [subAt, lift_zero]

theorem psub_at (t : Term) (s : Nat → Term) (d : Nat) :
    psub (subAt s d) t = mapAt s d t := by
  induction t generalizing d with
  | sort u => rfl
  | cn c => rfl
  | var i => rfl
  | pi a b ia ib => simp only [psub, mapAt, upSub_at, ia, ib]
  | lam a b ia ib => simp only [psub, mapAt, upSub_at, ia, ib]
  | app f x ihf ix => simp only [psub, mapAt, ihf, ix]

theorem psub_map_zero (t : Term) (s : Nat → Term) : psub s t = mapAt s 0 t := by
  simpa only [subAt_zero] using psub_at t s 0

theorem psub_head (x t : Term) : psub (headImage x) t = subst x 0 t := by
  rw [psub_map_zero, map_head_subst]

theorem psub_beta_natural (s : Nat → Term) (x b : Term) :
    psub s (psub (headImage x) b) =
    psub (headImage (psub s x)) (psub (upSub s) b) := by
  rw [psub_comp, psub_comp]
  apply psub_congr
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    change s i = psub (headImage (psub s x)) (ren Nat.succ (s i))
    rw [psub_ren]
    exact (psub_id (s i)).symm

theorem map_comp_zero (s q : Nat → Term) (t : Term) :
    mapAt q 0 (mapAt s 0 t) = mapAt (fun i => mapAt q 0 (s i)) 0 t := by
  simpa only [psub_map_zero] using psub_comp t s q

theorem subAt_comp (s q : Nat → Term) (d : Nat) :
    (fun i => psub (subAt q d) (subAt s d i)) =
    subAt (fun i => psub q (s i)) d := by
  induction d with
  | zero => simp only [subAt_zero]
  | succ d ih =>
    calc
      (fun i => psub (subAt q (d+1)) (subAt s (d+1) i)) =
          (fun i => psub (upSub (subAt q d)) (upSub (subAt s d) i)) := by
            simp only [upSub_at]
      _ = upSub (fun i => psub (subAt q d) (subAt s d i)) := upSub_comp _ _
      _ = subAt (fun i => psub q (s i)) (d+1) := by rw [ih, upSub_at]

theorem map_comp (s q : Nat → Term) (t : Term) (d : Nat) :
    mapAt q d (mapAt s d t) = mapAt (fun i => mapAt q 0 (s i)) d t := by
  calc
    mapAt q d (mapAt s d t) = psub (subAt q d) (psub (subAt s d) t) := by
      simp only [psub_at]
    _ = psub (fun i => psub (subAt q d) (subAt s d i)) t := psub_comp _ _ _
    _ = mapAt (fun i => mapAt q 0 (s i)) d t := by
      rw [subAt_comp, psub_at] <;> simp only [psub_map_zero]

theorem map_app_naturality (s : Nat → Term) (d : Nat) (x b : Term) :
    mapAt s d (subst x 0 b) =
    subst (mapAt s d x) 0 (mapAt s (d+1) b) := by
  simpa only [upSub_at, psub_head, psub_at] using psub_beta_natural (subAt s d) x b

theorem map_app_transport (e : Env) (h : Ctx) (s : Nat → Term) (d : Nat)
    (f x a b : Term)
    (hf : HasType e h (mapAt s d f) (mapAt s d (.pi a b)))
    (hx : HasType e h (mapAt s d x) (mapAt s d a)) :
    HasType e h (mapAt s d (.app f x)) (mapAt s d (subst x 0 b)) :=
  map_app e h s d f x a b hf hx (map_app_naturality s d x b)

theorem map_conversion (e : Env) (s : Nat → Term) (a b : Term)
    (h : Conv e a b) (closed : ∀ n decl, lookup n e = some decl → Scoped 0 decl.value)
    (d : Nat) : Conv e (mapAt s d a) (mapAt s d b) := by
  induction h generalizing d with
  | refl t => exact Conv.refl _
  | symm h ih => exact Conv.symm (ih d)
  | trans h k ih ik => exact Conv.trans (ih d) (ik d)
  | beta a b x =>
    rw [map_app_naturality]
    exact Conv.beta (mapAt s d a) (mapAt s (d+1) b) (mapAt s d x)
  | delta n decl hl =>
    rw [map_above_scope s decl.value d (scope_mono decl.value 0 d (closed n decl hl) (Nat.zero_le d))]
    exact Conv.delta n decl hl
  | iotaZero u p z step =>
    exact Conv.iotaZero u (mapAt s d p) (mapAt s d z) (mapAt s d step)
  | iotaSucc u p z step n =>
    exact Conv.iotaSucc u (mapAt s d p) (mapAt s d z) (mapAt s d step) (mapAt s d n)
  | app h k ih ik => exact Conv.app (ih d) (ik d)
  | pi h k ih ik => exact Conv.pi (ih d) (ik (d+1))
  | lam h k ih ik => exact Conv.lam (ih d) (ik (d+1))

theorem checked_map_conversion (e : Env) (s : Nat → Term) (a b : Term)
    (h : Conv e a b) (he : CheckedEnv e) (d : Nat) :
    Conv e (mapAt s d a) (mapAt s d b) :=
  map_conversion e s a b h
    (fun n decl hl => (checked_env_scope e he (n,decl) (lookup_member e n decl hl)).2) d

theorem map_conv_transport (e : Env) (h : Ctx) (s : Nat → Term) (d u : Nat)
    (t a b : Term) (he : CheckedEnv e)
    (ht : HasType e h (mapAt s d t) (mapAt s d a))
    (hc : Conv e a b)
    (hb : HasType e h (mapAt s d b) (.sort u)) :
    HasType e h (mapAt s d t) (mapAt s d b) :=
  map_conv e h s d u t a b ht (checked_map_conversion e s a b hc he d) hb

-- If the sequential transport has been checked, composition preserves that
-- very typing judgment. This does NOT derive typed images under a binder.
theorem typed_composition_transport (e : Env) (h : Ctx) (s q : Nat → Term)
    (t a : Term) (d : Nat)
    (ht : HasType e h (mapAt q d (mapAt s d t)) (mapAt q d (mapAt s d a))) :
    HasType e h (mapAt (fun i => mapAt q 0 (s i)) d t)
      (mapAt (fun i => mapAt q 0 (s i)) d a) := by
  simpa only [map_comp] using ht

-- Minimal counterexamples: orders and binder protection matter.
theorem capture_counterexample :
    psub (fun _ => Term.var 0) (.lam (.sort 0) (.var 1)) ≠
    .lam (.sort 0) (.var 0) := by decide

theorem sequential_counterexample :
    psub (fun i => if i=0 then Term.var 1 else if i=1 then Term.var 0 else Term.var i) (.var 0) ≠
    psub (fun i => if i=1 then Term.var 0 else Term.var i)
      (psub (fun i => if i=0 then Term.var 1 else Term.var i) (.var 0)) := by decide

end SeedLeanFormal.Naturality082
#print axioms SeedLeanFormal.Naturality082.ren_congr
#print axioms SeedLeanFormal.Naturality082.psub_congr
#print axioms SeedLeanFormal.Naturality082.upRen_comp
#print axioms SeedLeanFormal.Naturality082.ren_comp
#print axioms SeedLeanFormal.Naturality082.ren_shift_up
#print axioms SeedLeanFormal.Naturality082.upSub_ren
#print axioms SeedLeanFormal.Naturality082.psub_ren
#print axioms SeedLeanFormal.Naturality082.upRen_sub
#print axioms SeedLeanFormal.Naturality082.ren_psub
#print axioms SeedLeanFormal.Naturality082.psub_shift_up
#print axioms SeedLeanFormal.Naturality082.upSub_comp
#print axioms SeedLeanFormal.Naturality082.psub_comp
#print axioms SeedLeanFormal.Naturality082.upSub_id
#print axioms SeedLeanFormal.Naturality082.psub_id
#print axioms SeedLeanFormal.Naturality082.composition_assoc
#print axioms SeedLeanFormal.Naturality082.upRen_at
#print axioms SeedLeanFormal.Naturality082.ren_lift
#print axioms SeedLeanFormal.Naturality082.ren_succ
#print axioms SeedLeanFormal.Naturality082.lift_same_cutoff
#print axioms SeedLeanFormal.Naturality082.upSub_at
#print axioms SeedLeanFormal.Naturality082.subAt_zero
#print axioms SeedLeanFormal.Naturality082.psub_at
#print axioms SeedLeanFormal.Naturality082.psub_map_zero
#print axioms SeedLeanFormal.Naturality082.psub_head
#print axioms SeedLeanFormal.Naturality082.psub_beta_natural
#print axioms SeedLeanFormal.Naturality082.map_comp_zero
#print axioms SeedLeanFormal.Naturality082.subAt_comp
#print axioms SeedLeanFormal.Naturality082.map_comp
#print axioms SeedLeanFormal.Naturality082.map_app_naturality
#print axioms SeedLeanFormal.Naturality082.map_app_transport
#print axioms SeedLeanFormal.Naturality082.map_conversion
#print axioms SeedLeanFormal.Naturality082.checked_map_conversion
#print axioms SeedLeanFormal.Naturality082.map_conv_transport
#print axioms SeedLeanFormal.Naturality082.typed_composition_transport
#print axioms SeedLeanFormal.Naturality082.capture_counterexample
#print axioms SeedLeanFormal.Naturality082.sequential_counterexample
#eval IO.println "SEEDLEAN082_NATURALITY_SPEC_COMPLETE"


namespace SeedLeanFormal.Naturality082
open SeedLeanFormal Context081 Dependent080
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
-- capture
example : mapAt (imageFn [(.var 0)]) 0 (mapAt (imageFn [(.var 0)]) 0 (.lam (.cn .nat) (.var 1))) = (.lam (.cn .nat) (.var 1)) := by decide
example : mapAt (imageFn [(.var 0)]) 0 (.lam (.cn .nat) (.var 1)) = (.lam (.cn .nat) (.var 1)) := by decide
-- noncommute
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (mapAt (imageFn [(.var 1), (.var 0)]) 0 (.var 0)) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 0) = (.var 0) := by decide
example : ren (fun i => (([0, 0] : List Nat)[i]?).getD i) (ren (fun i => (([1, 0] : List Nat)[i]?).getD i) (.var 0)) = (.var 0) := by decide
-- simultaneous_swap
example : mapAt (imageFn [(.var 1), (.var 0)]) 0 (mapAt (imageFn [(.var 1), (.var 0)]) 0 (.app (.var 0) (.var 1))) = (.app (.var 0) (.var 1)) := by decide
example : mapAt (imageFn [(.var 0), (.var 1)]) 0 (.app (.var 0) (.var 1)) = (.app (.var 0) (.var 1)) := by decide
example : ren (fun i => (([1, 0] : List Nat)[i]?).getD i) (ren (fun i => (([1, 0] : List Nat)[i]?).getD i) (.app (.var 0) (.var 1))) = (.app (.var 0) (.var 1)) := by decide
-- nested_beta
example : mapAt (imageFn [(.var 0), (.app (.cn .succ) (.var 0))]) 0 (subst (.var 1) 0 (.lam (.cn .nat) (.lam (.cn .nat) (.app (.var 2) (.var 4))))) = (.lam (.cn .nat) (.lam (.cn .nat) (.app (.app (.cn .succ) (.var 2)) (.app (.cn .succ) (.var 2))))) := by decide
example : subst (mapAt (imageFn [(.var 0), (.app (.cn .succ) (.var 0))]) 0 (.var 1)) 0 (mapAt (imageFn [(.var 0), (.app (.cn .succ) (.var 0))]) 1 (.lam (.cn .nat) (.lam (.cn .nat) (.app (.var 2) (.var 4))))) = (.lam (.cn .nat) (.lam (.cn .nat) (.app (.app (.cn .succ) (.var 2)) (.app (.cn .succ) (.var 2))))) := by decide
-- beta_annotation
example : mapAt (imageFn [(.var 0)]) 0 (subst (.var 0) 0 (.pi (.var 0) (.var 2))) = (.pi (.var 0) (.var 1)) := by decide
example : subst (mapAt (imageFn [(.var 0)]) 0 (.var 0)) 0 (mapAt (imageFn [(.var 0)]) 1 (.pi (.var 0) (.var 2))) = (.pi (.var 0) (.var 1)) := by decide
-- dependent_close
example : mapAt (imageFn [(.cn .zero)]) 0 (mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.var 0)) = (.cn .zero) := by decide
example : mapAt (imageFn [(.cn .zero), (.cn .nat)]) 0 (.var 0) = (.cn .zero) := by decide
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.cn .nat)] [(.var 0), (.cn .nat)] (.var 0) (.var 1) = true := by decide
example : mapCheck [] 101 [(.cn .nat)] [] [(.cn .zero)] (.var 0) (.cn .nat) = true := by decide
example : mapCheck [] 101 [(.var 0), (.sort 1)] [] [(.cn .zero), (.cn .nat)] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.cn .zero), (.cn .nat)]) 0 (.var 1) = (.cn .nat) := by decide
-- dependent_identity
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (mapAt (imageFn [(.var 0), (.var 1)]) 0 (.lam (.var 1) (.var 1))) = (.lam (.cn .nat) (.var 1)) := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.lam (.var 1) (.var 1)) = (.lam (.cn .nat) (.var 1)) := by decide
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.var 0), (.sort 1)] [(.var 0), (.var 1)] (.lam (.var 1) (.var 1)) (.pi (.var 1) (.var 2)) = true := by decide
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.cn .nat)] [(.var 0), (.cn .nat)] (.lam (.var 1) (.var 1)) (.pi (.var 1) (.var 2)) = true := by decide
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.cn .nat)] [(.var 0), (.cn .nat)] (.lam (.var 1) (.var 1)) (.pi (.var 1) (.var 2)) = true := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.pi (.var 1) (.var 2)) = (.pi (.cn .nat) (.cn .nat)) := by decide
-- typed_application
example : mapAt (imageFn [(.cn .nat)]) 0 (mapAt (imageFn [(.var 0)]) 0 (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.var 0))) = (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) := by decide
example : mapAt (imageFn [(.cn .nat)]) 0 (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.var 0)) = (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) := by decide
example : mapCheck [] 101 [(.sort 1)] [(.sort 1)] [(.var 0)] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.var 0)) (.pi (.var 0) (.var 1)) = true := by decide
example : mapCheck [] 101 [(.sort 1)] [] [(.cn .nat)] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.var 0)) (.pi (.var 0) (.var 1)) = true := by decide
example : mapCheck [] 101 [(.sort 1)] [] [(.cn .nat)] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.var 0)) (.pi (.var 0) (.var 1)) = true := by decide
example : mapAt (imageFn [(.cn .nat)]) 0 (.pi (.var 0) (.var 1)) = (.pi (.cn .nat) (.cn .nat)) := by decide
-- typed_exchange_contract
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (mapAt (imageFn [(.var 1), (.var 0)]) 0 (.app (.cn .succ) (.var 1))) = (.app (.cn .succ) (.var 0)) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.app (.cn .succ) (.var 1)) = (.app (.cn .succ) (.var 0)) := by decide
example : mapCheck [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat), (.cn .nat)] [(.var 1), (.var 0)] (.app (.cn .succ) (.var 1)) (.cn .nat) = true := by decide
example : mapCheck [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat)] [(.var 0), (.var 0)] (.app (.cn .succ) (.var 0)) (.cn .nat) = true := by decide
example : mapCheck [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat)] [(.var 0), (.var 0)] (.app (.cn .succ) (.var 1)) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.cn .nat) = (.cn .nat) := by decide
-- typed_weakening
example : mapAt (imageFn [(.cn .zero), (.var 0)]) 0 (mapAt (imageFn [(.var 1)]) 0 (.var 0)) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0)]) 0 (.var 0) = (.var 0) := by decide
example : mapCheck [] 101 [(.cn .nat)] [(.cn .nat), (.cn .nat)] [(.var 1)] (.var 0) (.cn .nat) = true := by decide
example : mapCheck [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat)] [(.cn .zero), (.var 0)] (.var 1) (.cn .nat) = true := by decide
example : mapCheck [] 101 [(.cn .nat)] [(.cn .nat)] [(.var 0)] (.var 0) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 0)]) 0 (.cn .nat) = (.cn .nat) := by decide
-- empty
example : mapAt (imageFn []) 0 (mapAt (imageFn []) 0 (.cn .nat)) = (.cn .nat) := by decide
example : mapAt (imageFn []) 0 (.cn .nat) = (.cn .nat) := by decide
-- 101_compose_0
example : mapAt (imageFn [(.cn .zero), (.pi (.lam (.sort 2) (.lam (.cn .nat) (.cn .zero))) (.lam (.cn .zero) (.lam (.var 4) (.var 3))))]) 0 (mapAt (imageFn [(.app (.pi (.pi (.sort 1) (.sort 0)) (.pi (.cn .nat) (.var 2))) (.var 0)), (.lam (.pi (.pi (.sort 0) (.cn .zero)) (.sort 2)) (.pi (.pi (.cn .nat) (.sort 1)) (.cn .nat)))]) 0 (.cn .nat)) = (.cn .nat) := by decide
example : mapAt (imageFn [(.app (.pi (.pi (.sort 1) (.sort 0)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero)), (.lam (.pi (.pi (.sort 0) (.cn .zero)) (.sort 2)) (.pi (.pi (.cn .nat) (.sort 1)) (.cn .nat)))]) 0 (.cn .nat) = (.cn .nat) := by decide
-- 101_beta_0
example : mapAt (imageFn [(.app (.pi (.pi (.sort 1) (.sort 0)) (.pi (.cn .nat) (.var 2))) (.var 0)), (.lam (.pi (.pi (.sort 0) (.cn .zero)) (.sort 2)) (.pi (.pi (.cn .nat) (.sort 1)) (.cn .nat)))]) 0 (subst (.var 1) 0 (.cn .zero)) = (.cn .zero) := by decide
example : subst (mapAt (imageFn [(.app (.pi (.pi (.sort 1) (.sort 0)) (.pi (.cn .nat) (.var 2))) (.var 0)), (.lam (.pi (.pi (.sort 0) (.cn .zero)) (.sort 2)) (.pi (.pi (.cn .nat) (.sort 1)) (.cn .nat)))]) 0 (.var 1)) 0 (mapAt (imageFn [(.app (.pi (.pi (.sort 1) (.sort 0)) (.pi (.cn .nat) (.var 2))) (.var 0)), (.lam (.pi (.pi (.sort 0) (.cn .zero)) (.sort 2)) (.pi (.pi (.cn .nat) (.sort 1)) (.cn .nat)))]) 1 (.cn .zero)) = (.cn .zero) := by decide
-- 101_rename_0
example : mapAt (imageFn [(.var 1), (.var 0)]) 0 (mapAt (imageFn [(.var 1), (.var 0)]) 0 (.cn .nat)) = (.cn .nat) := by decide
example : mapAt (imageFn [(.var 0), (.var 1)]) 0 (.cn .nat) = (.cn .nat) := by decide
example : ren (fun i => (([1, 0] : List Nat)[i]?).getD i) (ren (fun i => (([1, 0] : List Nat)[i]?).getD i) (.cn .nat)) = (.cn .nat) := by decide
-- 101_compose_1
example : mapAt (imageFn [(.var 1)]) 0 (mapAt (imageFn []) 0 (.app (.lam (.lam (.lam (.app (.cn .nat) (.sort 1)) (.cn .nat)) (.pi (.pi (.sort 0) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.lam (.app (.sort 2) (.pi (.cn .zero) (.var 0))) (.app (.pi (.cn .zero) (.sort 2)) (.sort 0)))) (.cn .nat))) = (.app (.lam (.lam (.lam (.app (.cn .nat) (.sort 1)) (.cn .nat)) (.pi (.pi (.sort 0) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.lam (.app (.sort 2) (.pi (.cn .zero) (.var 0))) (.app (.pi (.cn .zero) (.sort 2)) (.sort 0)))) (.cn .nat)) := by decide
example : mapAt (imageFn []) 0 (.app (.lam (.lam (.lam (.app (.cn .nat) (.sort 1)) (.cn .nat)) (.pi (.pi (.sort 0) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.lam (.app (.sort 2) (.pi (.cn .zero) (.var 0))) (.app (.pi (.cn .zero) (.sort 2)) (.sort 0)))) (.cn .nat)) = (.app (.lam (.lam (.lam (.app (.cn .nat) (.sort 1)) (.cn .nat)) (.pi (.pi (.sort 0) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.lam (.app (.sort 2) (.pi (.cn .zero) (.var 0))) (.app (.pi (.cn .zero) (.sort 2)) (.sort 0)))) (.cn .nat)) := by decide
-- 101_beta_1
example : mapAt (imageFn []) 0 (subst (.pi (.app (.lam (.cn .zero) (.cn .nat)) (.app (.cn .zero) (.cn .zero))) (.lam (.cn .zero) (.lam (.var 1) (.cn .nat)))) 0 (.lam (.app (.cn .zero) (.lam (.app (.cn .zero) (.lam (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.sort 2)) (.pi (.cn .nat) (.cn .zero))))) (.cn .nat))) = (.lam (.app (.cn .zero) (.lam (.app (.cn .zero) (.lam (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.sort 2)) (.pi (.cn .nat) (.cn .zero))))) (.cn .nat)) := by decide
example : subst (mapAt (imageFn []) 0 (.pi (.app (.lam (.cn .zero) (.cn .nat)) (.app (.cn .zero) (.cn .zero))) (.lam (.cn .zero) (.lam (.var 1) (.cn .nat))))) 0 (mapAt (imageFn []) 1 (.lam (.app (.cn .zero) (.lam (.app (.cn .zero) (.lam (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.sort 2)) (.pi (.cn .nat) (.cn .zero))))) (.cn .nat))) = (.lam (.app (.cn .zero) (.lam (.app (.cn .zero) (.lam (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.sort 2)) (.pi (.cn .nat) (.cn .zero))))) (.cn .nat)) := by decide
-- 101_rename_1
example : mapAt (imageFn [(.var 2)]) 0 (mapAt (imageFn []) 0 (.app (.lam (.lam (.lam (.app (.cn .nat) (.sort 1)) (.cn .nat)) (.pi (.pi (.sort 0) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.lam (.app (.sort 2) (.pi (.cn .zero) (.var 0))) (.app (.pi (.cn .zero) (.sort 2)) (.sort 0)))) (.cn .nat))) = (.app (.lam (.lam (.lam (.app (.cn .nat) (.sort 1)) (.cn .nat)) (.pi (.pi (.sort 0) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.lam (.app (.sort 2) (.pi (.cn .zero) (.var 0))) (.app (.pi (.cn .zero) (.sort 2)) (.sort 0)))) (.cn .nat)) := by decide
example : mapAt (imageFn []) 0 (.app (.lam (.lam (.lam (.app (.cn .nat) (.sort 1)) (.cn .nat)) (.pi (.pi (.sort 0) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.lam (.app (.sort 2) (.pi (.cn .zero) (.var 0))) (.app (.pi (.cn .zero) (.sort 2)) (.sort 0)))) (.cn .nat)) = (.app (.lam (.lam (.lam (.app (.cn .nat) (.sort 1)) (.cn .nat)) (.pi (.pi (.sort 0) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.lam (.app (.sort 2) (.pi (.cn .zero) (.var 0))) (.app (.pi (.cn .zero) (.sort 2)) (.sort 0)))) (.cn .nat)) := by decide
example : ren (fun i => (([2] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.app (.lam (.lam (.lam (.app (.cn .nat) (.sort 1)) (.cn .nat)) (.pi (.pi (.sort 0) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.lam (.app (.sort 2) (.pi (.cn .zero) (.var 0))) (.app (.pi (.cn .zero) (.sort 2)) (.sort 0)))) (.cn .nat))) = (.app (.lam (.lam (.lam (.app (.cn .nat) (.sort 1)) (.cn .nat)) (.pi (.pi (.sort 0) (.sort 2)) (.pi (.cn .nat) (.sort 2)))) (.lam (.app (.sort 2) (.pi (.cn .zero) (.var 0))) (.app (.pi (.cn .zero) (.sort 2)) (.sort 0)))) (.cn .nat)) := by decide
-- 101_compose_2
example : mapAt (imageFn []) 0 (mapAt (imageFn [(.app (.lam (.cn .nat) (.var 0)) (.pi (.cn .zero) (.pi (.cn .zero) (.sort 0)))), (.cn .zero)]) 0 (.pi (.app (.var 0) (.pi (.cn .zero) (.lam (.var 0) (.lam (.var 3) (.cn .zero))))) (.var 1))) = (.pi (.app (.app (.lam (.cn .nat) (.var 0)) (.pi (.cn .zero) (.pi (.cn .zero) (.sort 0)))) (.pi (.cn .zero) (.lam (.var 0) (.lam (.cn .zero) (.cn .zero))))) (.app (.lam (.cn .nat) (.var 0)) (.pi (.cn .zero) (.pi (.cn .zero) (.sort 0))))) := by decide
example : mapAt (imageFn [(.app (.lam (.cn .nat) (.var 0)) (.pi (.cn .zero) (.pi (.cn .zero) (.sort 0)))), (.cn .zero)]) 0 (.pi (.app (.var 0) (.pi (.cn .zero) (.lam (.var 0) (.lam (.var 3) (.cn .zero))))) (.var 1)) = (.pi (.app (.app (.lam (.cn .nat) (.var 0)) (.pi (.cn .zero) (.pi (.cn .zero) (.sort 0)))) (.pi (.cn .zero) (.lam (.var 0) (.lam (.cn .zero) (.cn .zero))))) (.app (.lam (.cn .nat) (.var 0)) (.pi (.cn .zero) (.pi (.cn .zero) (.sort 0))))) := by decide
-- 101_beta_2
example : mapAt (imageFn [(.app (.lam (.cn .nat) (.var 0)) (.pi (.cn .zero) (.pi (.cn .zero) (.sort 0)))), (.cn .zero)]) 0 (subst (.var 0) 0 (.cn .zero)) = (.cn .zero) := by decide
example : subst (mapAt (imageFn [(.app (.lam (.cn .nat) (.var 0)) (.pi (.cn .zero) (.pi (.cn .zero) (.sort 0)))), (.cn .zero)]) 0 (.var 0)) 0 (mapAt (imageFn [(.app (.lam (.cn .nat) (.var 0)) (.pi (.cn .zero) (.pi (.cn .zero) (.sort 0)))), (.cn .zero)]) 1 (.cn .zero)) = (.cn .zero) := by decide
-- 101_compose_3
example : mapAt (imageFn [(.app (.cn .zero) (.cn .nat)), (.lam (.pi (.lam (.var 0) (.cn .zero)) (.pi (.var 0) (.cn .zero))) (.cn .zero)), (.lam (.app (.pi (.sort 1) (.var 2)) (.pi (.sort 0) (.cn .zero))) (.app (.pi (.sort 2) (.cn .nat)) (.app (.cn .zero) (.cn .zero))))]) 0 (mapAt (imageFn []) 0 (.cn .zero)) = (.cn .zero) := by decide
example : mapAt (imageFn []) 0 (.cn .zero) = (.cn .zero) := by decide
-- 101_beta_3
example : mapAt (imageFn []) 0 (subst (.pi (.cn .nat) (.pi (.pi (.cn .zero) (.var 0)) (.lam (.cn .nat) (.cn .zero)))) 0 (.var 0)) = (.pi (.cn .nat) (.pi (.pi (.cn .zero) (.var 0)) (.lam (.cn .nat) (.cn .zero)))) := by decide
example : subst (mapAt (imageFn []) 0 (.pi (.cn .nat) (.pi (.pi (.cn .zero) (.var 0)) (.lam (.cn .nat) (.cn .zero))))) 0 (mapAt (imageFn []) 1 (.var 0)) = (.pi (.cn .nat) (.pi (.pi (.cn .zero) (.var 0)) (.lam (.cn .nat) (.cn .zero)))) := by decide
-- 101_rename_3
example : mapAt (imageFn [(.var 1), (.var 0), (.var 0)]) 0 (mapAt (imageFn []) 0 (.cn .zero)) = (.cn .zero) := by decide
example : mapAt (imageFn []) 0 (.cn .zero) = (.cn .zero) := by decide
example : ren (fun i => (([1, 0, 0] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.cn .zero)) = (.cn .zero) := by decide
-- 101_compose_4
example : mapAt (imageFn [(.lam (.app (.sort 1) (.cn .nat)) (.var 0)), (.sort 2)]) 0 (mapAt (imageFn [(.app (.lam (.app (.sort 0) (.var 1)) (.pi (.cn .zero) (.sort 2))) (.lam (.app (.sort 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))), (.pi (.lam (.lam (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.var 2)))), (.app (.pi (.pi (.sort 1) (.sort 1)) (.lam (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.sort 2))), (.cn .zero)]) 0 (.app (.lam (.app (.app (.pi (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.sort 2))) (.app (.app (.cn .nat) (.sort 2)) (.app (.cn .nat) (.cn .zero)))) (.var 3)) (.pi (.pi (.pi (.lam (.cn .zero) (.var 3)) (.sort 0)) (.lam (.pi (.sort 1) (.cn .nat)) (.pi (.var 2) (.cn .nat)))) (.lam (.sort 0) (.app (.app (.sort 2) (.var 3)) (.pi (.cn .zero) (.sort 1))))))) = (.app (.lam (.app (.app (.pi (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.sort 2))) (.app (.app (.cn .nat) (.sort 2)) (.app (.cn .nat) (.cn .zero)))) (.app (.pi (.pi (.sort 1) (.sort 1)) (.lam (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.sort 2)))) (.pi (.pi (.pi (.lam (.cn .zero) (.app (.pi (.pi (.sort 1) (.sort 1)) (.lam (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.sort 2)))) (.sort 0)) (.lam (.pi (.sort 1) (.cn .nat)) (.pi (.app (.lam (.app (.sort 0) (.sort 2)) (.pi (.cn .zero) (.sort 2))) (.lam (.app (.sort 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))) (.cn .nat)))) (.lam (.sort 0) (.app (.app (.sort 2) (.pi (.lam (.lam (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.var 2))))) (.pi (.cn .zero) (.sort 1)))))) := by decide
example : mapAt (imageFn [(.app (.lam (.app (.sort 0) (.sort 2)) (.pi (.cn .zero) (.sort 2))) (.lam (.app (.sort 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))), (.pi (.lam (.lam (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.var 2)))), (.app (.pi (.pi (.sort 1) (.sort 1)) (.lam (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.sort 2))), (.cn .zero)]) 0 (.app (.lam (.app (.app (.pi (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.sort 2))) (.app (.app (.cn .nat) (.sort 2)) (.app (.cn .nat) (.cn .zero)))) (.var 3)) (.pi (.pi (.pi (.lam (.cn .zero) (.var 3)) (.sort 0)) (.lam (.pi (.sort 1) (.cn .nat)) (.pi (.var 2) (.cn .nat)))) (.lam (.sort 0) (.app (.app (.sort 2) (.var 3)) (.pi (.cn .zero) (.sort 1)))))) = (.app (.lam (.app (.app (.pi (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.sort 2))) (.app (.app (.cn .nat) (.sort 2)) (.app (.cn .nat) (.cn .zero)))) (.app (.pi (.pi (.sort 1) (.sort 1)) (.lam (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.sort 2)))) (.pi (.pi (.pi (.lam (.cn .zero) (.app (.pi (.pi (.sort 1) (.sort 1)) (.lam (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.sort 2)))) (.sort 0)) (.lam (.pi (.sort 1) (.cn .nat)) (.pi (.app (.lam (.app (.sort 0) (.sort 2)) (.pi (.cn .zero) (.sort 2))) (.lam (.app (.sort 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))) (.cn .nat)))) (.lam (.sort 0) (.app (.app (.sort 2) (.pi (.lam (.lam (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.var 2))))) (.pi (.cn .zero) (.sort 1)))))) := by decide
-- 101_beta_4
example : mapAt (imageFn [(.app (.lam (.app (.sort 0) (.var 1)) (.pi (.cn .zero) (.sort 2))) (.lam (.app (.sort 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))), (.pi (.lam (.lam (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.var 2)))), (.app (.pi (.pi (.sort 1) (.sort 1)) (.lam (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.sort 2))), (.cn .zero)]) 0 (subst (.cn .zero) 0 (.lam (.lam (.app (.app (.app (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.sort 2))) (.app (.lam (.cn .zero) (.sort 0)) (.app (.sort 1) (.cn .nat)))) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.cn .nat))) (.pi (.app (.app (.cn .nat) (.pi (.cn .nat) (.cn .zero))) (.pi (.pi (.var 5) (.cn .nat)) (.pi (.sort 0) (.cn .zero)))) (.lam (.var 2) (.pi (.app (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.var 6))))))) = (.lam (.lam (.app (.app (.app (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.sort 2))) (.app (.lam (.cn .zero) (.sort 0)) (.app (.sort 1) (.cn .nat)))) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.cn .nat))) (.pi (.app (.app (.cn .nat) (.pi (.cn .nat) (.cn .zero))) (.pi (.pi (.cn .zero) (.cn .nat)) (.pi (.sort 0) (.cn .zero)))) (.lam (.cn .zero) (.pi (.app (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.pi (.lam (.lam (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.var 2))))))))) := by decide
example : subst (mapAt (imageFn [(.app (.lam (.app (.sort 0) (.var 1)) (.pi (.cn .zero) (.sort 2))) (.lam (.app (.sort 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))), (.pi (.lam (.lam (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.var 2)))), (.app (.pi (.pi (.sort 1) (.sort 1)) (.lam (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.sort 2))), (.cn .zero)]) 0 (.cn .zero)) 0 (mapAt (imageFn [(.app (.lam (.app (.sort 0) (.var 1)) (.pi (.cn .zero) (.sort 2))) (.lam (.app (.sort 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))), (.pi (.lam (.lam (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.var 2)))), (.app (.pi (.pi (.sort 1) (.sort 1)) (.lam (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.sort 2))), (.cn .zero)]) 1 (.lam (.lam (.app (.app (.app (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.sort 2))) (.app (.lam (.cn .zero) (.sort 0)) (.app (.sort 1) (.cn .nat)))) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.cn .nat))) (.pi (.app (.app (.cn .nat) (.pi (.cn .nat) (.cn .zero))) (.pi (.pi (.var 5) (.cn .nat)) (.pi (.sort 0) (.cn .zero)))) (.lam (.var 2) (.pi (.app (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.var 6))))))) = (.lam (.lam (.app (.app (.app (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.sort 2))) (.app (.lam (.cn .zero) (.sort 0)) (.app (.sort 1) (.cn .nat)))) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.cn .nat))) (.pi (.app (.app (.cn .nat) (.pi (.cn .nat) (.cn .zero))) (.pi (.pi (.cn .zero) (.cn .nat)) (.pi (.sort 0) (.cn .zero)))) (.lam (.cn .zero) (.pi (.app (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.pi (.lam (.lam (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.var 2))))))))) := by decide
-- 101_compose_5
example : mapAt (imageFn []) 0 (mapAt (imageFn []) 0 (.app (.lam (.lam (.lam (.app (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.cn .zero) (.cn .nat)) (.lam (.var 0) (.var 0)))) (.pi (.app (.lam (.cn .zero) (.var 0)) (.sort 0)) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 2) (.var 1))))) (.sort 2))) = (.app (.lam (.lam (.lam (.app (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.cn .zero) (.cn .nat)) (.lam (.var 0) (.var 0)))) (.pi (.app (.lam (.cn .zero) (.var 0)) (.sort 0)) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 2) (.var 1))))) (.sort 2)) := by decide
example : mapAt (imageFn []) 0 (.app (.lam (.lam (.lam (.app (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.cn .zero) (.cn .nat)) (.lam (.var 0) (.var 0)))) (.pi (.app (.lam (.cn .zero) (.var 0)) (.sort 0)) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 2) (.var 1))))) (.sort 2)) = (.app (.lam (.lam (.lam (.app (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.cn .zero) (.cn .nat)) (.lam (.var 0) (.var 0)))) (.pi (.app (.lam (.cn .zero) (.var 0)) (.sort 0)) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 2) (.var 1))))) (.sort 2)) := by decide
-- 101_beta_5
example : mapAt (imageFn []) 0 (subst (.sort 0) 0 (.pi (.pi (.pi (.pi (.cn .zero) (.app (.cn .zero) (.cn .zero))) (.app (.app (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .zero)))) (.app (.lam (.sort 1) (.pi (.cn .zero) (.cn .nat))) (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 2) (.var 0))))) (.pi (.cn .zero) (.lam (.lam (.app (.cn .nat) (.var 2)) (.cn .nat)) (.pi (.var 3) (.lam (.sort 1) (.sort 0))))))) = (.pi (.pi (.pi (.pi (.cn .zero) (.app (.cn .zero) (.cn .zero))) (.app (.app (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .zero)))) (.app (.lam (.sort 1) (.pi (.cn .zero) (.cn .nat))) (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 2) (.var 0))))) (.pi (.cn .zero) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.cn .nat)) (.pi (.sort 0) (.lam (.sort 1) (.sort 0)))))) := by decide
example : subst (mapAt (imageFn []) 0 (.sort 0)) 0 (mapAt (imageFn []) 1 (.pi (.pi (.pi (.pi (.cn .zero) (.app (.cn .zero) (.cn .zero))) (.app (.app (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .zero)))) (.app (.lam (.sort 1) (.pi (.cn .zero) (.cn .nat))) (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 2) (.var 0))))) (.pi (.cn .zero) (.lam (.lam (.app (.cn .nat) (.var 2)) (.cn .nat)) (.pi (.var 3) (.lam (.sort 1) (.sort 0))))))) = (.pi (.pi (.pi (.pi (.cn .zero) (.app (.cn .zero) (.cn .zero))) (.app (.app (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .zero)))) (.app (.lam (.sort 1) (.pi (.cn .zero) (.cn .nat))) (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 2) (.var 0))))) (.pi (.cn .zero) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.cn .nat)) (.pi (.sort 0) (.lam (.sort 1) (.sort 0)))))) := by decide
-- 101_rename_5
example : mapAt (imageFn []) 0 (mapAt (imageFn []) 0 (.app (.lam (.lam (.lam (.app (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.cn .zero) (.cn .nat)) (.lam (.var 0) (.var 0)))) (.pi (.app (.lam (.cn .zero) (.var 0)) (.sort 0)) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 2) (.var 1))))) (.sort 2))) = (.app (.lam (.lam (.lam (.app (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.cn .zero) (.cn .nat)) (.lam (.var 0) (.var 0)))) (.pi (.app (.lam (.cn .zero) (.var 0)) (.sort 0)) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 2) (.var 1))))) (.sort 2)) := by decide
example : mapAt (imageFn []) 0 (.app (.lam (.lam (.lam (.app (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.cn .zero) (.cn .nat)) (.lam (.var 0) (.var 0)))) (.pi (.app (.lam (.cn .zero) (.var 0)) (.sort 0)) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 2) (.var 1))))) (.sort 2)) = (.app (.lam (.lam (.lam (.app (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.cn .zero) (.cn .nat)) (.lam (.var 0) (.var 0)))) (.pi (.app (.lam (.cn .zero) (.var 0)) (.sort 0)) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 2) (.var 1))))) (.sort 2)) := by decide
example : ren (fun i => (([] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.app (.lam (.lam (.lam (.app (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.cn .zero) (.cn .nat)) (.lam (.var 0) (.var 0)))) (.pi (.app (.lam (.cn .zero) (.var 0)) (.sort 0)) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 2) (.var 1))))) (.sort 2))) = (.app (.lam (.lam (.lam (.app (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.cn .zero) (.cn .nat)) (.lam (.var 0) (.var 0)))) (.pi (.app (.lam (.cn .zero) (.var 0)) (.sort 0)) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 2) (.var 1))))) (.sort 2)) := by decide
-- 102_compose_0
example : mapAt (imageFn [(.lam (.app (.pi (.cn .nat) (.var 2)) (.cn .nat)) (.app (.cn .nat) (.sort 0))), (.lam (.app (.pi (.sort 2) (.cn .zero)) (.lam (.sort 0) (.sort 2))) (.lam (.pi (.cn .zero) (.var 2)) (.lam (.cn .nat) (.cn .nat)))), (.lam (.pi (.pi (.sort 1) (.sort 0)) (.lam (.cn .nat) (.cn .nat))) (.lam (.pi (.var 1) (.var 4)) (.lam (.cn .nat) (.var 0)))), (.lam (.app (.pi (.sort 1) (.var 2)) (.app (.cn .nat) (.sort 1))) (.lam (.var 2) (.app (.cn .zero) (.cn .zero))))]) 0 (mapAt (imageFn []) 0 (.pi (.lam (.cn .zero) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.sort 1) (.sort 2)) (.lam (.sort 1) (.var 0))))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.var 2))) (.pi (.app (.sort 1) (.cn .zero)) (.var 2)))))) = (.pi (.lam (.cn .zero) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.sort 1) (.sort 2)) (.lam (.sort 1) (.var 0))))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.var 2))) (.pi (.app (.sort 1) (.cn .zero)) (.var 2))))) := by decide
example : mapAt (imageFn []) 0 (.pi (.lam (.cn .zero) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.sort 1) (.sort 2)) (.lam (.sort 1) (.var 0))))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.var 2))) (.pi (.app (.sort 1) (.cn .zero)) (.var 2))))) = (.pi (.lam (.cn .zero) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.sort 1) (.sort 2)) (.lam (.sort 1) (.var 0))))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.var 2))) (.pi (.app (.sort 1) (.cn .zero)) (.var 2))))) := by decide
-- 102_beta_0
example : mapAt (imageFn []) 0 (subst (.app (.lam (.cn .zero) (.lam (.cn .zero) (.cn .zero))) (.cn .zero)) 0 (.pi (.sort 1) (.app (.pi (.app (.var 1) (.lam (.cn .nat) (.var 2))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.sort 1)))) (.app (.pi (.cn .zero) (.app (.var 2) (.cn .zero))) (.lam (.sort 0) (.app (.var 0) (.var 0))))))) = (.pi (.sort 1) (.app (.pi (.app (.app (.lam (.cn .zero) (.lam (.cn .zero) (.cn .zero))) (.cn .zero)) (.lam (.cn .nat) (.app (.lam (.cn .zero) (.lam (.cn .zero) (.cn .zero))) (.cn .zero)))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.sort 1)))) (.app (.pi (.cn .zero) (.app (.app (.lam (.cn .zero) (.lam (.cn .zero) (.cn .zero))) (.cn .zero)) (.cn .zero))) (.lam (.sort 0) (.app (.var 0) (.var 0)))))) := by decide
example : subst (mapAt (imageFn []) 0 (.app (.lam (.cn .zero) (.lam (.cn .zero) (.cn .zero))) (.cn .zero))) 0 (mapAt (imageFn []) 1 (.pi (.sort 1) (.app (.pi (.app (.var 1) (.lam (.cn .nat) (.var 2))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.sort 1)))) (.app (.pi (.cn .zero) (.app (.var 2) (.cn .zero))) (.lam (.sort 0) (.app (.var 0) (.var 0))))))) = (.pi (.sort 1) (.app (.pi (.app (.app (.lam (.cn .zero) (.lam (.cn .zero) (.cn .zero))) (.cn .zero)) (.lam (.cn .nat) (.app (.lam (.cn .zero) (.lam (.cn .zero) (.cn .zero))) (.cn .zero)))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.sort 1)))) (.app (.pi (.cn .zero) (.app (.app (.lam (.cn .zero) (.lam (.cn .zero) (.cn .zero))) (.cn .zero)) (.cn .zero))) (.lam (.sort 0) (.app (.var 0) (.var 0)))))) := by decide
-- 102_rename_0
example : mapAt (imageFn [(.var 2), (.var 2), (.var 2), (.var 1)]) 0 (mapAt (imageFn []) 0 (.pi (.lam (.cn .zero) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.sort 1) (.sort 2)) (.lam (.sort 1) (.var 0))))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.var 2))) (.pi (.app (.sort 1) (.cn .zero)) (.var 2)))))) = (.pi (.lam (.cn .zero) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.sort 1) (.sort 2)) (.lam (.sort 1) (.var 0))))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.var 2))) (.pi (.app (.sort 1) (.cn .zero)) (.var 2))))) := by decide
example : mapAt (imageFn []) 0 (.pi (.lam (.cn .zero) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.sort 1) (.sort 2)) (.lam (.sort 1) (.var 0))))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.var 2))) (.pi (.app (.sort 1) (.cn .zero)) (.var 2))))) = (.pi (.lam (.cn .zero) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.sort 1) (.sort 2)) (.lam (.sort 1) (.var 0))))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.var 2))) (.pi (.app (.sort 1) (.cn .zero)) (.var 2))))) := by decide
example : ren (fun i => (([2, 2, 2, 1] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.pi (.lam (.cn .zero) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.sort 1) (.sort 2)) (.lam (.sort 1) (.var 0))))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.var 2))) (.pi (.app (.sort 1) (.cn .zero)) (.var 2)))))) = (.pi (.lam (.cn .zero) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.lam (.pi (.sort 1) (.sort 2)) (.lam (.sort 1) (.var 0))))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.pi (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.var 2))) (.pi (.app (.sort 1) (.cn .zero)) (.var 2))))) := by decide
-- 102_compose_1
example : mapAt (imageFn []) 0 (mapAt (imageFn [(.lam (.pi (.app (.cn .nat) (.sort 1)) (.pi (.cn .zero) (.sort 2))) (.lam (.cn .nat) (.pi (.var 1) (.cn .zero)))), (.sort 1), (.app (.app (.app (.sort 2) (.sort 2)) (.sort 1)) (.app (.sort 0) (.pi (.cn .nat) (.cn .nat)))), (.sort 1)]) 0 (.pi (.pi (.pi (.pi (.lam (.sort 1) (.sort 2)) (.pi (.cn .zero) (.sort 2))) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.var 5) (.sort 2)))) (.pi (.cn .zero) (.pi (.sort 0) (.var 2)))) (.pi (.pi (.app (.pi (.cn .nat) (.var 0)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.var 4) (.sort 0)) (.app (.sort 1) (.cn .nat)))) (.app (.var 2) (.var 4))))) = (.pi (.pi (.pi (.pi (.lam (.sort 1) (.sort 2)) (.pi (.cn .zero) (.sort 2))) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.sort 1) (.sort 2)))) (.pi (.cn .zero) (.pi (.sort 0) (.var 2)))) (.pi (.pi (.app (.pi (.cn .nat) (.var 0)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.app (.app (.app (.sort 2) (.sort 2)) (.sort 1)) (.app (.sort 0) (.pi (.cn .nat) (.cn .nat)))) (.sort 0)) (.app (.sort 1) (.cn .nat)))) (.app (.lam (.pi (.app (.cn .nat) (.sort 1)) (.pi (.cn .zero) (.sort 2))) (.lam (.cn .nat) (.pi (.var 1) (.cn .zero)))) (.app (.app (.app (.sort 2) (.sort 2)) (.sort 1)) (.app (.sort 0) (.pi (.cn .nat) (.cn .nat))))))) := by decide
example : mapAt (imageFn [(.lam (.pi (.app (.cn .nat) (.sort 1)) (.pi (.cn .zero) (.sort 2))) (.lam (.cn .nat) (.pi (.var 1) (.cn .zero)))), (.sort 1), (.app (.app (.app (.sort 2) (.sort 2)) (.sort 1)) (.app (.sort 0) (.pi (.cn .nat) (.cn .nat)))), (.sort 1)]) 0 (.pi (.pi (.pi (.pi (.lam (.sort 1) (.sort 2)) (.pi (.cn .zero) (.sort 2))) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.var 5) (.sort 2)))) (.pi (.cn .zero) (.pi (.sort 0) (.var 2)))) (.pi (.pi (.app (.pi (.cn .nat) (.var 0)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.var 4) (.sort 0)) (.app (.sort 1) (.cn .nat)))) (.app (.var 2) (.var 4)))) = (.pi (.pi (.pi (.pi (.lam (.sort 1) (.sort 2)) (.pi (.cn .zero) (.sort 2))) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.sort 1) (.sort 2)))) (.pi (.cn .zero) (.pi (.sort 0) (.var 2)))) (.pi (.pi (.app (.pi (.cn .nat) (.var 0)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.app (.app (.app (.sort 2) (.sort 2)) (.sort 1)) (.app (.sort 0) (.pi (.cn .nat) (.cn .nat)))) (.sort 0)) (.app (.sort 1) (.cn .nat)))) (.app (.lam (.pi (.app (.cn .nat) (.sort 1)) (.pi (.cn .zero) (.sort 2))) (.lam (.cn .nat) (.pi (.var 1) (.cn .zero)))) (.app (.app (.app (.sort 2) (.sort 2)) (.sort 1)) (.app (.sort 0) (.pi (.cn .nat) (.cn .nat))))))) := by decide
-- 102_beta_1
example : mapAt (imageFn [(.lam (.pi (.app (.cn .nat) (.sort 1)) (.pi (.cn .zero) (.sort 2))) (.lam (.cn .nat) (.pi (.var 1) (.cn .zero)))), (.sort 1), (.app (.app (.app (.sort 2) (.sort 2)) (.sort 1)) (.app (.sort 0) (.pi (.cn .nat) (.cn .nat)))), (.sort 1)]) 0 (subst (.var 1) 0 (.lam (.cn .nat) (.app (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.app (.cn .zero) (.var 4))) (.pi (.cn .nat) (.pi (.lam (.sort 2) (.cn .zero)) (.app (.var 5) (.cn .nat))))))) = (.lam (.cn .nat) (.app (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.app (.cn .zero) (.sort 1))) (.pi (.cn .nat) (.pi (.lam (.sort 2) (.cn .zero)) (.app (.sort 1) (.cn .nat)))))) := by decide
example : subst (mapAt (imageFn [(.lam (.pi (.app (.cn .nat) (.sort 1)) (.pi (.cn .zero) (.sort 2))) (.lam (.cn .nat) (.pi (.var 1) (.cn .zero)))), (.sort 1), (.app (.app (.app (.sort 2) (.sort 2)) (.sort 1)) (.app (.sort 0) (.pi (.cn .nat) (.cn .nat)))), (.sort 1)]) 0 (.var 1)) 0 (mapAt (imageFn [(.lam (.pi (.app (.cn .nat) (.sort 1)) (.pi (.cn .zero) (.sort 2))) (.lam (.cn .nat) (.pi (.var 1) (.cn .zero)))), (.sort 1), (.app (.app (.app (.sort 2) (.sort 2)) (.sort 1)) (.app (.sort 0) (.pi (.cn .nat) (.cn .nat)))), (.sort 1)]) 1 (.lam (.cn .nat) (.app (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.app (.cn .zero) (.var 4))) (.pi (.cn .nat) (.pi (.lam (.sort 2) (.cn .zero)) (.app (.var 5) (.cn .nat))))))) = (.lam (.cn .nat) (.app (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.app (.cn .zero) (.sort 1))) (.pi (.cn .nat) (.pi (.lam (.sort 2) (.cn .zero)) (.app (.sort 1) (.cn .nat)))))) := by decide
-- 102_compose_2
example : mapAt (imageFn [(.app (.lam (.cn .zero) (.pi (.cn .zero) (.sort 0))) (.pi (.cn .nat) (.lam (.cn .zero) (.cn .zero)))), (.cn .zero), (.lam (.lam (.pi (.var 0) (.cn .zero)) (.app (.cn .nat) (.var 1))) (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 2))))]) 0 (mapAt (imageFn [(.lam (.lam (.app (.var 0) (.cn .zero)) (.cn .nat)) (.lam (.sort 2) (.lam (.var 4) (.var 5)))), (.sort 2), (.pi (.pi (.var 2) (.cn .zero)) (.lam (.pi (.cn .zero) (.sort 1)) (.pi (.var 1) (.cn .nat))))]) 0 (.sort 0)) = (.sort 0) := by decide
example : mapAt (imageFn [(.lam (.lam (.app (.app (.lam (.cn .zero) (.pi (.cn .zero) (.sort 0))) (.pi (.cn .nat) (.lam (.cn .zero) (.cn .zero)))) (.cn .zero)) (.cn .nat)) (.lam (.sort 2) (.lam (.lam (.lam (.pi (.var 2) (.cn .zero)) (.app (.cn .nat) (.var 3))) (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 4)))) (.lam (.lam (.pi (.var 3) (.cn .zero)) (.app (.cn .nat) (.var 4))) (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 5))))))), (.sort 2), (.pi (.pi (.lam (.lam (.pi (.var 0) (.cn .zero)) (.app (.cn .nat) (.var 1))) (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 2)))) (.cn .zero)) (.lam (.pi (.cn .zero) (.sort 1)) (.pi (.var 1) (.cn .nat))))]) 0 (.sort 0) = (.sort 0) := by decide
-- 102_beta_2
example : mapAt (imageFn [(.lam (.lam (.app (.var 0) (.cn .zero)) (.cn .nat)) (.lam (.sort 2) (.lam (.var 4) (.var 5)))), (.sort 2), (.pi (.pi (.var 2) (.cn .zero)) (.lam (.pi (.cn .zero) (.sort 1)) (.pi (.var 1) (.cn .nat))))]) 0 (subst (.app (.var 0) (.app (.app (.cn .nat) (.sort 0)) (.pi (.sort 1) (.sort 2)))) 0 (.lam (.lam (.lam (.sort 0) (.sort 0)) (.lam (.pi (.app (.cn .zero) (.var 3)) (.lam (.cn .zero) (.cn .nat))) (.app (.pi (.var 5) (.sort 0)) (.var 5)))) (.app (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.lam (.var 3) (.sort 1))) (.app (.app (.cn .zero) (.cn .zero)) (.app (.sort 0) (.sort 0)))) (.pi (.app (.app (.cn .zero) (.cn .nat)) (.pi (.var 3) (.cn .zero))) (.lam (.lam (.cn .zero) (.var 3)) (.var 6)))))) = (.lam (.lam (.lam (.sort 0) (.sort 0)) (.lam (.pi (.app (.cn .zero) (.sort 2)) (.lam (.cn .zero) (.cn .nat))) (.app (.pi (.pi (.pi (.var 4) (.cn .zero)) (.lam (.pi (.cn .zero) (.sort 1)) (.pi (.var 1) (.cn .nat)))) (.sort 0)) (.pi (.pi (.var 4) (.cn .zero)) (.lam (.pi (.cn .zero) (.sort 1)) (.pi (.var 1) (.cn .nat))))))) (.app (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.lam (.lam (.lam (.app (.var 2) (.cn .zero)) (.cn .nat)) (.lam (.sort 2) (.lam (.var 6) (.var 7)))) (.sort 1))) (.app (.app (.cn .zero) (.cn .zero)) (.app (.sort 0) (.sort 0)))) (.pi (.app (.app (.cn .zero) (.cn .nat)) (.pi (.sort 2) (.cn .zero))) (.lam (.lam (.cn .zero) (.app (.lam (.lam (.app (.var 3) (.cn .zero)) (.cn .nat)) (.lam (.sort 2) (.lam (.var 7) (.var 8)))) (.app (.app (.cn .nat) (.sort 0)) (.pi (.sort 1) (.sort 2))))) (.pi (.pi (.var 5) (.cn .zero)) (.lam (.pi (.cn .zero) (.sort 1)) (.pi (.var 1) (.cn .nat)))))))) := by decide
example : subst (mapAt (imageFn [(.lam (.lam (.app (.var 0) (.cn .zero)) (.cn .nat)) (.lam (.sort 2) (.lam (.var 4) (.var 5)))), (.sort 2), (.pi (.pi (.var 2) (.cn .zero)) (.lam (.pi (.cn .zero) (.sort 1)) (.pi (.var 1) (.cn .nat))))]) 0 (.app (.var 0) (.app (.app (.cn .nat) (.sort 0)) (.pi (.sort 1) (.sort 2))))) 0 (mapAt (imageFn [(.lam (.lam (.app (.var 0) (.cn .zero)) (.cn .nat)) (.lam (.sort 2) (.lam (.var 4) (.var 5)))), (.sort 2), (.pi (.pi (.var 2) (.cn .zero)) (.lam (.pi (.cn .zero) (.sort 1)) (.pi (.var 1) (.cn .nat))))]) 1 (.lam (.lam (.lam (.sort 0) (.sort 0)) (.lam (.pi (.app (.cn .zero) (.var 3)) (.lam (.cn .zero) (.cn .nat))) (.app (.pi (.var 5) (.sort 0)) (.var 5)))) (.app (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.lam (.var 3) (.sort 1))) (.app (.app (.cn .zero) (.cn .zero)) (.app (.sort 0) (.sort 0)))) (.pi (.app (.app (.cn .zero) (.cn .nat)) (.pi (.var 3) (.cn .zero))) (.lam (.lam (.cn .zero) (.var 3)) (.var 6)))))) = (.lam (.lam (.lam (.sort 0) (.sort 0)) (.lam (.pi (.app (.cn .zero) (.sort 2)) (.lam (.cn .zero) (.cn .nat))) (.app (.pi (.pi (.pi (.var 4) (.cn .zero)) (.lam (.pi (.cn .zero) (.sort 1)) (.pi (.var 1) (.cn .nat)))) (.sort 0)) (.pi (.pi (.var 4) (.cn .zero)) (.lam (.pi (.cn .zero) (.sort 1)) (.pi (.var 1) (.cn .nat))))))) (.app (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.lam (.lam (.lam (.app (.var 2) (.cn .zero)) (.cn .nat)) (.lam (.sort 2) (.lam (.var 6) (.var 7)))) (.sort 1))) (.app (.app (.cn .zero) (.cn .zero)) (.app (.sort 0) (.sort 0)))) (.pi (.app (.app (.cn .zero) (.cn .nat)) (.pi (.sort 2) (.cn .zero))) (.lam (.lam (.cn .zero) (.app (.lam (.lam (.app (.var 3) (.cn .zero)) (.cn .nat)) (.lam (.sort 2) (.lam (.var 7) (.var 8)))) (.app (.app (.cn .nat) (.sort 0)) (.pi (.sort 1) (.sort 2))))) (.pi (.pi (.var 5) (.cn .zero)) (.lam (.pi (.cn .zero) (.sort 1)) (.pi (.var 1) (.cn .nat)))))))) := by decide
-- 102_rename_2
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0)]) 0 (mapAt (imageFn [(.var 2), (.var 0), (.var 1)]) 0 (.sort 0)) = (.sort 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0)]) 0 (.sort 0) = (.sort 0) := by decide
example : ren (fun i => (([0, 0, 0] : List Nat)[i]?).getD i) (ren (fun i => (([2, 0, 1] : List Nat)[i]?).getD i) (.sort 0)) = (.sort 0) := by decide
-- 102_compose_3
example : mapAt (imageFn [(.app (.sort 1) (.app (.cn .zero) (.pi (.cn .zero) (.var 0)))), (.pi (.pi (.cn .nat) (.pi (.var 0) (.cn .nat))) (.pi (.lam (.cn .nat) (.sort 1)) (.lam (.cn .nat) (.sort 1)))), (.lam (.pi (.lam (.sort 1) (.var 0)) (.app (.var 0) (.var 0))) (.lam (.pi (.cn .nat) (.var 1)) (.lam (.cn .zero) (.var 0)))), (.pi (.sort 1) (.var 0))]) 0 (mapAt (imageFn [(.app (.cn .nat) (.sort 1))]) 0 (.app (.pi (.var 0) (.lam (.pi (.app (.sort 2) (.sort 1)) (.lam (.var 0) (.var 3))) (.pi (.lam (.sort 2) (.cn .zero)) (.app (.cn .zero) (.cn .zero))))) (.var 0))) = (.app (.pi (.app (.cn .nat) (.sort 1)) (.lam (.pi (.app (.sort 2) (.sort 1)) (.lam (.var 0) (.app (.cn .nat) (.sort 1)))) (.pi (.lam (.sort 2) (.cn .zero)) (.app (.cn .zero) (.cn .zero))))) (.app (.cn .nat) (.sort 1))) := by decide
example : mapAt (imageFn [(.app (.cn .nat) (.sort 1))]) 0 (.app (.pi (.var 0) (.lam (.pi (.app (.sort 2) (.sort 1)) (.lam (.var 0) (.var 3))) (.pi (.lam (.sort 2) (.cn .zero)) (.app (.cn .zero) (.cn .zero))))) (.var 0)) = (.app (.pi (.app (.cn .nat) (.sort 1)) (.lam (.pi (.app (.sort 2) (.sort 1)) (.lam (.var 0) (.app (.cn .nat) (.sort 1)))) (.pi (.lam (.sort 2) (.cn .zero)) (.app (.cn .zero) (.cn .zero))))) (.app (.cn .nat) (.sort 1))) := by decide
-- 102_beta_3
example : mapAt (imageFn [(.app (.cn .nat) (.sort 1))]) 0 (subst (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.app (.var 0) (.cn .nat)) (.pi (.var 2) (.sort 1)))) 0 (.app (.app (.app (.app (.lam (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.var 0))) (.var 1)) (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.sort 1) (.sort 2))) (.pi (.pi (.sort 0) (.cn .zero)) (.app (.sort 2) (.sort 1))))) (.app (.cn .zero) (.app (.pi (.app (.sort 2) (.sort 1)) (.cn .nat)) (.app (.app (.cn .zero) (.var 1)) (.pi (.var 0) (.var 1))))))) = (.app (.app (.app (.app (.lam (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.var 0))) (.app (.cn .nat) (.sort 1))) (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.sort 1) (.sort 2))) (.pi (.pi (.sort 0) (.cn .zero)) (.app (.sort 2) (.sort 1))))) (.app (.cn .zero) (.app (.pi (.app (.sort 2) (.sort 1)) (.cn .nat)) (.app (.app (.cn .zero) (.app (.cn .nat) (.sort 1))) (.pi (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.app (.var 0) (.cn .nat)) (.pi (.app (.cn .nat) (.sort 1)) (.sort 1)))) (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.app (.var 0) (.cn .nat)) (.pi (.app (.cn .nat) (.sort 1)) (.sort 1))))))))) := by decide
example : subst (mapAt (imageFn [(.app (.cn .nat) (.sort 1))]) 0 (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.app (.var 0) (.cn .nat)) (.pi (.var 2) (.sort 1))))) 0 (mapAt (imageFn [(.app (.cn .nat) (.sort 1))]) 1 (.app (.app (.app (.app (.lam (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.var 0))) (.var 1)) (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.sort 1) (.sort 2))) (.pi (.pi (.sort 0) (.cn .zero)) (.app (.sort 2) (.sort 1))))) (.app (.cn .zero) (.app (.pi (.app (.sort 2) (.sort 1)) (.cn .nat)) (.app (.app (.cn .zero) (.var 1)) (.pi (.var 0) (.var 1))))))) = (.app (.app (.app (.app (.lam (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.var 0))) (.app (.cn .nat) (.sort 1))) (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.sort 1) (.sort 2))) (.pi (.pi (.sort 0) (.cn .zero)) (.app (.sort 2) (.sort 1))))) (.app (.cn .zero) (.app (.pi (.app (.sort 2) (.sort 1)) (.cn .nat)) (.app (.app (.cn .zero) (.app (.cn .nat) (.sort 1))) (.pi (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.app (.var 0) (.cn .nat)) (.pi (.app (.cn .nat) (.sort 1)) (.sort 1)))) (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.app (.var 0) (.cn .nat)) (.pi (.app (.cn .nat) (.sort 1)) (.sort 1))))))))) := by decide
-- 102_compose_4
example : mapAt (imageFn [(.var 0)]) 0 (mapAt (imageFn []) 0 (.cn .zero)) = (.cn .zero) := by decide
example : mapAt (imageFn []) 0 (.cn .zero) = (.cn .zero) := by decide
-- 102_beta_4
example : mapAt (imageFn []) 0 (subst (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 1) (.pi (.cn .zero) (.var 1)))) 0 (.app (.cn .zero) (.app (.var 0) (.pi (.pi (.pi (.var 0) (.sort 0)) (.app (.cn .nat) (.sort 2))) (.pi (.lam (.sort 2) (.sort 2)) (.var 2)))))) = (.app (.cn .zero) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 1) (.pi (.cn .zero) (.var 1)))) (.pi (.pi (.pi (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 1) (.pi (.cn .zero) (.var 1)))) (.sort 0)) (.app (.cn .nat) (.sort 2))) (.pi (.lam (.sort 2) (.sort 2)) (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 1) (.pi (.cn .zero) (.var 1)))))))) := by decide
example : subst (mapAt (imageFn []) 0 (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 1) (.pi (.cn .zero) (.var 1))))) 0 (mapAt (imageFn []) 1 (.app (.cn .zero) (.app (.var 0) (.pi (.pi (.pi (.var 0) (.sort 0)) (.app (.cn .nat) (.sort 2))) (.pi (.lam (.sort 2) (.sort 2)) (.var 2)))))) = (.app (.cn .zero) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 1) (.pi (.cn .zero) (.var 1)))) (.pi (.pi (.pi (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 1) (.pi (.cn .zero) (.var 1)))) (.sort 0)) (.app (.cn .nat) (.sort 2))) (.pi (.lam (.sort 2) (.sort 2)) (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 1) (.pi (.cn .zero) (.var 1)))))))) := by decide
-- 102_rename_4
example : mapAt (imageFn [(.var 1)]) 0 (mapAt (imageFn []) 0 (.cn .zero)) = (.cn .zero) := by decide
example : mapAt (imageFn []) 0 (.cn .zero) = (.cn .zero) := by decide
example : ren (fun i => (([1] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.cn .zero)) = (.cn .zero) := by decide
-- 102_compose_5
example : mapAt (imageFn [(.lam (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.sort 2) (.cn .zero))) (.pi (.cn .nat) (.cn .zero))), (.pi (.cn .zero) (.app (.pi (.cn .nat) (.sort 2)) (.lam (.sort 0) (.var 0)))), (.app (.pi (.cn .nat) (.app (.cn .zero) (.cn .nat))) (.lam (.pi (.sort 0) (.var 0)) (.pi (.cn .nat) (.cn .nat))))]) 0 (mapAt (imageFn [(.lam (.lam (.pi (.cn .nat) (.sort 1)) (.app (.sort 2) (.sort 0))) (.lam (.app (.cn .nat) (.cn .nat)) (.var 4))), (.cn .nat)]) 0 (.app (.pi (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.lam (.sort 0) (.var 1)) (.pi (.sort 1) (.sort 1)))) (.app (.app (.cn .zero) (.lam (.cn .zero) (.cn .nat))) (.pi (.pi (.cn .zero) (.sort 1)) (.lam (.var 1) (.sort 1))))) (.app (.lam (.var 1) (.pi (.lam (.sort 0) (.cn .nat)) (.cn .nat))) (.cn .nat)))) = (.app (.pi (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.lam (.sort 0) (.lam (.lam (.pi (.cn .nat) (.sort 1)) (.app (.sort 2) (.sort 0))) (.lam (.app (.cn .nat) (.cn .nat)) (.app (.pi (.cn .nat) (.app (.cn .zero) (.cn .nat))) (.lam (.pi (.sort 0) (.var 0)) (.pi (.cn .nat) (.cn .nat))))))) (.pi (.sort 1) (.sort 1)))) (.app (.app (.cn .zero) (.lam (.cn .zero) (.cn .nat))) (.pi (.pi (.cn .zero) (.sort 1)) (.lam (.var 1) (.sort 1))))) (.app (.lam (.cn .nat) (.pi (.lam (.sort 0) (.cn .nat)) (.cn .nat))) (.cn .nat))) := by decide
example : mapAt (imageFn [(.lam (.lam (.pi (.cn .nat) (.sort 1)) (.app (.sort 2) (.sort 0))) (.lam (.app (.cn .nat) (.cn .nat)) (.app (.pi (.cn .nat) (.app (.cn .zero) (.cn .nat))) (.lam (.pi (.sort 0) (.var 0)) (.pi (.cn .nat) (.cn .nat)))))), (.cn .nat)]) 0 (.app (.pi (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.lam (.sort 0) (.var 1)) (.pi (.sort 1) (.sort 1)))) (.app (.app (.cn .zero) (.lam (.cn .zero) (.cn .nat))) (.pi (.pi (.cn .zero) (.sort 1)) (.lam (.var 1) (.sort 1))))) (.app (.lam (.var 1) (.pi (.lam (.sort 0) (.cn .nat)) (.cn .nat))) (.cn .nat))) = (.app (.pi (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.lam (.sort 0) (.lam (.lam (.pi (.cn .nat) (.sort 1)) (.app (.sort 2) (.sort 0))) (.lam (.app (.cn .nat) (.cn .nat)) (.app (.pi (.cn .nat) (.app (.cn .zero) (.cn .nat))) (.lam (.pi (.sort 0) (.var 0)) (.pi (.cn .nat) (.cn .nat))))))) (.pi (.sort 1) (.sort 1)))) (.app (.app (.cn .zero) (.lam (.cn .zero) (.cn .nat))) (.pi (.pi (.cn .zero) (.sort 1)) (.lam (.var 1) (.sort 1))))) (.app (.lam (.cn .nat) (.pi (.lam (.sort 0) (.cn .nat)) (.cn .nat))) (.cn .nat))) := by decide
-- 102_beta_5
example : mapAt (imageFn [(.lam (.lam (.pi (.cn .nat) (.sort 1)) (.app (.sort 2) (.sort 0))) (.lam (.app (.cn .nat) (.cn .nat)) (.var 4))), (.cn .nat)]) 0 (subst (.pi (.cn .zero) (.var 1)) 0 (.var 0)) = (.pi (.cn .zero) (.lam (.lam (.pi (.cn .nat) (.sort 1)) (.app (.sort 2) (.sort 0))) (.lam (.app (.cn .nat) (.cn .nat)) (.var 5)))) := by decide
example : subst (mapAt (imageFn [(.lam (.lam (.pi (.cn .nat) (.sort 1)) (.app (.sort 2) (.sort 0))) (.lam (.app (.cn .nat) (.cn .nat)) (.var 4))), (.cn .nat)]) 0 (.pi (.cn .zero) (.var 1))) 0 (mapAt (imageFn [(.lam (.lam (.pi (.cn .nat) (.sort 1)) (.app (.sort 2) (.sort 0))) (.lam (.app (.cn .nat) (.cn .nat)) (.var 4))), (.cn .nat)]) 1 (.var 0)) = (.pi (.cn .zero) (.lam (.lam (.pi (.cn .nat) (.sort 1)) (.app (.sort 2) (.sort 0))) (.lam (.app (.cn .nat) (.cn .nat)) (.var 5)))) := by decide
-- 103_compose_0
example : mapAt (imageFn [(.cn .zero)]) 0 (mapAt (imageFn [(.lam (.pi (.lam (.sort 1) (.sort 0)) (.app (.cn .zero) (.var 0))) (.var 1)), (.pi (.sort 2) (.cn .zero)), (.var 0)]) 0 (.var 2)) = (.cn .zero) := by decide
example : mapAt (imageFn [(.lam (.pi (.lam (.sort 1) (.sort 0)) (.app (.cn .zero) (.var 0))) (.cn .zero)), (.pi (.sort 2) (.cn .zero)), (.cn .zero)]) 0 (.var 2) = (.cn .zero) := by decide
-- 103_beta_0
example : mapAt (imageFn [(.lam (.pi (.lam (.sort 1) (.sort 0)) (.app (.cn .zero) (.var 0))) (.var 1)), (.pi (.sort 2) (.cn .zero)), (.var 0)]) 0 (subst (.sort 0) 0 (.lam (.app (.app (.app (.cn .zero) (.pi (.var 3) (.cn .nat))) (.pi (.sort 2) (.cn .zero))) (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.cn .zero)) (.app (.pi (.sort 2) (.cn .zero)) (.lam (.sort 0) (.cn .zero))))) (.pi (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.var 4))) (.lam (.pi (.cn .zero) (.sort 0)) (.sort 2))) (.app (.app (.sort 2) (.lam (.sort 0) (.sort 2))) (.lam (.sort 1) (.pi (.cn .zero) (.var 6))))))) = (.lam (.app (.app (.app (.cn .zero) (.pi (.var 0) (.cn .nat))) (.pi (.sort 2) (.cn .zero))) (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.cn .zero)) (.app (.pi (.sort 2) (.cn .zero)) (.lam (.sort 0) (.cn .zero))))) (.pi (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.var 1))) (.lam (.pi (.cn .zero) (.sort 0)) (.sort 2))) (.app (.app (.sort 2) (.lam (.sort 0) (.sort 2))) (.lam (.sort 1) (.pi (.cn .zero) (.pi (.sort 2) (.cn .zero))))))) := by decide
example : subst (mapAt (imageFn [(.lam (.pi (.lam (.sort 1) (.sort 0)) (.app (.cn .zero) (.var 0))) (.var 1)), (.pi (.sort 2) (.cn .zero)), (.var 0)]) 0 (.sort 0)) 0 (mapAt (imageFn [(.lam (.pi (.lam (.sort 1) (.sort 0)) (.app (.cn .zero) (.var 0))) (.var 1)), (.pi (.sort 2) (.cn .zero)), (.var 0)]) 1 (.lam (.app (.app (.app (.cn .zero) (.pi (.var 3) (.cn .nat))) (.pi (.sort 2) (.cn .zero))) (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.cn .zero)) (.app (.pi (.sort 2) (.cn .zero)) (.lam (.sort 0) (.cn .zero))))) (.pi (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.var 4))) (.lam (.pi (.cn .zero) (.sort 0)) (.sort 2))) (.app (.app (.sort 2) (.lam (.sort 0) (.sort 2))) (.lam (.sort 1) (.pi (.cn .zero) (.var 6))))))) = (.lam (.app (.app (.app (.cn .zero) (.pi (.var 0) (.cn .nat))) (.pi (.sort 2) (.cn .zero))) (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.cn .zero)) (.app (.pi (.sort 2) (.cn .zero)) (.lam (.sort 0) (.cn .zero))))) (.pi (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.var 1))) (.lam (.pi (.cn .zero) (.sort 0)) (.sort 2))) (.app (.app (.sort 2) (.lam (.sort 0) (.sort 2))) (.lam (.sort 1) (.pi (.cn .zero) (.pi (.sort 2) (.cn .zero))))))) := by decide
-- 103_rename_0
example : mapAt (imageFn [(.var 0)]) 0 (mapAt (imageFn [(.var 0), (.var 0), (.var 0)]) 0 (.var 2)) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0)]) 0 (.var 2) = (.var 0) := by decide
example : ren (fun i => (([0] : List Nat)[i]?).getD i) (ren (fun i => (([0, 0, 0] : List Nat)[i]?).getD i) (.var 2)) = (.var 0) := by decide
-- 103_compose_1
example : mapAt (imageFn []) 0 (mapAt (imageFn [(.cn .nat), (.pi (.app (.pi (.sort 1) (.cn .zero)) (.lam (.cn .zero) (.sort 2))) (.app (.pi (.var 0) (.sort 0)) (.pi (.sort 1) (.var 0))))]) 0 (.pi (.cn .nat) (.pi (.pi (.app (.lam (.sort 0) (.cn .zero)) (.app (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero)))) (.lam (.cn .nat) (.app (.lam (.cn .nat) (.sort 0)) (.app (.sort 1) (.var 3))))))) = (.pi (.cn .nat) (.pi (.pi (.app (.lam (.sort 0) (.cn .zero)) (.app (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero)))) (.lam (.cn .nat) (.app (.lam (.cn .nat) (.sort 0)) (.app (.sort 1) (.cn .nat)))))) := by decide
example : mapAt (imageFn [(.cn .nat), (.pi (.app (.pi (.sort 1) (.cn .zero)) (.lam (.cn .zero) (.sort 2))) (.app (.pi (.var 0) (.sort 0)) (.pi (.sort 1) (.var 0))))]) 0 (.pi (.cn .nat) (.pi (.pi (.app (.lam (.sort 0) (.cn .zero)) (.app (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero)))) (.lam (.cn .nat) (.app (.lam (.cn .nat) (.sort 0)) (.app (.sort 1) (.var 3)))))) = (.pi (.cn .nat) (.pi (.pi (.app (.lam (.sort 0) (.cn .zero)) (.app (.cn .nat) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero)))) (.lam (.cn .nat) (.app (.lam (.cn .nat) (.sort 0)) (.app (.sort 1) (.cn .nat)))))) := by decide
-- 103_beta_1
example : mapAt (imageFn [(.cn .nat), (.pi (.app (.pi (.sort 1) (.cn .zero)) (.lam (.cn .zero) (.sort 2))) (.app (.pi (.var 0) (.sort 0)) (.pi (.sort 1) (.var 0))))]) 0 (subst (.cn .zero) 0 (.lam (.pi (.cn .zero) (.pi (.app (.pi (.sort 0) (.cn .nat)) (.sort 0)) (.app (.pi (.cn .zero) (.sort 0)) (.lam (.cn .zero) (.cn .nat))))) (.pi (.app (.lam (.app (.var 2) (.var 1)) (.app (.cn .nat) (.sort 1))) (.lam (.pi (.var 3) (.var 3)) (.app (.cn .zero) (.var 3)))) (.lam (.lam (.sort 0) (.sort 1)) (.lam (.pi (.sort 0) (.sort 1)) (.lam (.cn .zero) (.sort 0))))))) = (.lam (.pi (.cn .zero) (.pi (.app (.pi (.sort 0) (.cn .nat)) (.sort 0)) (.app (.pi (.cn .zero) (.sort 0)) (.lam (.cn .zero) (.cn .nat))))) (.pi (.app (.lam (.app (.cn .nat) (.cn .zero)) (.app (.cn .nat) (.sort 1))) (.lam (.pi (.pi (.app (.pi (.sort 1) (.cn .zero)) (.lam (.cn .zero) (.sort 2))) (.app (.pi (.var 0) (.sort 0)) (.pi (.sort 1) (.var 0)))) (.cn .nat)) (.app (.cn .zero) (.cn .nat)))) (.lam (.lam (.sort 0) (.sort 1)) (.lam (.pi (.sort 0) (.sort 1)) (.lam (.cn .zero) (.sort 0)))))) := by decide
example : subst (mapAt (imageFn [(.cn .nat), (.pi (.app (.pi (.sort 1) (.cn .zero)) (.lam (.cn .zero) (.sort 2))) (.app (.pi (.var 0) (.sort 0)) (.pi (.sort 1) (.var 0))))]) 0 (.cn .zero)) 0 (mapAt (imageFn [(.cn .nat), (.pi (.app (.pi (.sort 1) (.cn .zero)) (.lam (.cn .zero) (.sort 2))) (.app (.pi (.var 0) (.sort 0)) (.pi (.sort 1) (.var 0))))]) 1 (.lam (.pi (.cn .zero) (.pi (.app (.pi (.sort 0) (.cn .nat)) (.sort 0)) (.app (.pi (.cn .zero) (.sort 0)) (.lam (.cn .zero) (.cn .nat))))) (.pi (.app (.lam (.app (.var 2) (.var 1)) (.app (.cn .nat) (.sort 1))) (.lam (.pi (.var 3) (.var 3)) (.app (.cn .zero) (.var 3)))) (.lam (.lam (.sort 0) (.sort 1)) (.lam (.pi (.sort 0) (.sort 1)) (.lam (.cn .zero) (.sort 0))))))) = (.lam (.pi (.cn .zero) (.pi (.app (.pi (.sort 0) (.cn .nat)) (.sort 0)) (.app (.pi (.cn .zero) (.sort 0)) (.lam (.cn .zero) (.cn .nat))))) (.pi (.app (.lam (.app (.cn .nat) (.cn .zero)) (.app (.cn .nat) (.sort 1))) (.lam (.pi (.pi (.app (.pi (.sort 1) (.cn .zero)) (.lam (.cn .zero) (.sort 2))) (.app (.pi (.var 0) (.sort 0)) (.pi (.sort 1) (.var 0)))) (.cn .nat)) (.app (.cn .zero) (.cn .nat)))) (.lam (.lam (.sort 0) (.sort 1)) (.lam (.pi (.sort 0) (.sort 1)) (.lam (.cn .zero) (.sort 0)))))) := by decide
-- 103_compose_2
example : mapAt (imageFn [(.app (.pi (.app (.cn .nat) (.var 0)) (.sort 2)) (.cn .nat)), (.pi (.app (.app (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))))]) 0 (mapAt (imageFn [(.pi (.sort 2) (.var 2)), (.pi (.pi (.pi (.sort 0) (.var 2)) (.lam (.var 1) (.cn .nat))) (.pi (.pi (.var 2) (.cn .nat)) (.pi (.cn .zero) (.sort 0)))), (.var 0)]) 0 (.lam (.pi (.cn .nat) (.app (.sort 2) (.lam (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.sort 2))))) (.lam (.pi (.var 3) (.cn .zero)) (.app (.app (.app (.sort 1) (.var 2)) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.cn .nat))))))) = (.lam (.pi (.cn .nat) (.app (.sort 2) (.lam (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.sort 2))))) (.lam (.pi (.app (.pi (.app (.cn .nat) (.var 1)) (.sort 2)) (.cn .nat)) (.cn .zero)) (.app (.app (.app (.sort 1) (.pi (.sort 2) (.pi (.app (.app (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero)))))) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.cn .nat)))))) := by decide
example : mapAt (imageFn [(.pi (.sort 2) (.pi (.app (.app (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))))), (.pi (.pi (.pi (.sort 0) (.pi (.app (.app (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))))) (.lam (.app (.pi (.app (.cn .nat) (.var 1)) (.sort 2)) (.cn .nat)) (.cn .nat))) (.pi (.pi (.pi (.app (.app (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero)))) (.cn .nat)) (.pi (.cn .zero) (.sort 0)))), (.app (.pi (.app (.cn .nat) (.var 0)) (.sort 2)) (.cn .nat))]) 0 (.lam (.pi (.cn .nat) (.app (.sort 2) (.lam (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.sort 2))))) (.lam (.pi (.var 3) (.cn .zero)) (.app (.app (.app (.sort 1) (.var 2)) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.cn .nat)))))) = (.lam (.pi (.cn .nat) (.app (.sort 2) (.lam (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.sort 2))))) (.lam (.pi (.app (.pi (.app (.cn .nat) (.var 1)) (.sort 2)) (.cn .nat)) (.cn .zero)) (.app (.app (.app (.sort 1) (.pi (.sort 2) (.pi (.app (.app (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero)))))) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.cn .nat)))))) := by decide
-- 103_beta_2
example : mapAt (imageFn [(.pi (.sort 2) (.var 2)), (.pi (.pi (.pi (.sort 0) (.var 2)) (.lam (.var 1) (.cn .nat))) (.pi (.pi (.var 2) (.cn .nat)) (.pi (.cn .zero) (.sort 0)))), (.var 0)]) 0 (subst (.app (.app (.lam (.var 2) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.cn .nat)) 0 (.lam (.cn .nat) (.app (.var 2) (.cn .nat)))) = (.lam (.cn .nat) (.app (.pi (.sort 2) (.var 3)) (.cn .nat))) := by decide
example : subst (mapAt (imageFn [(.pi (.sort 2) (.var 2)), (.pi (.pi (.pi (.sort 0) (.var 2)) (.lam (.var 1) (.cn .nat))) (.pi (.pi (.var 2) (.cn .nat)) (.pi (.cn .zero) (.sort 0)))), (.var 0)]) 0 (.app (.app (.lam (.var 2) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.cn .nat))) 0 (mapAt (imageFn [(.pi (.sort 2) (.var 2)), (.pi (.pi (.pi (.sort 0) (.var 2)) (.lam (.var 1) (.cn .nat))) (.pi (.pi (.var 2) (.cn .nat)) (.pi (.cn .zero) (.sort 0)))), (.var 0)]) 1 (.lam (.cn .nat) (.app (.var 2) (.cn .nat)))) = (.lam (.cn .nat) (.app (.pi (.sort 2) (.var 3)) (.cn .nat))) := by decide
-- 103_rename_2
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (mapAt (imageFn [(.var 0), (.var 1), (.var 0)]) 0 (.lam (.pi (.cn .nat) (.app (.sort 2) (.lam (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.sort 2))))) (.lam (.pi (.var 3) (.cn .zero)) (.app (.app (.app (.sort 1) (.var 2)) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.cn .nat))))))) = (.lam (.pi (.cn .nat) (.app (.sort 2) (.lam (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.sort 2))))) (.lam (.pi (.var 1) (.cn .zero)) (.app (.app (.app (.sort 1) (.var 2)) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.cn .nat)))))) := by decide
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0)]) 0 (.lam (.pi (.cn .nat) (.app (.sort 2) (.lam (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.sort 2))))) (.lam (.pi (.var 3) (.cn .zero)) (.app (.app (.app (.sort 1) (.var 2)) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.cn .nat)))))) = (.lam (.pi (.cn .nat) (.app (.sort 2) (.lam (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.sort 2))))) (.lam (.pi (.var 1) (.cn .zero)) (.app (.app (.app (.sort 1) (.var 2)) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.cn .nat)))))) := by decide
example : ren (fun i => (([0, 0] : List Nat)[i]?).getD i) (ren (fun i => (([0, 1, 0] : List Nat)[i]?).getD i) (.lam (.pi (.cn .nat) (.app (.sort 2) (.lam (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.sort 2))))) (.lam (.pi (.var 3) (.cn .zero)) (.app (.app (.app (.sort 1) (.var 2)) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.cn .nat))))))) = (.lam (.pi (.cn .nat) (.app (.sort 2) (.lam (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.sort 2))))) (.lam (.pi (.var 1) (.cn .zero)) (.app (.app (.app (.sort 1) (.var 2)) (.pi (.var 1) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.cn .nat)))))) := by decide
-- 103_compose_3
example : mapAt (imageFn [(.pi (.lam (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.lam (.pi (.var 0) (.cn .zero)) (.pi (.sort 0) (.cn .nat)))), (.app (.lam (.cn .zero) (.app (.cn .nat) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))))]) 0 (mapAt (imageFn [(.app (.lam (.pi (.sort 1) (.cn .zero)) (.lam (.sort 1) (.cn .zero))) (.app (.pi (.sort 0) (.sort 1)) (.pi (.sort 2) (.sort 0)))), (.app (.sort 2) (.pi (.app (.cn .nat) (.cn .nat)) (.cn .nat))), (.lam (.lam (.lam (.sort 2) (.cn .nat)) (.sort 0)) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat))))]) 0 (.app (.lam (.pi (.lam (.app (.sort 1) (.var 2)) (.app (.cn .nat) (.sort 0))) (.app (.app (.cn .nat) (.cn .zero)) (.lam (.sort 0) (.cn .nat)))) (.var 0)) (.lam (.lam (.sort 0) (.pi (.app (.var 3) (.cn .zero)) (.var 2))) (.app (.pi (.app (.sort 0) (.cn .nat)) (.app (.sort 1) (.cn .zero))) (.sort 1))))) = (.app (.lam (.pi (.lam (.app (.sort 1) (.lam (.lam (.lam (.sort 2) (.cn .nat)) (.sort 0)) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat))))) (.app (.cn .nat) (.sort 0))) (.app (.app (.cn .nat) (.cn .zero)) (.lam (.sort 0) (.cn .nat)))) (.var 0)) (.lam (.lam (.sort 0) (.pi (.app (.lam (.lam (.lam (.sort 2) (.cn .nat)) (.sort 0)) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat)))) (.cn .zero)) (.app (.lam (.pi (.sort 1) (.cn .zero)) (.lam (.sort 1) (.cn .zero))) (.app (.pi (.sort 0) (.sort 1)) (.pi (.sort 2) (.sort 0)))))) (.app (.pi (.app (.sort 0) (.cn .nat)) (.app (.sort 1) (.cn .zero))) (.sort 1)))) := by decide
example : mapAt (imageFn [(.app (.lam (.pi (.sort 1) (.cn .zero)) (.lam (.sort 1) (.cn .zero))) (.app (.pi (.sort 0) (.sort 1)) (.pi (.sort 2) (.sort 0)))), (.app (.sort 2) (.pi (.app (.cn .nat) (.cn .nat)) (.cn .nat))), (.lam (.lam (.lam (.sort 2) (.cn .nat)) (.sort 0)) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat))))]) 0 (.app (.lam (.pi (.lam (.app (.sort 1) (.var 2)) (.app (.cn .nat) (.sort 0))) (.app (.app (.cn .nat) (.cn .zero)) (.lam (.sort 0) (.cn .nat)))) (.var 0)) (.lam (.lam (.sort 0) (.pi (.app (.var 3) (.cn .zero)) (.var 2))) (.app (.pi (.app (.sort 0) (.cn .nat)) (.app (.sort 1) (.cn .zero))) (.sort 1)))) = (.app (.lam (.pi (.lam (.app (.sort 1) (.lam (.lam (.lam (.sort 2) (.cn .nat)) (.sort 0)) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat))))) (.app (.cn .nat) (.sort 0))) (.app (.app (.cn .nat) (.cn .zero)) (.lam (.sort 0) (.cn .nat)))) (.var 0)) (.lam (.lam (.sort 0) (.pi (.app (.lam (.lam (.lam (.sort 2) (.cn .nat)) (.sort 0)) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat)))) (.cn .zero)) (.app (.lam (.pi (.sort 1) (.cn .zero)) (.lam (.sort 1) (.cn .zero))) (.app (.pi (.sort 0) (.sort 1)) (.pi (.sort 2) (.sort 0)))))) (.app (.pi (.app (.sort 0) (.cn .nat)) (.app (.sort 1) (.cn .zero))) (.sort 1)))) := by decide
-- 103_beta_3
example : mapAt (imageFn [(.app (.lam (.pi (.sort 1) (.cn .zero)) (.lam (.sort 1) (.cn .zero))) (.app (.pi (.sort 0) (.sort 1)) (.pi (.sort 2) (.sort 0)))), (.app (.sort 2) (.pi (.app (.cn .nat) (.cn .nat)) (.cn .nat))), (.lam (.lam (.lam (.sort 2) (.cn .nat)) (.sort 0)) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat))))]) 0 (subst (.lam (.app (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 2))) (.lam (.cn .nat) (.app (.sort 2) (.sort 2)))) 0 (.app (.pi (.pi (.sort 1) (.cn .zero)) (.pi (.app (.cn .nat) (.pi (.cn .zero) (.cn .nat))) (.lam (.pi (.var 1) (.sort 0)) (.lam (.sort 0) (.cn .nat))))) (.pi (.lam (.lam (.pi (.sort 1) (.sort 1)) (.lam (.var 4) (.sort 1))) (.app (.cn .nat) (.app (.cn .nat) (.cn .nat)))) (.app (.lam (.app (.cn .zero) (.var 0)) (.sort 2)) (.lam (.lam (.cn .zero) (.sort 2)) (.pi (.cn .zero) (.cn .nat))))))) = (.app (.pi (.pi (.sort 1) (.cn .zero)) (.pi (.app (.cn .nat) (.pi (.cn .zero) (.cn .nat))) (.lam (.pi (.var 1) (.sort 0)) (.lam (.sort 0) (.cn .nat))))) (.pi (.lam (.lam (.pi (.sort 1) (.sort 1)) (.lam (.lam (.lam (.lam (.sort 2) (.cn .nat)) (.sort 0)) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat)))) (.sort 1))) (.app (.cn .nat) (.app (.cn .nat) (.cn .nat)))) (.app (.lam (.app (.cn .zero) (.var 0)) (.sort 2)) (.lam (.lam (.cn .zero) (.sort 2)) (.pi (.cn .zero) (.cn .nat)))))) := by decide
example : subst (mapAt (imageFn [(.app (.lam (.pi (.sort 1) (.cn .zero)) (.lam (.sort 1) (.cn .zero))) (.app (.pi (.sort 0) (.sort 1)) (.pi (.sort 2) (.sort 0)))), (.app (.sort 2) (.pi (.app (.cn .nat) (.cn .nat)) (.cn .nat))), (.lam (.lam (.lam (.sort 2) (.cn .nat)) (.sort 0)) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat))))]) 0 (.lam (.app (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 2))) (.lam (.cn .nat) (.app (.sort 2) (.sort 2))))) 0 (mapAt (imageFn [(.app (.lam (.pi (.sort 1) (.cn .zero)) (.lam (.sort 1) (.cn .zero))) (.app (.pi (.sort 0) (.sort 1)) (.pi (.sort 2) (.sort 0)))), (.app (.sort 2) (.pi (.app (.cn .nat) (.cn .nat)) (.cn .nat))), (.lam (.lam (.lam (.sort 2) (.cn .nat)) (.sort 0)) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat))))]) 1 (.app (.pi (.pi (.sort 1) (.cn .zero)) (.pi (.app (.cn .nat) (.pi (.cn .zero) (.cn .nat))) (.lam (.pi (.var 1) (.sort 0)) (.lam (.sort 0) (.cn .nat))))) (.pi (.lam (.lam (.pi (.sort 1) (.sort 1)) (.lam (.var 4) (.sort 1))) (.app (.cn .nat) (.app (.cn .nat) (.cn .nat)))) (.app (.lam (.app (.cn .zero) (.var 0)) (.sort 2)) (.lam (.lam (.cn .zero) (.sort 2)) (.pi (.cn .zero) (.cn .nat))))))) = (.app (.pi (.pi (.sort 1) (.cn .zero)) (.pi (.app (.cn .nat) (.pi (.cn .zero) (.cn .nat))) (.lam (.pi (.var 1) (.sort 0)) (.lam (.sort 0) (.cn .nat))))) (.pi (.lam (.lam (.pi (.sort 1) (.sort 1)) (.lam (.lam (.lam (.lam (.sort 2) (.cn .nat)) (.sort 0)) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.cn .zero) (.cn .nat)))) (.sort 1))) (.app (.cn .nat) (.app (.cn .nat) (.cn .nat)))) (.app (.lam (.app (.cn .zero) (.var 0)) (.sort 2)) (.lam (.lam (.cn .zero) (.sort 2)) (.pi (.cn .zero) (.cn .nat)))))) := by decide
-- 103_rename_3
example : mapAt (imageFn [(.var 2), (.var 2)]) 0 (mapAt (imageFn [(.var 1), (.var 1), (.var 1)]) 0 (.app (.lam (.pi (.lam (.app (.sort 1) (.var 2)) (.app (.cn .nat) (.sort 0))) (.app (.app (.cn .nat) (.cn .zero)) (.lam (.sort 0) (.cn .nat)))) (.var 0)) (.lam (.lam (.sort 0) (.pi (.app (.var 3) (.cn .zero)) (.var 2))) (.app (.pi (.app (.sort 0) (.cn .nat)) (.app (.sort 1) (.cn .zero))) (.sort 1))))) = (.app (.lam (.pi (.lam (.app (.sort 1) (.var 2)) (.app (.cn .nat) (.sort 0))) (.app (.app (.cn .nat) (.cn .zero)) (.lam (.sort 0) (.cn .nat)))) (.var 0)) (.lam (.lam (.sort 0) (.pi (.app (.var 3) (.cn .zero)) (.var 4))) (.app (.pi (.app (.sort 0) (.cn .nat)) (.app (.sort 1) (.cn .zero))) (.sort 1)))) := by decide
example : mapAt (imageFn [(.var 2), (.var 2), (.var 2)]) 0 (.app (.lam (.pi (.lam (.app (.sort 1) (.var 2)) (.app (.cn .nat) (.sort 0))) (.app (.app (.cn .nat) (.cn .zero)) (.lam (.sort 0) (.cn .nat)))) (.var 0)) (.lam (.lam (.sort 0) (.pi (.app (.var 3) (.cn .zero)) (.var 2))) (.app (.pi (.app (.sort 0) (.cn .nat)) (.app (.sort 1) (.cn .zero))) (.sort 1)))) = (.app (.lam (.pi (.lam (.app (.sort 1) (.var 2)) (.app (.cn .nat) (.sort 0))) (.app (.app (.cn .nat) (.cn .zero)) (.lam (.sort 0) (.cn .nat)))) (.var 0)) (.lam (.lam (.sort 0) (.pi (.app (.var 3) (.cn .zero)) (.var 4))) (.app (.pi (.app (.sort 0) (.cn .nat)) (.app (.sort 1) (.cn .zero))) (.sort 1)))) := by decide
example : ren (fun i => (([2, 2] : List Nat)[i]?).getD i) (ren (fun i => (([1, 1, 1] : List Nat)[i]?).getD i) (.app (.lam (.pi (.lam (.app (.sort 1) (.var 2)) (.app (.cn .nat) (.sort 0))) (.app (.app (.cn .nat) (.cn .zero)) (.lam (.sort 0) (.cn .nat)))) (.var 0)) (.lam (.lam (.sort 0) (.pi (.app (.var 3) (.cn .zero)) (.var 2))) (.app (.pi (.app (.sort 0) (.cn .nat)) (.app (.sort 1) (.cn .zero))) (.sort 1))))) = (.app (.lam (.pi (.lam (.app (.sort 1) (.var 2)) (.app (.cn .nat) (.sort 0))) (.app (.app (.cn .nat) (.cn .zero)) (.lam (.sort 0) (.cn .nat)))) (.var 0)) (.lam (.lam (.sort 0) (.pi (.app (.var 3) (.cn .zero)) (.var 4))) (.app (.pi (.app (.sort 0) (.cn .nat)) (.app (.sort 1) (.cn .zero))) (.sort 1)))) := by decide
-- 103_compose_4
example : mapAt (imageFn [(.lam (.lam (.lam (.cn .nat) (.sort 2)) (.var 0)) (.app (.lam (.cn .zero) (.cn .zero)) (.app (.var 0) (.var 0)))), (.app (.app (.app (.cn .nat) (.var 2)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero))]) 0 (mapAt (imageFn [(.pi (.lam (.app (.cn .zero) (.var 1)) (.app (.sort 0) (.sort 1))) (.app (.cn .zero) (.pi (.var 2) (.cn .zero)))), (.lam (.lam (.var 0) (.lam (.var 0) (.cn .zero))) (.cn .nat)), (.cn .zero)]) 0 (.lam (.lam (.app (.lam (.pi (.cn .zero) (.var 1)) (.pi (.var 1) (.sort 2))) (.sort 2)) (.cn .zero)) (.pi (.pi (.sort 2) (.app (.cn .zero) (.app (.sort 2) (.cn .zero)))) (.var 2)))) = (.lam (.lam (.app (.lam (.pi (.cn .zero) (.pi (.lam (.app (.cn .zero) (.app (.app (.app (.cn .nat) (.var 3)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero))) (.app (.sort 0) (.sort 1))) (.app (.cn .zero) (.pi (.app (.app (.app (.cn .nat) (.var 4)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero)) (.cn .zero))))) (.pi (.pi (.lam (.app (.cn .zero) (.app (.app (.app (.cn .nat) (.var 3)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero))) (.app (.sort 0) (.sort 1))) (.app (.cn .zero) (.pi (.app (.app (.app (.cn .nat) (.var 4)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero)) (.cn .zero)))) (.sort 2))) (.sort 2)) (.cn .zero)) (.pi (.pi (.sort 2) (.app (.cn .zero) (.app (.sort 2) (.cn .zero)))) (.pi (.lam (.app (.cn .zero) (.app (.app (.app (.cn .nat) (.var 4)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero))) (.app (.sort 0) (.sort 1))) (.app (.cn .zero) (.pi (.app (.app (.app (.cn .nat) (.var 5)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero)) (.cn .zero)))))) := by decide
example : mapAt (imageFn [(.pi (.lam (.app (.cn .zero) (.app (.app (.app (.cn .nat) (.var 2)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero))) (.app (.sort 0) (.sort 1))) (.app (.cn .zero) (.pi (.app (.app (.app (.cn .nat) (.var 3)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero)) (.cn .zero)))), (.lam (.lam (.lam (.lam (.lam (.cn .nat) (.sort 2)) (.var 0)) (.app (.lam (.cn .zero) (.cn .zero)) (.app (.var 0) (.var 0)))) (.lam (.var 0) (.cn .zero))) (.cn .nat)), (.cn .zero)]) 0 (.lam (.lam (.app (.lam (.pi (.cn .zero) (.var 1)) (.pi (.var 1) (.sort 2))) (.sort 2)) (.cn .zero)) (.pi (.pi (.sort 2) (.app (.cn .zero) (.app (.sort 2) (.cn .zero)))) (.var 2))) = (.lam (.lam (.app (.lam (.pi (.cn .zero) (.pi (.lam (.app (.cn .zero) (.app (.app (.app (.cn .nat) (.var 3)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero))) (.app (.sort 0) (.sort 1))) (.app (.cn .zero) (.pi (.app (.app (.app (.cn .nat) (.var 4)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero)) (.cn .zero))))) (.pi (.pi (.lam (.app (.cn .zero) (.app (.app (.app (.cn .nat) (.var 3)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero))) (.app (.sort 0) (.sort 1))) (.app (.cn .zero) (.pi (.app (.app (.app (.cn .nat) (.var 4)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero)) (.cn .zero)))) (.sort 2))) (.sort 2)) (.cn .zero)) (.pi (.pi (.sort 2) (.app (.cn .zero) (.app (.sort 2) (.cn .zero)))) (.pi (.lam (.app (.cn .zero) (.app (.app (.app (.cn .nat) (.var 4)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero))) (.app (.sort 0) (.sort 1))) (.app (.cn .zero) (.pi (.app (.app (.app (.cn .nat) (.var 5)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero)) (.cn .zero)))))) := by decide
-- 103_beta_4
example : mapAt (imageFn [(.pi (.lam (.app (.cn .zero) (.var 1)) (.app (.sort 0) (.sort 1))) (.app (.cn .zero) (.pi (.var 2) (.cn .zero)))), (.lam (.lam (.var 0) (.lam (.var 0) (.cn .zero))) (.cn .nat)), (.cn .zero)]) 0 (subst (.pi (.lam (.cn .nat) (.pi (.var 3) (.var 0))) (.app (.app (.var 3) (.cn .nat)) (.pi (.cn .nat) (.sort 1)))) 0 (.pi (.var 3) (.app (.app (.pi (.app (.cn .nat) (.cn .nat)) (.app (.sort 2) (.var 4))) (.app (.pi (.sort 0) (.sort 0)) (.pi (.var 1) (.cn .zero)))) (.app (.pi (.cn .zero) (.pi (.cn .nat) (.sort 1))) (.lam (.lam (.cn .zero) (.var 4)) (.app (.sort 2) (.cn .nat))))))) = (.pi (.cn .zero) (.app (.app (.pi (.app (.cn .nat) (.cn .nat)) (.app (.sort 2) (.lam (.lam (.var 2) (.lam (.var 0) (.cn .zero))) (.cn .nat)))) (.app (.pi (.sort 0) (.sort 0)) (.pi (.pi (.lam (.cn .nat) (.pi (.cn .zero) (.var 0))) (.app (.app (.cn .zero) (.cn .nat)) (.pi (.cn .nat) (.sort 1)))) (.cn .zero)))) (.app (.pi (.cn .zero) (.pi (.cn .nat) (.sort 1))) (.lam (.lam (.cn .zero) (.lam (.lam (.var 2) (.lam (.var 0) (.cn .zero))) (.cn .nat))) (.app (.sort 2) (.cn .nat)))))) := by decide
example : subst (mapAt (imageFn [(.pi (.lam (.app (.cn .zero) (.var 1)) (.app (.sort 0) (.sort 1))) (.app (.cn .zero) (.pi (.var 2) (.cn .zero)))), (.lam (.lam (.var 0) (.lam (.var 0) (.cn .zero))) (.cn .nat)), (.cn .zero)]) 0 (.pi (.lam (.cn .nat) (.pi (.var 3) (.var 0))) (.app (.app (.var 3) (.cn .nat)) (.pi (.cn .nat) (.sort 1))))) 0 (mapAt (imageFn [(.pi (.lam (.app (.cn .zero) (.var 1)) (.app (.sort 0) (.sort 1))) (.app (.cn .zero) (.pi (.var 2) (.cn .zero)))), (.lam (.lam (.var 0) (.lam (.var 0) (.cn .zero))) (.cn .nat)), (.cn .zero)]) 1 (.pi (.var 3) (.app (.app (.pi (.app (.cn .nat) (.cn .nat)) (.app (.sort 2) (.var 4))) (.app (.pi (.sort 0) (.sort 0)) (.pi (.var 1) (.cn .zero)))) (.app (.pi (.cn .zero) (.pi (.cn .nat) (.sort 1))) (.lam (.lam (.cn .zero) (.var 4)) (.app (.sort 2) (.cn .nat))))))) = (.pi (.cn .zero) (.app (.app (.pi (.app (.cn .nat) (.cn .nat)) (.app (.sort 2) (.lam (.lam (.var 2) (.lam (.var 0) (.cn .zero))) (.cn .nat)))) (.app (.pi (.sort 0) (.sort 0)) (.pi (.pi (.lam (.cn .nat) (.pi (.cn .zero) (.var 0))) (.app (.app (.cn .zero) (.cn .nat)) (.pi (.cn .nat) (.sort 1)))) (.cn .zero)))) (.app (.pi (.cn .zero) (.pi (.cn .nat) (.sort 1))) (.lam (.lam (.cn .zero) (.lam (.lam (.var 2) (.lam (.var 0) (.cn .zero))) (.cn .nat))) (.app (.sort 2) (.cn .nat)))))) := by decide
-- 103_rename_4
example : mapAt (imageFn [(.var 1), (.var 0)]) 0 (mapAt (imageFn [(.var 1), (.var 1), (.var 1)]) 0 (.lam (.lam (.app (.lam (.pi (.cn .zero) (.var 1)) (.pi (.var 1) (.sort 2))) (.sort 2)) (.cn .zero)) (.pi (.pi (.sort 2) (.app (.cn .zero) (.app (.sort 2) (.cn .zero)))) (.var 2)))) = (.lam (.lam (.app (.lam (.pi (.cn .zero) (.var 1)) (.pi (.var 1) (.sort 2))) (.sort 2)) (.cn .zero)) (.pi (.pi (.sort 2) (.app (.cn .zero) (.app (.sort 2) (.cn .zero)))) (.var 2))) := by decide
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0)]) 0 (.lam (.lam (.app (.lam (.pi (.cn .zero) (.var 1)) (.pi (.var 1) (.sort 2))) (.sort 2)) (.cn .zero)) (.pi (.pi (.sort 2) (.app (.cn .zero) (.app (.sort 2) (.cn .zero)))) (.var 2))) = (.lam (.lam (.app (.lam (.pi (.cn .zero) (.var 1)) (.pi (.var 1) (.sort 2))) (.sort 2)) (.cn .zero)) (.pi (.pi (.sort 2) (.app (.cn .zero) (.app (.sort 2) (.cn .zero)))) (.var 2))) := by decide
example : ren (fun i => (([1, 0] : List Nat)[i]?).getD i) (ren (fun i => (([1, 1, 1] : List Nat)[i]?).getD i) (.lam (.lam (.app (.lam (.pi (.cn .zero) (.var 1)) (.pi (.var 1) (.sort 2))) (.sort 2)) (.cn .zero)) (.pi (.pi (.sort 2) (.app (.cn .zero) (.app (.sort 2) (.cn .zero)))) (.var 2)))) = (.lam (.lam (.app (.lam (.pi (.cn .zero) (.var 1)) (.pi (.var 1) (.sort 2))) (.sort 2)) (.cn .zero)) (.pi (.pi (.sort 2) (.app (.cn .zero) (.app (.sort 2) (.cn .zero)))) (.var 2))) := by decide
-- 103_compose_5
example : mapAt (imageFn []) 0 (mapAt (imageFn [(.cn .zero), (.cn .zero)]) 0 (.app (.lam (.var 0) (.sort 1)) (.pi (.pi (.app (.lam (.cn .zero) (.cn .zero)) (.app (.var 0) (.cn .zero))) (.cn .nat)) (.pi (.lam (.pi (.cn .zero) (.sort 2)) (.pi (.cn .nat) (.cn .nat))) (.sort 0))))) = (.app (.lam (.cn .zero) (.sort 1)) (.pi (.pi (.app (.lam (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.cn .nat)) (.pi (.lam (.pi (.cn .zero) (.sort 2)) (.pi (.cn .nat) (.cn .nat))) (.sort 0)))) := by decide
example : mapAt (imageFn [(.cn .zero), (.cn .zero)]) 0 (.app (.lam (.var 0) (.sort 1)) (.pi (.pi (.app (.lam (.cn .zero) (.cn .zero)) (.app (.var 0) (.cn .zero))) (.cn .nat)) (.pi (.lam (.pi (.cn .zero) (.sort 2)) (.pi (.cn .nat) (.cn .nat))) (.sort 0)))) = (.app (.lam (.cn .zero) (.sort 1)) (.pi (.pi (.app (.lam (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.cn .nat)) (.pi (.lam (.pi (.cn .zero) (.sort 2)) (.pi (.cn .nat) (.cn .nat))) (.sort 0)))) := by decide
-- 103_beta_5
example : mapAt (imageFn [(.cn .zero), (.cn .zero)]) 0 (subst (.cn .nat) 0 (.app (.sort 2) (.lam (.app (.lam (.var 2) (.lam (.cn .nat) (.cn .nat))) (.lam (.app (.cn .zero) (.cn .zero)) (.app (.sort 2) (.var 3)))) (.lam (.cn .nat) (.lam (.lam (.cn .zero) (.cn .zero)) (.sort 1)))))) = (.app (.sort 2) (.lam (.app (.lam (.cn .zero) (.lam (.cn .nat) (.cn .nat))) (.lam (.app (.cn .zero) (.cn .zero)) (.app (.sort 2) (.cn .zero)))) (.lam (.cn .nat) (.lam (.lam (.cn .zero) (.cn .zero)) (.sort 1))))) := by decide
example : subst (mapAt (imageFn [(.cn .zero), (.cn .zero)]) 0 (.cn .nat)) 0 (mapAt (imageFn [(.cn .zero), (.cn .zero)]) 1 (.app (.sort 2) (.lam (.app (.lam (.var 2) (.lam (.cn .nat) (.cn .nat))) (.lam (.app (.cn .zero) (.cn .zero)) (.app (.sort 2) (.var 3)))) (.lam (.cn .nat) (.lam (.lam (.cn .zero) (.cn .zero)) (.sort 1)))))) = (.app (.sort 2) (.lam (.app (.lam (.cn .zero) (.lam (.cn .nat) (.cn .nat))) (.lam (.app (.cn .zero) (.cn .zero)) (.app (.sort 2) (.cn .zero)))) (.lam (.cn .nat) (.lam (.lam (.cn .zero) (.cn .zero)) (.sort 1))))) := by decide
-- 104_compose_0
example : mapAt (imageFn [(.app (.cn .zero) (.pi (.app (.var 2) (.var 1)) (.pi (.cn .zero) (.var 3)))), (.sort 0)]) 0 (mapAt (imageFn [(.lam (.lam (.app (.var 0) (.var 0)) (.app (.sort 0) (.sort 1))) (.sort 1)), (.pi (.cn .nat) (.var 2)), (.lam (.cn .nat) (.app (.lam (.sort 0) (.var 3)) (.var 0))), (.lam (.lam (.cn .zero) (.sort 1)) (.lam (.app (.cn .zero) (.sort 0)) (.cn .zero)))]) 0 (.pi (.app (.app (.lam (.var 1) (.pi (.cn .zero) (.cn .zero))) (.lam (.sort 1) (.app (.sort 1) (.cn .nat)))) (.app (.sort 2) (.cn .nat))) (.cn .zero))) = (.pi (.app (.app (.lam (.pi (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.cn .zero))) (.lam (.sort 1) (.app (.sort 1) (.cn .nat)))) (.app (.sort 2) (.cn .nat))) (.cn .zero)) := by decide
example : mapAt (imageFn [(.lam (.lam (.app (.app (.cn .zero) (.pi (.app (.var 2) (.var 1)) (.pi (.cn .zero) (.var 3)))) (.app (.cn .zero) (.pi (.app (.var 2) (.var 1)) (.pi (.cn .zero) (.var 3))))) (.app (.sort 0) (.sort 1))) (.sort 1)), (.pi (.cn .nat) (.sort 0)), (.lam (.cn .nat) (.app (.lam (.sort 0) (.sort 0)) (.var 0))), (.lam (.lam (.cn .zero) (.sort 1)) (.lam (.app (.cn .zero) (.sort 0)) (.cn .zero)))]) 0 (.pi (.app (.app (.lam (.var 1) (.pi (.cn .zero) (.cn .zero))) (.lam (.sort 1) (.app (.sort 1) (.cn .nat)))) (.app (.sort 2) (.cn .nat))) (.cn .zero)) = (.pi (.app (.app (.lam (.pi (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.cn .zero))) (.lam (.sort 1) (.app (.sort 1) (.cn .nat)))) (.app (.sort 2) (.cn .nat))) (.cn .zero)) := by decide
-- 104_beta_0
example : mapAt (imageFn [(.lam (.lam (.app (.var 0) (.var 0)) (.app (.sort 0) (.sort 1))) (.sort 1)), (.pi (.cn .nat) (.var 2)), (.lam (.cn .nat) (.app (.lam (.sort 0) (.var 3)) (.var 0))), (.lam (.lam (.cn .zero) (.sort 1)) (.lam (.app (.cn .zero) (.sort 0)) (.cn .zero)))]) 0 (subst (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.var 3))) 0 (.pi (.pi (.pi (.pi (.app (.sort 1) (.sort 1)) (.lam (.cn .zero) (.sort 2))) (.cn .nat)) (.cn .zero)) (.lam (.app (.sort 2) (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat)))) (.app (.app (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.app (.app (.cn .zero) (.sort 0)) (.pi (.cn .zero) (.var 5))))))) = (.pi (.pi (.pi (.pi (.app (.sort 1) (.sort 1)) (.lam (.cn .zero) (.sort 2))) (.cn .nat)) (.cn .zero)) (.lam (.app (.sort 2) (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat)))) (.app (.app (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.app (.app (.cn .zero) (.sort 0)) (.pi (.cn .zero) (.pi (.cn .nat) (.var 5))))))) := by decide
example : subst (mapAt (imageFn [(.lam (.lam (.app (.var 0) (.var 0)) (.app (.sort 0) (.sort 1))) (.sort 1)), (.pi (.cn .nat) (.var 2)), (.lam (.cn .nat) (.app (.lam (.sort 0) (.var 3)) (.var 0))), (.lam (.lam (.cn .zero) (.sort 1)) (.lam (.app (.cn .zero) (.sort 0)) (.cn .zero)))]) 0 (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.var 3)))) 0 (mapAt (imageFn [(.lam (.lam (.app (.var 0) (.var 0)) (.app (.sort 0) (.sort 1))) (.sort 1)), (.pi (.cn .nat) (.var 2)), (.lam (.cn .nat) (.app (.lam (.sort 0) (.var 3)) (.var 0))), (.lam (.lam (.cn .zero) (.sort 1)) (.lam (.app (.cn .zero) (.sort 0)) (.cn .zero)))]) 1 (.pi (.pi (.pi (.pi (.app (.sort 1) (.sort 1)) (.lam (.cn .zero) (.sort 2))) (.cn .nat)) (.cn .zero)) (.lam (.app (.sort 2) (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat)))) (.app (.app (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.app (.app (.cn .zero) (.sort 0)) (.pi (.cn .zero) (.var 5))))))) = (.pi (.pi (.pi (.pi (.app (.sort 1) (.sort 1)) (.lam (.cn .zero) (.sort 2))) (.cn .nat)) (.cn .zero)) (.lam (.app (.sort 2) (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat)))) (.app (.app (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.app (.app (.cn .zero) (.sort 0)) (.pi (.cn .zero) (.pi (.cn .nat) (.var 5))))))) := by decide
-- 104_rename_0
example : mapAt (imageFn [(.var 0), (.var 1)]) 0 (mapAt (imageFn [(.var 0), (.var 1), (.var 0), (.var 0)]) 0 (.pi (.app (.app (.lam (.var 1) (.pi (.cn .zero) (.cn .zero))) (.lam (.sort 1) (.app (.sort 1) (.cn .nat)))) (.app (.sort 2) (.cn .nat))) (.cn .zero))) = (.pi (.app (.app (.lam (.var 1) (.pi (.cn .zero) (.cn .zero))) (.lam (.sort 1) (.app (.sort 1) (.cn .nat)))) (.app (.sort 2) (.cn .nat))) (.cn .zero)) := by decide
example : mapAt (imageFn [(.var 0), (.var 1), (.var 0), (.var 0)]) 0 (.pi (.app (.app (.lam (.var 1) (.pi (.cn .zero) (.cn .zero))) (.lam (.sort 1) (.app (.sort 1) (.cn .nat)))) (.app (.sort 2) (.cn .nat))) (.cn .zero)) = (.pi (.app (.app (.lam (.var 1) (.pi (.cn .zero) (.cn .zero))) (.lam (.sort 1) (.app (.sort 1) (.cn .nat)))) (.app (.sort 2) (.cn .nat))) (.cn .zero)) := by decide
example : ren (fun i => (([0, 1] : List Nat)[i]?).getD i) (ren (fun i => (([0, 1, 0, 0] : List Nat)[i]?).getD i) (.pi (.app (.app (.lam (.var 1) (.pi (.cn .zero) (.cn .zero))) (.lam (.sort 1) (.app (.sort 1) (.cn .nat)))) (.app (.sort 2) (.cn .nat))) (.cn .zero))) = (.pi (.app (.app (.lam (.var 1) (.pi (.cn .zero) (.cn .zero))) (.lam (.sort 1) (.app (.sort 1) (.cn .nat)))) (.app (.sort 2) (.cn .nat))) (.cn .zero)) := by decide
-- 104_compose_1
example : mapAt (imageFn []) 0 (mapAt (imageFn [(.lam (.sort 0) (.pi (.pi (.var 0) (.cn .zero)) (.pi (.cn .zero) (.cn .zero)))), (.app (.sort 0) (.app (.cn .zero) (.cn .zero)))]) 0 (.lam (.lam (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.var 1))) (.cn .nat)) (.app (.app (.pi (.sort 2) (.var 1)) (.cn .nat)) (.var 0))) (.pi (.pi (.var 1) (.var 1)) (.lam (.app (.app (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 2)) (.cn .nat)))))) = (.lam (.lam (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.var 1))) (.cn .nat)) (.app (.app (.pi (.sort 2) (.var 1)) (.cn .nat)) (.var 0))) (.pi (.pi (.lam (.sort 0) (.pi (.pi (.var 0) (.cn .zero)) (.pi (.cn .zero) (.cn .zero)))) (.var 1)) (.lam (.app (.app (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 2)) (.cn .nat))))) := by decide
example : mapAt (imageFn [(.lam (.sort 0) (.pi (.pi (.var 0) (.cn .zero)) (.pi (.cn .zero) (.cn .zero)))), (.app (.sort 0) (.app (.cn .zero) (.cn .zero)))]) 0 (.lam (.lam (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.var 1))) (.cn .nat)) (.app (.app (.pi (.sort 2) (.var 1)) (.cn .nat)) (.var 0))) (.pi (.pi (.var 1) (.var 1)) (.lam (.app (.app (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 2)) (.cn .nat))))) = (.lam (.lam (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.var 1))) (.cn .nat)) (.app (.app (.pi (.sort 2) (.var 1)) (.cn .nat)) (.var 0))) (.pi (.pi (.lam (.sort 0) (.pi (.pi (.var 0) (.cn .zero)) (.pi (.cn .zero) (.cn .zero)))) (.var 1)) (.lam (.app (.app (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 2)) (.cn .nat))))) := by decide
-- 104_beta_1
example : mapAt (imageFn [(.lam (.sort 0) (.pi (.pi (.var 0) (.cn .zero)) (.pi (.cn .zero) (.cn .zero)))), (.app (.sort 0) (.app (.cn .zero) (.cn .zero)))]) 0 (subst (.pi (.lam (.sort 2) (.pi (.sort 1) (.sort 2))) (.pi (.app (.sort 2) (.cn .nat)) (.pi (.cn .nat) (.var 4)))) 0 (.app (.pi (.cn .zero) (.app (.pi (.lam (.sort 0) (.sort 1)) (.cn .zero)) (.lam (.app (.var 3) (.sort 1)) (.lam (.cn .zero) (.var 1))))) (.lam (.app (.pi (.cn .zero) (.app (.sort 2) (.sort 2))) (.cn .zero)) (.pi (.var 0) (.pi (.lam (.sort 0) (.var 0)) (.lam (.var 3) (.var 5))))))) = (.app (.pi (.cn .zero) (.app (.pi (.lam (.sort 0) (.sort 1)) (.cn .zero)) (.lam (.app (.app (.sort 0) (.app (.cn .zero) (.cn .zero))) (.sort 1)) (.lam (.cn .zero) (.var 1))))) (.lam (.app (.pi (.cn .zero) (.app (.sort 2) (.sort 2))) (.cn .zero)) (.pi (.var 0) (.pi (.lam (.sort 0) (.var 0)) (.lam (.pi (.lam (.sort 2) (.pi (.sort 1) (.sort 2))) (.pi (.app (.sort 2) (.cn .nat)) (.pi (.cn .nat) (.app (.sort 0) (.app (.cn .zero) (.cn .zero)))))) (.lam (.sort 0) (.pi (.pi (.var 0) (.cn .zero)) (.pi (.cn .zero) (.cn .zero))))))))) := by decide
example : subst (mapAt (imageFn [(.lam (.sort 0) (.pi (.pi (.var 0) (.cn .zero)) (.pi (.cn .zero) (.cn .zero)))), (.app (.sort 0) (.app (.cn .zero) (.cn .zero)))]) 0 (.pi (.lam (.sort 2) (.pi (.sort 1) (.sort 2))) (.pi (.app (.sort 2) (.cn .nat)) (.pi (.cn .nat) (.var 4))))) 0 (mapAt (imageFn [(.lam (.sort 0) (.pi (.pi (.var 0) (.cn .zero)) (.pi (.cn .zero) (.cn .zero)))), (.app (.sort 0) (.app (.cn .zero) (.cn .zero)))]) 1 (.app (.pi (.cn .zero) (.app (.pi (.lam (.sort 0) (.sort 1)) (.cn .zero)) (.lam (.app (.var 3) (.sort 1)) (.lam (.cn .zero) (.var 1))))) (.lam (.app (.pi (.cn .zero) (.app (.sort 2) (.sort 2))) (.cn .zero)) (.pi (.var 0) (.pi (.lam (.sort 0) (.var 0)) (.lam (.var 3) (.var 5))))))) = (.app (.pi (.cn .zero) (.app (.pi (.lam (.sort 0) (.sort 1)) (.cn .zero)) (.lam (.app (.app (.sort 0) (.app (.cn .zero) (.cn .zero))) (.sort 1)) (.lam (.cn .zero) (.var 1))))) (.lam (.app (.pi (.cn .zero) (.app (.sort 2) (.sort 2))) (.cn .zero)) (.pi (.var 0) (.pi (.lam (.sort 0) (.var 0)) (.lam (.pi (.lam (.sort 2) (.pi (.sort 1) (.sort 2))) (.pi (.app (.sort 2) (.cn .nat)) (.pi (.cn .nat) (.app (.sort 0) (.app (.cn .zero) (.cn .zero)))))) (.lam (.sort 0) (.pi (.pi (.var 0) (.cn .zero)) (.pi (.cn .zero) (.cn .zero))))))))) := by decide
-- 104_compose_2
example : mapAt (imageFn []) 0 (mapAt (imageFn [(.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero))))]) 0 (.sort 2)) = (.sort 2) := by decide
example : mapAt (imageFn [(.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero))))]) 0 (.sort 2) = (.sort 2) := by decide
-- 104_beta_2
example : mapAt (imageFn [(.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero))))]) 0 (subst (.app (.pi (.app (.cn .nat) (.var 0)) (.lam (.cn .zero) (.var 2))) (.sort 0)) 0 (.app (.pi (.cn .zero) (.app (.pi (.app (.cn .zero) (.var 2)) (.app (.cn .zero) (.sort 2))) (.app (.lam (.cn .zero) (.cn .zero)) (.lam (.var 0) (.var 1))))) (.app (.app (.app (.var 0) (.pi (.var 1) (.var 2))) (.lam (.app (.sort 0) (.cn .zero)) (.app (.cn .nat) (.var 2)))) (.cn .nat)))) = (.app (.pi (.cn .zero) (.app (.pi (.app (.cn .zero) (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero))))) (.app (.cn .zero) (.sort 2))) (.app (.lam (.cn .zero) (.cn .zero)) (.lam (.var 0) (.var 1))))) (.app (.app (.app (.app (.pi (.app (.cn .nat) (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero))))) (.lam (.cn .zero) (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero)))))) (.sort 0)) (.pi (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero)))) (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero)))))) (.lam (.app (.sort 0) (.cn .zero)) (.app (.cn .nat) (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero))))))) (.cn .nat))) := by decide
example : subst (mapAt (imageFn [(.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero))))]) 0 (.app (.pi (.app (.cn .nat) (.var 0)) (.lam (.cn .zero) (.var 2))) (.sort 0))) 0 (mapAt (imageFn [(.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero))))]) 1 (.app (.pi (.cn .zero) (.app (.pi (.app (.cn .zero) (.var 2)) (.app (.cn .zero) (.sort 2))) (.app (.lam (.cn .zero) (.cn .zero)) (.lam (.var 0) (.var 1))))) (.app (.app (.app (.var 0) (.pi (.var 1) (.var 2))) (.lam (.app (.sort 0) (.cn .zero)) (.app (.cn .nat) (.var 2)))) (.cn .nat)))) = (.app (.pi (.cn .zero) (.app (.pi (.app (.cn .zero) (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero))))) (.app (.cn .zero) (.sort 2))) (.app (.lam (.cn .zero) (.cn .zero)) (.lam (.var 0) (.var 1))))) (.app (.app (.app (.app (.pi (.app (.cn .nat) (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero))))) (.lam (.cn .zero) (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero)))))) (.sort 0)) (.pi (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero)))) (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero)))))) (.lam (.app (.sort 0) (.cn .zero)) (.app (.cn .nat) (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .zero))))))) (.cn .nat))) := by decide
-- 104_compose_3
example : mapAt (imageFn []) 0 (mapAt (imageFn []) 0 (.pi (.lam (.cn .nat) (.app (.pi (.var 0) (.app (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.var 0)) (.pi (.var 1) (.cn .nat))))) (.app (.app (.sort 2) (.cn .nat)) (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))))))) = (.pi (.lam (.cn .nat) (.app (.pi (.var 0) (.app (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.var 0)) (.pi (.var 1) (.cn .nat))))) (.app (.app (.sort 2) (.cn .nat)) (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat)))))) := by decide
example : mapAt (imageFn []) 0 (.pi (.lam (.cn .nat) (.app (.pi (.var 0) (.app (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.var 0)) (.pi (.var 1) (.cn .nat))))) (.app (.app (.sort 2) (.cn .nat)) (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat)))))) = (.pi (.lam (.cn .nat) (.app (.pi (.var 0) (.app (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.var 0)) (.pi (.var 1) (.cn .nat))))) (.app (.app (.sort 2) (.cn .nat)) (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat)))))) := by decide
-- 104_beta_3
example : mapAt (imageFn []) 0 (subst (.cn .zero) 0 (.cn .nat)) = (.cn .nat) := by decide
example : subst (mapAt (imageFn []) 0 (.cn .zero)) 0 (mapAt (imageFn []) 1 (.cn .nat)) = (.cn .nat) := by decide
-- 104_rename_3
example : mapAt (imageFn []) 0 (mapAt (imageFn []) 0 (.pi (.lam (.cn .nat) (.app (.pi (.var 0) (.app (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.var 0)) (.pi (.var 1) (.cn .nat))))) (.app (.app (.sort 2) (.cn .nat)) (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))))))) = (.pi (.lam (.cn .nat) (.app (.pi (.var 0) (.app (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.var 0)) (.pi (.var 1) (.cn .nat))))) (.app (.app (.sort 2) (.cn .nat)) (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat)))))) := by decide
example : mapAt (imageFn []) 0 (.pi (.lam (.cn .nat) (.app (.pi (.var 0) (.app (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.var 0)) (.pi (.var 1) (.cn .nat))))) (.app (.app (.sort 2) (.cn .nat)) (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat)))))) = (.pi (.lam (.cn .nat) (.app (.pi (.var 0) (.app (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.var 0)) (.pi (.var 1) (.cn .nat))))) (.app (.app (.sort 2) (.cn .nat)) (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat)))))) := by decide
example : ren (fun i => (([] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.pi (.lam (.cn .nat) (.app (.pi (.var 0) (.app (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.var 0)) (.pi (.var 1) (.cn .nat))))) (.app (.app (.sort 2) (.cn .nat)) (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))))))) = (.pi (.lam (.cn .nat) (.app (.pi (.var 0) (.app (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.var 0)) (.pi (.var 1) (.cn .nat))))) (.app (.app (.sort 2) (.cn .nat)) (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat)))))) := by decide
-- 104_compose_4
example : mapAt (imageFn []) 0 (mapAt (imageFn []) 0 (.sort 0)) = (.sort 0) := by decide
example : mapAt (imageFn []) 0 (.sort 0) = (.sort 0) := by decide
-- 104_beta_4
example : mapAt (imageFn []) 0 (subst (.app (.sort 1) (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat))) 0 (.app (.cn .nat) (.app (.app (.lam (.lam (.var 0) (.cn .zero)) (.sort 0)) (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.var 2)))) (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 2) (.sort 0))) (.app (.lam (.var 1) (.sort 0)) (.pi (.cn .zero) (.sort 0))))))) = (.app (.cn .nat) (.app (.app (.lam (.lam (.app (.sort 1) (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat))) (.cn .zero)) (.sort 0)) (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.app (.sort 1) (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat)))))) (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 2) (.sort 0))) (.app (.lam (.app (.sort 1) (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat))) (.sort 0)) (.pi (.cn .zero) (.sort 0)))))) := by decide
example : subst (mapAt (imageFn []) 0 (.app (.sort 1) (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat)))) 0 (mapAt (imageFn []) 1 (.app (.cn .nat) (.app (.app (.lam (.lam (.var 0) (.cn .zero)) (.sort 0)) (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.var 2)))) (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 2) (.sort 0))) (.app (.lam (.var 1) (.sort 0)) (.pi (.cn .zero) (.sort 0))))))) = (.app (.cn .nat) (.app (.app (.lam (.lam (.app (.sort 1) (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat))) (.cn .zero)) (.sort 0)) (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.app (.sort 1) (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat)))))) (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 2) (.sort 0))) (.app (.lam (.app (.sort 1) (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat))) (.sort 0)) (.pi (.cn .zero) (.sort 0)))))) := by decide
-- 104_rename_4
example : mapAt (imageFn []) 0 (mapAt (imageFn []) 0 (.sort 0)) = (.sort 0) := by decide
example : mapAt (imageFn []) 0 (.sort 0) = (.sort 0) := by decide
example : ren (fun i => (([] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.sort 0)) = (.sort 0) := by decide
-- 104_compose_5
example : mapAt (imageFn [(.cn .zero)]) 0 (mapAt (imageFn []) 0 (.lam (.app (.app (.lam (.cn .nat) (.app (.cn .nat) (.sort 2))) (.cn .nat)) (.app (.pi (.lam (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.lam (.pi (.var 0) (.pi (.sort 2) (.cn .nat))) (.pi (.pi (.var 0) (.cn .nat)) (.lam (.cn .nat) (.var 2)))) (.cn .zero)))) = (.lam (.app (.app (.lam (.cn .nat) (.app (.cn .nat) (.sort 2))) (.cn .nat)) (.app (.pi (.lam (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.lam (.pi (.var 0) (.pi (.sort 2) (.cn .nat))) (.pi (.pi (.var 0) (.cn .nat)) (.lam (.cn .nat) (.var 2)))) (.cn .zero))) := by decide
example : mapAt (imageFn []) 0 (.lam (.app (.app (.lam (.cn .nat) (.app (.cn .nat) (.sort 2))) (.cn .nat)) (.app (.pi (.lam (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.lam (.pi (.var 0) (.pi (.sort 2) (.cn .nat))) (.pi (.pi (.var 0) (.cn .nat)) (.lam (.cn .nat) (.var 2)))) (.cn .zero))) = (.lam (.app (.app (.lam (.cn .nat) (.app (.cn .nat) (.sort 2))) (.cn .nat)) (.app (.pi (.lam (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.lam (.pi (.var 0) (.pi (.sort 2) (.cn .nat))) (.pi (.pi (.var 0) (.cn .nat)) (.lam (.cn .nat) (.var 2)))) (.cn .zero))) := by decide
-- 104_beta_5
example : mapAt (imageFn []) 0 (subst (.pi (.app (.pi (.cn .zero) (.sort 0)) (.app (.sort 2) (.sort 2))) (.lam (.lam (.sort 1) (.cn .nat)) (.pi (.var 1) (.cn .nat)))) 0 (.lam (.lam (.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.pi (.sort 1) (.var 0))) (.lam (.pi (.cn .zero) (.cn .nat)) (.pi (.var 0) (.sort 2)))) (.lam (.lam (.sort 1) (.app (.cn .zero) (.var 1))) (.app (.var 2) (.cn .zero)))) (.lam (.app (.var 1) (.lam (.lam (.cn .zero) (.sort 0)) (.app (.cn .nat) (.sort 2)))) (.pi (.lam (.lam (.var 0) (.cn .zero)) (.app (.var 0) (.cn .nat))) (.app (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.cn .nat))))))) = (.lam (.lam (.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.pi (.sort 1) (.var 0))) (.lam (.pi (.cn .zero) (.cn .nat)) (.pi (.var 0) (.sort 2)))) (.lam (.lam (.sort 1) (.app (.cn .zero) (.var 1))) (.app (.pi (.app (.pi (.cn .zero) (.sort 0)) (.app (.sort 2) (.sort 2))) (.lam (.lam (.sort 1) (.cn .nat)) (.pi (.var 1) (.cn .nat)))) (.cn .zero)))) (.lam (.app (.pi (.app (.pi (.cn .zero) (.sort 0)) (.app (.sort 2) (.sort 2))) (.lam (.lam (.sort 1) (.cn .nat)) (.pi (.var 1) (.cn .nat)))) (.lam (.lam (.cn .zero) (.sort 0)) (.app (.cn .nat) (.sort 2)))) (.pi (.lam (.lam (.var 0) (.cn .zero)) (.app (.var 0) (.cn .nat))) (.app (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.cn .nat)))))) := by decide
example : subst (mapAt (imageFn []) 0 (.pi (.app (.pi (.cn .zero) (.sort 0)) (.app (.sort 2) (.sort 2))) (.lam (.lam (.sort 1) (.cn .nat)) (.pi (.var 1) (.cn .nat))))) 0 (mapAt (imageFn []) 1 (.lam (.lam (.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.pi (.sort 1) (.var 0))) (.lam (.pi (.cn .zero) (.cn .nat)) (.pi (.var 0) (.sort 2)))) (.lam (.lam (.sort 1) (.app (.cn .zero) (.var 1))) (.app (.var 2) (.cn .zero)))) (.lam (.app (.var 1) (.lam (.lam (.cn .zero) (.sort 0)) (.app (.cn .nat) (.sort 2)))) (.pi (.lam (.lam (.var 0) (.cn .zero)) (.app (.var 0) (.cn .nat))) (.app (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.cn .nat))))))) = (.lam (.lam (.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.pi (.sort 1) (.var 0))) (.lam (.pi (.cn .zero) (.cn .nat)) (.pi (.var 0) (.sort 2)))) (.lam (.lam (.sort 1) (.app (.cn .zero) (.var 1))) (.app (.pi (.app (.pi (.cn .zero) (.sort 0)) (.app (.sort 2) (.sort 2))) (.lam (.lam (.sort 1) (.cn .nat)) (.pi (.var 1) (.cn .nat)))) (.cn .zero)))) (.lam (.app (.pi (.app (.pi (.cn .zero) (.sort 0)) (.app (.sort 2) (.sort 2))) (.lam (.lam (.sort 1) (.cn .nat)) (.pi (.var 1) (.cn .nat)))) (.lam (.lam (.cn .zero) (.sort 0)) (.app (.cn .nat) (.sort 2)))) (.pi (.lam (.lam (.var 0) (.cn .zero)) (.app (.var 0) (.cn .nat))) (.app (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.cn .nat)))))) := by decide
-- 105_compose_0
example : mapAt (imageFn []) 0 (mapAt (imageFn []) 0 (.app (.pi (.cn .zero) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.app (.cn .zero) (.cn .zero))))) (.cn .zero))) = (.app (.pi (.cn .zero) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.app (.cn .zero) (.cn .zero))))) (.cn .zero)) := by decide
example : mapAt (imageFn []) 0 (.app (.pi (.cn .zero) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.app (.cn .zero) (.cn .zero))))) (.cn .zero)) = (.app (.pi (.cn .zero) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.app (.cn .zero) (.cn .zero))))) (.cn .zero)) := by decide
-- 105_beta_0
example : mapAt (imageFn []) 0 (subst (.pi (.lam (.pi (.sort 1) (.cn .nat)) (.app (.var 0) (.cn .nat))) (.pi (.cn .nat) (.cn .nat))) 0 (.lam (.var 0) (.var 1))) = (.lam (.pi (.lam (.pi (.sort 1) (.cn .nat)) (.app (.var 0) (.cn .nat))) (.pi (.cn .nat) (.cn .nat))) (.pi (.lam (.pi (.sort 1) (.cn .nat)) (.app (.var 0) (.cn .nat))) (.pi (.cn .nat) (.cn .nat)))) := by decide
example : subst (mapAt (imageFn []) 0 (.pi (.lam (.pi (.sort 1) (.cn .nat)) (.app (.var 0) (.cn .nat))) (.pi (.cn .nat) (.cn .nat)))) 0 (mapAt (imageFn []) 1 (.lam (.var 0) (.var 1))) = (.lam (.pi (.lam (.pi (.sort 1) (.cn .nat)) (.app (.var 0) (.cn .nat))) (.pi (.cn .nat) (.cn .nat))) (.pi (.lam (.pi (.sort 1) (.cn .nat)) (.app (.var 0) (.cn .nat))) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 105_rename_0
example : mapAt (imageFn []) 0 (mapAt (imageFn []) 0 (.app (.pi (.cn .zero) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.app (.cn .zero) (.cn .zero))))) (.cn .zero))) = (.app (.pi (.cn .zero) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.app (.cn .zero) (.cn .zero))))) (.cn .zero)) := by decide
example : mapAt (imageFn []) 0 (.app (.pi (.cn .zero) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.app (.cn .zero) (.cn .zero))))) (.cn .zero)) = (.app (.pi (.cn .zero) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.app (.cn .zero) (.cn .zero))))) (.cn .zero)) := by decide
example : ren (fun i => (([] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.app (.pi (.cn .zero) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.app (.cn .zero) (.cn .zero))))) (.cn .zero))) = (.app (.pi (.cn .zero) (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.app (.cn .zero) (.cn .zero))))) (.cn .zero)) := by decide
-- 105_compose_1
example : mapAt (imageFn [(.cn .zero), (.pi (.app (.app (.sort 2) (.cn .nat)) (.app (.cn .nat) (.cn .zero))) (.cn .nat)), (.pi (.cn .zero) (.var 0)), (.app (.cn .zero) (.lam (.app (.cn .nat) (.sort 2)) (.cn .zero)))]) 0 (mapAt (imageFn [(.pi (.lam (.app (.cn .zero) (.cn .zero)) (.sort 0)) (.cn .nat))]) 0 (.lam (.lam (.pi (.app (.lam (.cn .zero) (.sort 0)) (.lam (.cn .zero) (.sort 1))) (.pi (.cn .nat) (.lam (.cn .zero) (.var 3)))) (.lam (.lam (.cn .zero) (.sort 1)) (.app (.lam (.cn .zero) (.sort 0)) (.pi (.cn .nat) (.sort 2))))) (.cn .nat))) = (.lam (.lam (.pi (.app (.lam (.cn .zero) (.sort 0)) (.lam (.cn .zero) (.sort 1))) (.pi (.cn .nat) (.lam (.cn .zero) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.sort 0)) (.cn .nat))))) (.lam (.lam (.cn .zero) (.sort 1)) (.app (.lam (.cn .zero) (.sort 0)) (.pi (.cn .nat) (.sort 2))))) (.cn .nat)) := by decide
example : mapAt (imageFn [(.pi (.lam (.app (.cn .zero) (.cn .zero)) (.sort 0)) (.cn .nat))]) 0 (.lam (.lam (.pi (.app (.lam (.cn .zero) (.sort 0)) (.lam (.cn .zero) (.sort 1))) (.pi (.cn .nat) (.lam (.cn .zero) (.var 3)))) (.lam (.lam (.cn .zero) (.sort 1)) (.app (.lam (.cn .zero) (.sort 0)) (.pi (.cn .nat) (.sort 2))))) (.cn .nat)) = (.lam (.lam (.pi (.app (.lam (.cn .zero) (.sort 0)) (.lam (.cn .zero) (.sort 1))) (.pi (.cn .nat) (.lam (.cn .zero) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.sort 0)) (.cn .nat))))) (.lam (.lam (.cn .zero) (.sort 1)) (.app (.lam (.cn .zero) (.sort 0)) (.pi (.cn .nat) (.sort 2))))) (.cn .nat)) := by decide
-- 105_beta_1
example : mapAt (imageFn [(.pi (.lam (.app (.cn .zero) (.cn .zero)) (.sort 0)) (.cn .nat))]) 0 (subst (.var 0) 0 (.pi (.cn .nat) (.lam (.app (.app (.app (.var 2) (.cn .nat)) (.pi (.sort 1) (.sort 0))) (.lam (.pi (.cn .nat) (.var 2)) (.app (.cn .nat) (.sort 2)))) (.sort 2)))) = (.pi (.cn .nat) (.lam (.app (.app (.app (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.sort 0)) (.cn .nat)) (.cn .nat)) (.pi (.sort 1) (.sort 0))) (.lam (.pi (.cn .nat) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.sort 0)) (.cn .nat))) (.app (.cn .nat) (.sort 2)))) (.sort 2))) := by decide
example : subst (mapAt (imageFn [(.pi (.lam (.app (.cn .zero) (.cn .zero)) (.sort 0)) (.cn .nat))]) 0 (.var 0)) 0 (mapAt (imageFn [(.pi (.lam (.app (.cn .zero) (.cn .zero)) (.sort 0)) (.cn .nat))]) 1 (.pi (.cn .nat) (.lam (.app (.app (.app (.var 2) (.cn .nat)) (.pi (.sort 1) (.sort 0))) (.lam (.pi (.cn .nat) (.var 2)) (.app (.cn .nat) (.sort 2)))) (.sort 2)))) = (.pi (.cn .nat) (.lam (.app (.app (.app (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.sort 0)) (.cn .nat)) (.cn .nat)) (.pi (.sort 1) (.sort 0))) (.lam (.pi (.cn .nat) (.pi (.lam (.app (.cn .zero) (.cn .zero)) (.sort 0)) (.cn .nat))) (.app (.cn .nat) (.sort 2)))) (.sort 2))) := by decide
-- 105_compose_2
example : mapAt (imageFn [(.lam (.sort 2) (.pi (.app (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.sort 2)))), (.lam (.app (.lam (.cn .zero) (.var 1)) (.lam (.cn .nat) (.cn .zero))) (.app (.var 2) (.lam (.var 2) (.cn .nat)))), (.pi (.lam (.pi (.cn .nat) (.sort 2)) (.app (.sort 0) (.sort 1))) (.var 2)), (.pi (.pi (.app (.sort 1) (.cn .zero)) (.sort 0)) (.app (.lam (.var 2) (.sort 0)) (.pi (.sort 2) (.var 1))))]) 0 (mapAt (imageFn [(.app (.sort 0) (.sort 1))]) 0 (.pi (.app (.app (.cn .nat) (.pi (.cn .zero) (.lam (.cn .zero) (.var 1)))) (.lam (.cn .nat) (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 0))))) (.cn .nat))) = (.pi (.app (.app (.cn .nat) (.pi (.cn .zero) (.lam (.cn .zero) (.var 1)))) (.lam (.cn .nat) (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 0))))) (.cn .nat)) := by decide
example : mapAt (imageFn [(.app (.sort 0) (.sort 1))]) 0 (.pi (.app (.app (.cn .nat) (.pi (.cn .zero) (.lam (.cn .zero) (.var 1)))) (.lam (.cn .nat) (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 0))))) (.cn .nat)) = (.pi (.app (.app (.cn .nat) (.pi (.cn .zero) (.lam (.cn .zero) (.var 1)))) (.lam (.cn .nat) (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 0))))) (.cn .nat)) := by decide
-- 105_beta_2
example : mapAt (imageFn [(.app (.sort 0) (.sort 1))]) 0 (subst (.app (.sort 1) (.cn .nat)) 0 (.app (.app (.sort 1) (.pi (.sort 0) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.cn .nat) (.cn .zero))))) (.var 1))) = (.app (.app (.sort 1) (.pi (.sort 0) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.cn .nat) (.cn .zero))))) (.app (.sort 0) (.sort 1))) := by decide
example : subst (mapAt (imageFn [(.app (.sort 0) (.sort 1))]) 0 (.app (.sort 1) (.cn .nat))) 0 (mapAt (imageFn [(.app (.sort 0) (.sort 1))]) 1 (.app (.app (.sort 1) (.pi (.sort 0) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.cn .nat) (.cn .zero))))) (.var 1))) = (.app (.app (.sort 1) (.pi (.sort 0) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.cn .nat) (.cn .zero))))) (.app (.sort 0) (.sort 1))) := by decide
-- 105_rename_2
example : mapAt (imageFn [(.var 0), (.var 1), (.var 1), (.var 1)]) 0 (mapAt (imageFn [(.var 1)]) 0 (.pi (.app (.app (.cn .nat) (.pi (.cn .zero) (.lam (.cn .zero) (.var 1)))) (.lam (.cn .nat) (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 0))))) (.cn .nat))) = (.pi (.app (.app (.cn .nat) (.pi (.cn .zero) (.lam (.cn .zero) (.var 1)))) (.lam (.cn .nat) (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 0))))) (.cn .nat)) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.app (.app (.cn .nat) (.pi (.cn .zero) (.lam (.cn .zero) (.var 1)))) (.lam (.cn .nat) (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 0))))) (.cn .nat)) = (.pi (.app (.app (.cn .nat) (.pi (.cn .zero) (.lam (.cn .zero) (.var 1)))) (.lam (.cn .nat) (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 0))))) (.cn .nat)) := by decide
example : ren (fun i => (([0, 1, 1, 1] : List Nat)[i]?).getD i) (ren (fun i => (([1] : List Nat)[i]?).getD i) (.pi (.app (.app (.cn .nat) (.pi (.cn .zero) (.lam (.cn .zero) (.var 1)))) (.lam (.cn .nat) (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 0))))) (.cn .nat))) = (.pi (.app (.app (.cn .nat) (.pi (.cn .zero) (.lam (.cn .zero) (.var 1)))) (.lam (.cn .nat) (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.sort 0))))) (.cn .nat)) := by decide
-- 105_compose_3
example : mapAt (imageFn [(.app (.pi (.lam (.var 2) (.sort 1)) (.pi (.sort 2) (.var 2))) (.lam (.app (.cn .nat) (.cn .nat)) (.sort 1))), (.lam (.app (.lam (.var 3) (.var 4)) (.app (.cn .zero) (.cn .zero))) (.lam (.lam (.var 3) (.cn .zero)) (.lam (.var 3) (.sort 2))))]) 0 (mapAt (imageFn [(.app (.sort 1) (.lam (.pi (.var 1) (.sort 0)) (.cn .nat))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.sort 0)), (.sort 0), (.pi (.sort 1) (.sort 0))]) 0 (.lam (.cn .nat) (.pi (.pi (.lam (.lam (.cn .nat) (.sort 2)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0)))) (.app (.var 5) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .nat))))))) = (.lam (.cn .nat) (.pi (.pi (.lam (.lam (.cn .nat) (.sort 2)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0)))) (.app (.pi (.sort 1) (.sort 0)) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .nat)))))) := by decide
example : mapAt (imageFn [(.app (.sort 1) (.lam (.pi (.lam (.app (.lam (.var 3) (.var 4)) (.app (.cn .zero) (.cn .zero))) (.lam (.lam (.var 3) (.cn .zero)) (.lam (.var 3) (.sort 2)))) (.sort 0)) (.cn .nat))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.sort 0)), (.sort 0), (.pi (.sort 1) (.sort 0))]) 0 (.lam (.cn .nat) (.pi (.pi (.lam (.lam (.cn .nat) (.sort 2)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0)))) (.app (.var 5) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .nat)))))) = (.lam (.cn .nat) (.pi (.pi (.lam (.lam (.cn .nat) (.sort 2)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0)))) (.app (.pi (.sort 1) (.sort 0)) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .nat)))))) := by decide
-- 105_beta_3
example : mapAt (imageFn [(.app (.sort 1) (.lam (.pi (.var 1) (.sort 0)) (.cn .nat))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.sort 0)), (.sort 0), (.pi (.sort 1) (.sort 0))]) 0 (subst (.app (.cn .zero) (.app (.app (.cn .zero) (.cn .zero)) (.lam (.var 0) (.sort 2)))) 0 (.pi (.lam (.app (.app (.app (.var 0) (.var 0)) (.lam (.var 0) (.cn .zero))) (.app (.lam (.var 2) (.var 3)) (.app (.sort 2) (.sort 2)))) (.pi (.lam (.sort 1) (.lam (.var 1) (.var 5))) (.pi (.sort 1) (.lam (.cn .zero) (.cn .nat))))) (.pi (.lam (.app (.pi (.sort 0) (.var 6)) (.cn .nat)) (.pi (.app (.cn .zero) (.var 1)) (.var 0))) (.cn .nat)))) = (.pi (.lam (.app (.app (.app (.app (.cn .zero) (.app (.app (.cn .zero) (.cn .zero)) (.lam (.app (.sort 1) (.lam (.pi (.var 1) (.sort 0)) (.cn .nat))) (.sort 2)))) (.app (.cn .zero) (.app (.app (.cn .zero) (.cn .zero)) (.lam (.app (.sort 1) (.lam (.pi (.var 1) (.sort 0)) (.cn .nat))) (.sort 2))))) (.lam (.app (.cn .zero) (.app (.app (.cn .zero) (.cn .zero)) (.lam (.app (.sort 1) (.lam (.pi (.var 1) (.sort 0)) (.cn .nat))) (.sort 2)))) (.cn .zero))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.sort 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.sort 0))) (.app (.sort 2) (.sort 2)))) (.pi (.lam (.sort 1) (.lam (.var 1) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.sort 0)))) (.pi (.sort 1) (.lam (.cn .zero) (.cn .nat))))) (.pi (.lam (.app (.pi (.sort 0) (.pi (.sort 1) (.sort 0))) (.cn .nat)) (.pi (.app (.cn .zero) (.var 1)) (.var 0))) (.cn .nat))) := by decide
example : subst (mapAt (imageFn [(.app (.sort 1) (.lam (.pi (.var 1) (.sort 0)) (.cn .nat))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.sort 0)), (.sort 0), (.pi (.sort 1) (.sort 0))]) 0 (.app (.cn .zero) (.app (.app (.cn .zero) (.cn .zero)) (.lam (.var 0) (.sort 2))))) 0 (mapAt (imageFn [(.app (.sort 1) (.lam (.pi (.var 1) (.sort 0)) (.cn .nat))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.sort 0)), (.sort 0), (.pi (.sort 1) (.sort 0))]) 1 (.pi (.lam (.app (.app (.app (.var 0) (.var 0)) (.lam (.var 0) (.cn .zero))) (.app (.lam (.var 2) (.var 3)) (.app (.sort 2) (.sort 2)))) (.pi (.lam (.sort 1) (.lam (.var 1) (.var 5))) (.pi (.sort 1) (.lam (.cn .zero) (.cn .nat))))) (.pi (.lam (.app (.pi (.sort 0) (.var 6)) (.cn .nat)) (.pi (.app (.cn .zero) (.var 1)) (.var 0))) (.cn .nat)))) = (.pi (.lam (.app (.app (.app (.app (.cn .zero) (.app (.app (.cn .zero) (.cn .zero)) (.lam (.app (.sort 1) (.lam (.pi (.var 1) (.sort 0)) (.cn .nat))) (.sort 2)))) (.app (.cn .zero) (.app (.app (.cn .zero) (.cn .zero)) (.lam (.app (.sort 1) (.lam (.pi (.var 1) (.sort 0)) (.cn .nat))) (.sort 2))))) (.lam (.app (.cn .zero) (.app (.app (.cn .zero) (.cn .zero)) (.lam (.app (.sort 1) (.lam (.pi (.var 1) (.sort 0)) (.cn .nat))) (.sort 2)))) (.cn .zero))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.sort 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.sort 0))) (.app (.sort 2) (.sort 2)))) (.pi (.lam (.sort 1) (.lam (.var 1) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.app (.cn .zero) (.cn .nat))) (.sort 0)))) (.pi (.sort 1) (.lam (.cn .zero) (.cn .nat))))) (.pi (.lam (.app (.pi (.sort 0) (.pi (.sort 1) (.sort 0))) (.cn .nat)) (.pi (.app (.cn .zero) (.var 1)) (.var 0))) (.cn .nat))) := by decide
-- 105_rename_3
example : mapAt (imageFn [(.var 3), (.var 0)]) 0 (mapAt (imageFn [(.var 1), (.var 1), (.var 1), (.var 0)]) 0 (.lam (.cn .nat) (.pi (.pi (.lam (.lam (.cn .nat) (.sort 2)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0)))) (.app (.var 5) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .nat))))))) = (.lam (.cn .nat) (.pi (.pi (.lam (.lam (.cn .nat) (.sort 2)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0)))) (.app (.var 5) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .nat)))))) := by decide
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0), (.var 3)]) 0 (.lam (.cn .nat) (.pi (.pi (.lam (.lam (.cn .nat) (.sort 2)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0)))) (.app (.var 5) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .nat)))))) = (.lam (.cn .nat) (.pi (.pi (.lam (.lam (.cn .nat) (.sort 2)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0)))) (.app (.var 5) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .nat)))))) := by decide
example : ren (fun i => (([3, 0] : List Nat)[i]?).getD i) (ren (fun i => (([1, 1, 1, 0] : List Nat)[i]?).getD i) (.lam (.cn .nat) (.pi (.pi (.lam (.lam (.cn .nat) (.sort 2)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0)))) (.app (.var 5) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .nat))))))) = (.lam (.cn .nat) (.pi (.pi (.lam (.lam (.cn .nat) (.sort 2)) (.pi (.sort 2) (.cn .zero))) (.app (.pi (.cn .nat) (.sort 0)) (.pi (.var 1) (.sort 0)))) (.app (.var 5) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .nat)))))) := by decide
-- 105_compose_4
example : mapAt (imageFn [(.cn .nat), (.lam (.sort 2) (.sort 2)), (.lam (.cn .nat) (.app (.lam (.sort 1) (.cn .nat)) (.lam (.var 0) (.var 0))))]) 0 (mapAt (imageFn [(.app (.app (.pi (.cn .zero) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 0)) (.lam (.cn .nat) (.sort 0)))), (.app (.pi (.lam (.var 0) (.cn .nat)) (.lam (.sort 1) (.sort 0))) (.pi (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat))))]) 0 (.lam (.pi (.pi (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.lam (.var 1) (.app (.cn .zero) (.sort 0)))) (.app (.cn .nat) (.app (.cn .nat) (.app (.cn .nat) (.cn .nat))))) (.app (.app (.app (.pi (.var 1) (.cn .nat)) (.app (.cn .zero) (.sort 0))) (.cn .zero)) (.pi (.app (.lam (.cn .nat) (.cn .zero)) (.pi (.var 2) (.sort 0))) (.lam (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))))))) = (.lam (.pi (.pi (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.lam (.app (.app (.pi (.cn .zero) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 0)) (.lam (.cn .nat) (.sort 0)))) (.app (.cn .zero) (.sort 0)))) (.app (.cn .nat) (.app (.cn .nat) (.app (.cn .nat) (.cn .nat))))) (.app (.app (.app (.pi (.app (.app (.pi (.cn .zero) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 0)) (.lam (.cn .nat) (.sort 0)))) (.cn .nat)) (.app (.cn .zero) (.sort 0))) (.cn .zero)) (.pi (.app (.lam (.cn .nat) (.cn .zero)) (.pi (.app (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))) (.pi (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat)))) (.sort 0))) (.lam (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.cn .nat)))))) := by decide
example : mapAt (imageFn [(.app (.app (.pi (.cn .zero) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 0)) (.lam (.cn .nat) (.sort 0)))), (.app (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))) (.pi (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat))))]) 0 (.lam (.pi (.pi (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.lam (.var 1) (.app (.cn .zero) (.sort 0)))) (.app (.cn .nat) (.app (.cn .nat) (.app (.cn .nat) (.cn .nat))))) (.app (.app (.app (.pi (.var 1) (.cn .nat)) (.app (.cn .zero) (.sort 0))) (.cn .zero)) (.pi (.app (.lam (.cn .nat) (.cn .zero)) (.pi (.var 2) (.sort 0))) (.lam (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.cn .nat)))))) = (.lam (.pi (.pi (.app (.pi (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.lam (.app (.app (.pi (.cn .zero) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 0)) (.lam (.cn .nat) (.sort 0)))) (.app (.cn .zero) (.sort 0)))) (.app (.cn .nat) (.app (.cn .nat) (.app (.cn .nat) (.cn .nat))))) (.app (.app (.app (.pi (.app (.app (.pi (.cn .zero) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 0)) (.lam (.cn .nat) (.sort 0)))) (.cn .nat)) (.app (.cn .zero) (.sort 0))) (.cn .zero)) (.pi (.app (.lam (.cn .nat) (.cn .zero)) (.pi (.app (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))) (.pi (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat)))) (.sort 0))) (.lam (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.cn .nat)))))) := by decide
-- 105_beta_4
example : mapAt (imageFn [(.app (.app (.pi (.cn .zero) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 0)) (.lam (.cn .nat) (.sort 0)))), (.app (.pi (.lam (.var 0) (.cn .nat)) (.lam (.sort 1) (.sort 0))) (.pi (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat))))]) 0 (subst (.lam (.pi (.app (.var 0) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.cn .zero)) 0 (.var 2)) = (.app (.pi (.lam (.var 0) (.cn .nat)) (.lam (.sort 1) (.sort 0))) (.pi (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat)))) := by decide
example : subst (mapAt (imageFn [(.app (.app (.pi (.cn .zero) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 0)) (.lam (.cn .nat) (.sort 0)))), (.app (.pi (.lam (.var 0) (.cn .nat)) (.lam (.sort 1) (.sort 0))) (.pi (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat))))]) 0 (.lam (.pi (.app (.var 0) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.cn .zero))) 0 (mapAt (imageFn [(.app (.app (.pi (.cn .zero) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.app (.cn .nat) (.sort 0)) (.lam (.cn .nat) (.sort 0)))), (.app (.pi (.lam (.var 0) (.cn .nat)) (.lam (.sort 1) (.sort 0))) (.pi (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat))))]) 1 (.var 2)) = (.app (.pi (.lam (.var 0) (.cn .nat)) (.lam (.sort 1) (.sort 0))) (.pi (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat)))) := by decide
-- 105_compose_5
example : mapAt (imageFn [(.var 0), (.lam (.sort 1) (.app (.lam (.sort 0) (.sort 2)) (.pi (.sort 2) (.sort 2)))), (.app (.pi (.lam (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.cn .nat))) (.sort 0)), (.app (.pi (.cn .zero) (.pi (.cn .nat) (.var 0))) (.lam (.app (.var 0) (.cn .zero)) (.app (.sort 0) (.cn .nat))))]) 0 (mapAt (imageFn [(.app (.lam (.lam (.var 1) (.sort 0)) (.app (.cn .zero) (.sort 2))) (.pi (.var 2) (.cn .zero))), (.lam (.pi (.cn .zero) (.cn .zero)) (.lam (.lam (.sort 1) (.cn .nat)) (.app (.cn .nat) (.cn .nat)))), (.cn .zero), (.pi (.cn .nat) (.app (.pi (.sort 1) (.sort 2)) (.pi (.var 4) (.cn .nat))))]) 0 (.app (.lam (.pi (.pi (.pi (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .nat))) (.app (.pi (.var 4) (.var 3)) (.pi (.sort 2) (.cn .zero)))) (.app (.lam (.sort 2) (.var 5)) (.sort 0))) (.app (.lam (.cn .zero) (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 0))) (.lam (.pi (.pi (.sort 2) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.sort 2))))) = (.app (.lam (.pi (.pi (.pi (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .nat))) (.app (.pi (.pi (.cn .nat) (.app (.pi (.sort 1) (.sort 2)) (.pi (.app (.pi (.cn .zero) (.pi (.cn .nat) (.var 0))) (.lam (.app (.var 2) (.cn .zero)) (.app (.sort 0) (.cn .nat)))) (.cn .nat)))) (.lam (.pi (.cn .zero) (.cn .zero)) (.lam (.lam (.sort 1) (.cn .nat)) (.app (.cn .nat) (.cn .nat))))) (.pi (.sort 2) (.cn .zero)))) (.app (.lam (.sort 2) (.pi (.cn .nat) (.app (.pi (.sort 1) (.sort 2)) (.pi (.app (.pi (.cn .zero) (.pi (.cn .nat) (.var 0))) (.lam (.app (.var 3) (.cn .zero)) (.app (.sort 0) (.cn .nat)))) (.cn .nat))))) (.sort 0))) (.app (.lam (.cn .zero) (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 0))) (.lam (.pi (.pi (.sort 2) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.sort 2)))) := by decide
example : mapAt (imageFn [(.app (.lam (.lam (.lam (.sort 1) (.app (.lam (.sort 0) (.sort 2)) (.pi (.sort 2) (.sort 2)))) (.sort 0)) (.app (.cn .zero) (.sort 2))) (.pi (.app (.pi (.lam (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.cn .nat))) (.sort 0)) (.cn .zero))), (.lam (.pi (.cn .zero) (.cn .zero)) (.lam (.lam (.sort 1) (.cn .nat)) (.app (.cn .nat) (.cn .nat)))), (.cn .zero), (.pi (.cn .nat) (.app (.pi (.sort 1) (.sort 2)) (.pi (.app (.pi (.cn .zero) (.pi (.cn .nat) (.var 0))) (.lam (.app (.var 1) (.cn .zero)) (.app (.sort 0) (.cn .nat)))) (.cn .nat))))]) 0 (.app (.lam (.pi (.pi (.pi (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .nat))) (.app (.pi (.var 4) (.var 3)) (.pi (.sort 2) (.cn .zero)))) (.app (.lam (.sort 2) (.var 5)) (.sort 0))) (.app (.lam (.cn .zero) (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 0))) (.lam (.pi (.pi (.sort 2) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.sort 2)))) = (.app (.lam (.pi (.pi (.pi (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .nat))) (.app (.pi (.pi (.cn .nat) (.app (.pi (.sort 1) (.sort 2)) (.pi (.app (.pi (.cn .zero) (.pi (.cn .nat) (.var 0))) (.lam (.app (.var 2) (.cn .zero)) (.app (.sort 0) (.cn .nat)))) (.cn .nat)))) (.lam (.pi (.cn .zero) (.cn .zero)) (.lam (.lam (.sort 1) (.cn .nat)) (.app (.cn .nat) (.cn .nat))))) (.pi (.sort 2) (.cn .zero)))) (.app (.lam (.sort 2) (.pi (.cn .nat) (.app (.pi (.sort 1) (.sort 2)) (.pi (.app (.pi (.cn .zero) (.pi (.cn .nat) (.var 0))) (.lam (.app (.var 3) (.cn .zero)) (.app (.sort 0) (.cn .nat)))) (.cn .nat))))) (.sort 0))) (.app (.lam (.cn .zero) (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 0))) (.lam (.pi (.pi (.sort 2) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.sort 2)))) := by decide
-- 105_beta_5
example : mapAt (imageFn [(.app (.lam (.lam (.var 1) (.sort 0)) (.app (.cn .zero) (.sort 2))) (.pi (.var 2) (.cn .zero))), (.lam (.pi (.cn .zero) (.cn .zero)) (.lam (.lam (.sort 1) (.cn .nat)) (.app (.cn .nat) (.cn .nat)))), (.cn .zero), (.pi (.cn .nat) (.app (.pi (.sort 1) (.sort 2)) (.pi (.var 4) (.cn .nat))))]) 0 (subst (.pi (.pi (.lam (.sort 0) (.sort 1)) (.pi (.var 3) (.cn .zero))) (.app (.cn .zero) (.app (.cn .nat) (.cn .zero)))) 0 (.lam (.pi (.app (.lam (.pi (.var 1) (.cn .nat)) (.lam (.cn .nat) (.var 4))) (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.cn .zero)))) (.lam (.pi (.app (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.sort 2))) (.cn .nat))) (.lam (.lam (.app (.app (.sort 1) (.cn .zero)) (.pi (.cn .zero) (.cn .nat))) (.lam (.var 5) (.app (.var 7) (.var 2)))) (.cn .nat)))) = (.lam (.pi (.app (.lam (.pi (.app (.lam (.lam (.var 1) (.sort 0)) (.app (.cn .zero) (.sort 2))) (.pi (.var 2) (.cn .zero))) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.cn .zero) (.cn .zero)) (.lam (.lam (.sort 1) (.cn .nat)) (.app (.cn .nat) (.cn .nat)))))) (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.cn .zero)))) (.lam (.pi (.app (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.sort 2))) (.cn .nat))) (.lam (.lam (.app (.app (.sort 1) (.cn .zero)) (.pi (.cn .zero) (.cn .nat))) (.lam (.cn .zero) (.app (.pi (.cn .nat) (.app (.pi (.sort 1) (.sort 2)) (.pi (.var 7) (.cn .nat)))) (.var 2)))) (.cn .nat))) := by decide
example : subst (mapAt (imageFn [(.app (.lam (.lam (.var 1) (.sort 0)) (.app (.cn .zero) (.sort 2))) (.pi (.var 2) (.cn .zero))), (.lam (.pi (.cn .zero) (.cn .zero)) (.lam (.lam (.sort 1) (.cn .nat)) (.app (.cn .nat) (.cn .nat)))), (.cn .zero), (.pi (.cn .nat) (.app (.pi (.sort 1) (.sort 2)) (.pi (.var 4) (.cn .nat))))]) 0 (.pi (.pi (.lam (.sort 0) (.sort 1)) (.pi (.var 3) (.cn .zero))) (.app (.cn .zero) (.app (.cn .nat) (.cn .zero))))) 0 (mapAt (imageFn [(.app (.lam (.lam (.var 1) (.sort 0)) (.app (.cn .zero) (.sort 2))) (.pi (.var 2) (.cn .zero))), (.lam (.pi (.cn .zero) (.cn .zero)) (.lam (.lam (.sort 1) (.cn .nat)) (.app (.cn .nat) (.cn .nat)))), (.cn .zero), (.pi (.cn .nat) (.app (.pi (.sort 1) (.sort 2)) (.pi (.var 4) (.cn .nat))))]) 1 (.lam (.pi (.app (.lam (.pi (.var 1) (.cn .nat)) (.lam (.cn .nat) (.var 4))) (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.cn .zero)))) (.lam (.pi (.app (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.sort 2))) (.cn .nat))) (.lam (.lam (.app (.app (.sort 1) (.cn .zero)) (.pi (.cn .zero) (.cn .nat))) (.lam (.var 5) (.app (.var 7) (.var 2)))) (.cn .nat)))) = (.lam (.pi (.app (.lam (.pi (.app (.lam (.lam (.var 1) (.sort 0)) (.app (.cn .zero) (.sort 2))) (.pi (.var 2) (.cn .zero))) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.cn .zero) (.cn .zero)) (.lam (.lam (.sort 1) (.cn .nat)) (.app (.cn .nat) (.cn .nat)))))) (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.cn .zero)))) (.lam (.pi (.app (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.sort 2))) (.cn .nat))) (.lam (.lam (.app (.app (.sort 1) (.cn .zero)) (.pi (.cn .zero) (.cn .nat))) (.lam (.cn .zero) (.app (.pi (.cn .nat) (.app (.pi (.sort 1) (.sort 2)) (.pi (.var 7) (.cn .nat)))) (.var 2)))) (.cn .nat))) := by decide
-- 105_rename_5
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0), (.var 0)]) 0 (mapAt (imageFn [(.var 2), (.var 3), (.var 3), (.var 1)]) 0 (.app (.lam (.pi (.pi (.pi (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .nat))) (.app (.pi (.var 4) (.var 3)) (.pi (.sort 2) (.cn .zero)))) (.app (.lam (.sort 2) (.var 5)) (.sort 0))) (.app (.lam (.cn .zero) (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 0))) (.lam (.pi (.pi (.sort 2) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.sort 2))))) = (.app (.lam (.pi (.pi (.pi (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .nat))) (.app (.pi (.var 1) (.var 2)) (.pi (.sort 2) (.cn .zero)))) (.app (.lam (.sort 2) (.var 2)) (.sort 0))) (.app (.lam (.cn .zero) (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 0))) (.lam (.pi (.pi (.sort 2) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.sort 2)))) := by decide
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0), (.var 0)]) 0 (.app (.lam (.pi (.pi (.pi (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .nat))) (.app (.pi (.var 4) (.var 3)) (.pi (.sort 2) (.cn .zero)))) (.app (.lam (.sort 2) (.var 5)) (.sort 0))) (.app (.lam (.cn .zero) (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 0))) (.lam (.pi (.pi (.sort 2) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.sort 2)))) = (.app (.lam (.pi (.pi (.pi (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .nat))) (.app (.pi (.var 1) (.var 2)) (.pi (.sort 2) (.cn .zero)))) (.app (.lam (.sort 2) (.var 2)) (.sort 0))) (.app (.lam (.cn .zero) (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 0))) (.lam (.pi (.pi (.sort 2) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.sort 2)))) := by decide
example : ren (fun i => (([0, 0, 0, 0] : List Nat)[i]?).getD i) (ren (fun i => (([2, 3, 3, 1] : List Nat)[i]?).getD i) (.app (.lam (.pi (.pi (.pi (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .nat))) (.app (.pi (.var 4) (.var 3)) (.pi (.sort 2) (.cn .zero)))) (.app (.lam (.sort 2) (.var 5)) (.sort 0))) (.app (.lam (.cn .zero) (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 0))) (.lam (.pi (.pi (.sort 2) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.sort 2))))) = (.app (.lam (.pi (.pi (.pi (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.cn .nat))) (.app (.pi (.var 1) (.var 2)) (.pi (.sort 2) (.cn .zero)))) (.app (.lam (.sort 2) (.var 2)) (.sort 0))) (.app (.lam (.cn .zero) (.pi (.lam (.cn .zero) (.cn .nat)) (.sort 0))) (.lam (.pi (.pi (.sort 2) (.cn .nat)) (.app (.cn .nat) (.cn .nat))) (.sort 2)))) := by decide
-- 106_compose_0
example : mapAt (imageFn [(.lam (.pi (.pi (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.cn .zero) (.cn .nat)) (.var 2)))]) 0 (mapAt (imageFn [(.pi (.cn .nat) (.pi (.cn .zero) (.cn .zero))), (.app (.cn .zero) (.lam (.pi (.sort 1) (.cn .zero)) (.app (.cn .zero) (.sort 0)))), (.var 0)]) 0 (.sort 1)) = (.sort 1) := by decide
example : mapAt (imageFn [(.pi (.cn .nat) (.pi (.cn .zero) (.cn .zero))), (.app (.cn .zero) (.lam (.pi (.sort 1) (.cn .zero)) (.app (.cn .zero) (.sort 0)))), (.lam (.pi (.pi (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.cn .zero) (.cn .nat)) (.var 2)))]) 0 (.sort 1) = (.sort 1) := by decide
-- 106_beta_0
example : mapAt (imageFn [(.pi (.cn .nat) (.pi (.cn .zero) (.cn .zero))), (.app (.cn .zero) (.lam (.pi (.sort 1) (.cn .zero)) (.app (.cn .zero) (.sort 0)))), (.var 0)]) 0 (subst (.app (.pi (.pi (.sort 2) (.cn .nat)) (.lam (.cn .zero) (.sort 2))) (.pi (.app (.cn .nat) (.sort 1)) (.app (.sort 2) (.cn .zero)))) 0 (.lam (.cn .zero) (.pi (.app (.var 1) (.pi (.cn .nat) (.cn .zero))) (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.sort 2)) (.pi (.pi (.var 1) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))))))) = (.lam (.cn .zero) (.pi (.app (.app (.pi (.pi (.sort 2) (.cn .nat)) (.lam (.cn .zero) (.sort 2))) (.pi (.app (.cn .nat) (.sort 1)) (.app (.sort 2) (.cn .zero)))) (.pi (.cn .nat) (.cn .zero))) (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.sort 2)) (.pi (.pi (.var 1) (.cn .nat)) (.lam (.cn .nat) (.cn .nat)))))) := by decide
example : subst (mapAt (imageFn [(.pi (.cn .nat) (.pi (.cn .zero) (.cn .zero))), (.app (.cn .zero) (.lam (.pi (.sort 1) (.cn .zero)) (.app (.cn .zero) (.sort 0)))), (.var 0)]) 0 (.app (.pi (.pi (.sort 2) (.cn .nat)) (.lam (.cn .zero) (.sort 2))) (.pi (.app (.cn .nat) (.sort 1)) (.app (.sort 2) (.cn .zero))))) 0 (mapAt (imageFn [(.pi (.cn .nat) (.pi (.cn .zero) (.cn .zero))), (.app (.cn .zero) (.lam (.pi (.sort 1) (.cn .zero)) (.app (.cn .zero) (.sort 0)))), (.var 0)]) 1 (.lam (.cn .zero) (.pi (.app (.var 1) (.pi (.cn .nat) (.cn .zero))) (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.sort 2)) (.pi (.pi (.var 1) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))))))) = (.lam (.cn .zero) (.pi (.app (.app (.pi (.pi (.sort 2) (.cn .nat)) (.lam (.cn .zero) (.sort 2))) (.pi (.app (.cn .nat) (.sort 1)) (.app (.sort 2) (.cn .zero)))) (.pi (.cn .nat) (.cn .zero))) (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.sort 2)) (.pi (.pi (.var 1) (.cn .nat)) (.lam (.cn .nat) (.cn .nat)))))) := by decide
-- 106_rename_0
example : mapAt (imageFn [(.var 2)]) 0 (mapAt (imageFn [(.var 0), (.var 0), (.var 0)]) 0 (.sort 1)) = (.sort 1) := by decide
example : mapAt (imageFn [(.var 2), (.var 2), (.var 2)]) 0 (.sort 1) = (.sort 1) := by decide
example : ren (fun i => (([2] : List Nat)[i]?).getD i) (ren (fun i => (([0, 0, 0] : List Nat)[i]?).getD i) (.sort 1)) = (.sort 1) := by decide
-- 106_compose_1
example : mapAt (imageFn [(.lam (.app (.pi (.sort 2) (.sort 0)) (.lam (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.var 1)) (.pi (.cn .zero) (.sort 0)))), (.pi (.app (.cn .zero) (.lam (.cn .zero) (.var 0))) (.lam (.app (.cn .zero) (.var 0)) (.pi (.cn .zero) (.sort 2)))), (.app (.pi (.cn .zero) (.app (.cn .zero) (.cn .zero))) (.cn .zero)), (.pi (.pi (.lam (.sort 1) (.cn .zero)) (.lam (.sort 1) (.var 1))) (.cn .zero))]) 0 (mapAt (imageFn [(.app (.pi (.lam (.var 1) (.var 0)) (.app (.cn .nat) (.var 1))) (.cn .nat))]) 0 (.sort 0)) = (.sort 0) := by decide
example : mapAt (imageFn [(.app (.pi (.lam (.pi (.app (.cn .zero) (.lam (.cn .zero) (.var 0))) (.lam (.app (.cn .zero) (.var 0)) (.pi (.cn .zero) (.sort 2)))) (.var 0)) (.app (.cn .nat) (.lam (.app (.pi (.sort 2) (.sort 0)) (.lam (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.var 1)) (.pi (.cn .zero) (.sort 0)))))) (.cn .nat))]) 0 (.sort 0) = (.sort 0) := by decide
-- 106_beta_1
example : mapAt (imageFn [(.app (.pi (.lam (.var 1) (.var 0)) (.app (.cn .nat) (.var 1))) (.cn .nat))]) 0 (subst (.pi (.lam (.lam (.var 0) (.cn .zero)) (.app (.cn .zero) (.sort 0))) (.sort 0)) 0 (.pi (.var 1) (.sort 0))) = (.pi (.app (.pi (.lam (.var 1) (.var 0)) (.app (.cn .nat) (.var 1))) (.cn .nat)) (.sort 0)) := by decide
example : subst (mapAt (imageFn [(.app (.pi (.lam (.var 1) (.var 0)) (.app (.cn .nat) (.var 1))) (.cn .nat))]) 0 (.pi (.lam (.lam (.var 0) (.cn .zero)) (.app (.cn .zero) (.sort 0))) (.sort 0))) 0 (mapAt (imageFn [(.app (.pi (.lam (.var 1) (.var 0)) (.app (.cn .nat) (.var 1))) (.cn .nat))]) 1 (.pi (.var 1) (.sort 0))) = (.pi (.app (.pi (.lam (.var 1) (.var 0)) (.app (.cn .nat) (.var 1))) (.cn .nat)) (.sort 0)) := by decide
-- 106_compose_2
example : mapAt (imageFn [(.pi (.lam (.pi (.sort 0) (.sort 2)) (.app (.cn .zero) (.cn .nat))) (.sort 0)), (.lam (.app (.pi (.var 1) (.cn .nat)) (.cn .nat)) (.cn .zero))]) 0 (mapAt (imageFn [(.pi (.pi (.pi (.var 0) (.cn .nat)) (.pi (.var 0) (.cn .nat))) (.pi (.sort 2) (.pi (.sort 2) (.sort 0)))), (.lam (.var 1) (.app (.cn .zero) (.pi (.cn .zero) (.sort 2)))), (.sort 1), (.lam (.cn .zero) (.pi (.lam (.var 1) (.var 0)) (.sort 0)))]) 0 (.pi (.lam (.lam (.cn .nat) (.lam (.app (.cn .nat) (.cn .nat)) (.sort 1))) (.app (.cn .nat) (.pi (.pi (.cn .zero) (.var 4)) (.pi (.cn .zero) (.sort 1))))) (.app (.var 3) (.lam (.app (.cn .nat) (.pi (.var 3) (.var 5))) (.app (.app (.var 5) (.cn .zero)) (.app (.var 4) (.sort 2))))))) = (.pi (.lam (.lam (.cn .nat) (.lam (.app (.cn .nat) (.cn .nat)) (.sort 1))) (.app (.cn .nat) (.pi (.pi (.cn .zero) (.sort 1)) (.pi (.cn .zero) (.sort 1))))) (.app (.sort 1) (.lam (.app (.cn .nat) (.pi (.sort 1) (.lam (.cn .zero) (.pi (.lam (.pi (.lam (.pi (.sort 0) (.sort 2)) (.app (.cn .zero) (.cn .nat))) (.sort 0)) (.var 0)) (.sort 0))))) (.app (.app (.lam (.cn .zero) (.pi (.lam (.pi (.lam (.pi (.sort 0) (.sort 2)) (.app (.cn .zero) (.cn .nat))) (.sort 0)) (.var 0)) (.sort 0))) (.cn .zero)) (.app (.sort 1) (.sort 2)))))) := by decide
example : mapAt (imageFn [(.pi (.pi (.pi (.pi (.lam (.pi (.sort 0) (.sort 2)) (.app (.cn .zero) (.cn .nat))) (.sort 0)) (.cn .nat)) (.pi (.var 0) (.cn .nat))) (.pi (.sort 2) (.pi (.sort 2) (.sort 0)))), (.lam (.lam (.app (.pi (.var 1) (.cn .nat)) (.cn .nat)) (.cn .zero)) (.app (.cn .zero) (.pi (.cn .zero) (.sort 2)))), (.sort 1), (.lam (.cn .zero) (.pi (.lam (.pi (.lam (.pi (.sort 0) (.sort 2)) (.app (.cn .zero) (.cn .nat))) (.sort 0)) (.var 0)) (.sort 0)))]) 0 (.pi (.lam (.lam (.cn .nat) (.lam (.app (.cn .nat) (.cn .nat)) (.sort 1))) (.app (.cn .nat) (.pi (.pi (.cn .zero) (.var 4)) (.pi (.cn .zero) (.sort 1))))) (.app (.var 3) (.lam (.app (.cn .nat) (.pi (.var 3) (.var 5))) (.app (.app (.var 5) (.cn .zero)) (.app (.var 4) (.sort 2)))))) = (.pi (.lam (.lam (.cn .nat) (.lam (.app (.cn .nat) (.cn .nat)) (.sort 1))) (.app (.cn .nat) (.pi (.pi (.cn .zero) (.sort 1)) (.pi (.cn .zero) (.sort 1))))) (.app (.sort 1) (.lam (.app (.cn .nat) (.pi (.sort 1) (.lam (.cn .zero) (.pi (.lam (.pi (.lam (.pi (.sort 0) (.sort 2)) (.app (.cn .zero) (.cn .nat))) (.sort 0)) (.var 0)) (.sort 0))))) (.app (.app (.lam (.cn .zero) (.pi (.lam (.pi (.lam (.pi (.sort 0) (.sort 2)) (.app (.cn .zero) (.cn .nat))) (.sort 0)) (.var 0)) (.sort 0))) (.cn .zero)) (.app (.sort 1) (.sort 2)))))) := by decide
-- 106_beta_2
example : mapAt (imageFn [(.pi (.pi (.pi (.var 0) (.cn .nat)) (.pi (.var 0) (.cn .nat))) (.pi (.sort 2) (.pi (.sort 2) (.sort 0)))), (.lam (.var 1) (.app (.cn .zero) (.pi (.cn .zero) (.sort 2)))), (.sort 1), (.lam (.cn .zero) (.pi (.lam (.var 1) (.var 0)) (.sort 0)))]) 0 (subst (.lam (.pi (.lam (.sort 2) (.cn .zero)) (.lam (.sort 2) (.var 3))) (.app (.cn .zero) (.cn .zero))) 0 (.lam (.pi (.cn .nat) (.lam (.cn .zero) (.app (.sort 0) (.lam (.cn .zero) (.var 0))))) (.app (.app (.app (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.cn .nat) (.var 0)) (.pi (.cn .zero) (.sort 1)))) (.app (.app (.cn .zero) (.app (.var 5) (.cn .nat))) (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))))) = (.lam (.pi (.cn .nat) (.lam (.cn .zero) (.app (.sort 0) (.lam (.cn .zero) (.var 0))))) (.app (.app (.app (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.cn .nat) (.var 0)) (.pi (.cn .zero) (.sort 1)))) (.app (.app (.cn .zero) (.app (.lam (.cn .zero) (.pi (.lam (.var 2) (.var 0)) (.sort 0))) (.cn .nat))) (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0)))))) := by decide
example : subst (mapAt (imageFn [(.pi (.pi (.pi (.var 0) (.cn .nat)) (.pi (.var 0) (.cn .nat))) (.pi (.sort 2) (.pi (.sort 2) (.sort 0)))), (.lam (.var 1) (.app (.cn .zero) (.pi (.cn .zero) (.sort 2)))), (.sort 1), (.lam (.cn .zero) (.pi (.lam (.var 1) (.var 0)) (.sort 0)))]) 0 (.lam (.pi (.lam (.sort 2) (.cn .zero)) (.lam (.sort 2) (.var 3))) (.app (.cn .zero) (.cn .zero)))) 0 (mapAt (imageFn [(.pi (.pi (.pi (.var 0) (.cn .nat)) (.pi (.var 0) (.cn .nat))) (.pi (.sort 2) (.pi (.sort 2) (.sort 0)))), (.lam (.var 1) (.app (.cn .zero) (.pi (.cn .zero) (.sort 2)))), (.sort 1), (.lam (.cn .zero) (.pi (.lam (.var 1) (.var 0)) (.sort 0)))]) 1 (.lam (.pi (.cn .nat) (.lam (.cn .zero) (.app (.sort 0) (.lam (.cn .zero) (.var 0))))) (.app (.app (.app (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.cn .nat) (.var 0)) (.pi (.cn .zero) (.sort 1)))) (.app (.app (.cn .zero) (.app (.var 5) (.cn .nat))) (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))))) = (.lam (.pi (.cn .nat) (.lam (.cn .zero) (.app (.sort 0) (.lam (.cn .zero) (.var 0))))) (.app (.app (.app (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.cn .nat) (.var 0)) (.pi (.cn .zero) (.sort 1)))) (.app (.app (.cn .zero) (.app (.lam (.cn .zero) (.pi (.lam (.var 2) (.var 0)) (.sort 0))) (.cn .nat))) (.pi (.app (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0)))))) := by decide
-- 106_rename_2
example : mapAt (imageFn [(.var 0), (.var 1)]) 0 (mapAt (imageFn [(.var 1), (.var 0), (.var 1), (.var 1)]) 0 (.pi (.lam (.lam (.cn .nat) (.lam (.app (.cn .nat) (.cn .nat)) (.sort 1))) (.app (.cn .nat) (.pi (.pi (.cn .zero) (.var 4)) (.pi (.cn .zero) (.sort 1))))) (.app (.var 3) (.lam (.app (.cn .nat) (.pi (.var 3) (.var 5))) (.app (.app (.var 5) (.cn .zero)) (.app (.var 4) (.sort 2))))))) = (.pi (.lam (.lam (.cn .nat) (.lam (.app (.cn .nat) (.cn .nat)) (.sort 1))) (.app (.cn .nat) (.pi (.pi (.cn .zero) (.var 3)) (.pi (.cn .zero) (.sort 1))))) (.app (.var 2) (.lam (.app (.cn .nat) (.pi (.var 2) (.var 3))) (.app (.app (.var 3) (.cn .zero)) (.app (.var 3) (.sort 2)))))) := by decide
example : mapAt (imageFn [(.var 1), (.var 0), (.var 1), (.var 1)]) 0 (.pi (.lam (.lam (.cn .nat) (.lam (.app (.cn .nat) (.cn .nat)) (.sort 1))) (.app (.cn .nat) (.pi (.pi (.cn .zero) (.var 4)) (.pi (.cn .zero) (.sort 1))))) (.app (.var 3) (.lam (.app (.cn .nat) (.pi (.var 3) (.var 5))) (.app (.app (.var 5) (.cn .zero)) (.app (.var 4) (.sort 2)))))) = (.pi (.lam (.lam (.cn .nat) (.lam (.app (.cn .nat) (.cn .nat)) (.sort 1))) (.app (.cn .nat) (.pi (.pi (.cn .zero) (.var 3)) (.pi (.cn .zero) (.sort 1))))) (.app (.var 2) (.lam (.app (.cn .nat) (.pi (.var 2) (.var 3))) (.app (.app (.var 3) (.cn .zero)) (.app (.var 3) (.sort 2)))))) := by decide
example : ren (fun i => (([0, 1] : List Nat)[i]?).getD i) (ren (fun i => (([1, 0, 1, 1] : List Nat)[i]?).getD i) (.pi (.lam (.lam (.cn .nat) (.lam (.app (.cn .nat) (.cn .nat)) (.sort 1))) (.app (.cn .nat) (.pi (.pi (.cn .zero) (.var 4)) (.pi (.cn .zero) (.sort 1))))) (.app (.var 3) (.lam (.app (.cn .nat) (.pi (.var 3) (.var 5))) (.app (.app (.var 5) (.cn .zero)) (.app (.var 4) (.sort 2))))))) = (.pi (.lam (.lam (.cn .nat) (.lam (.app (.cn .nat) (.cn .nat)) (.sort 1))) (.app (.cn .nat) (.pi (.pi (.cn .zero) (.var 3)) (.pi (.cn .zero) (.sort 1))))) (.app (.var 2) (.lam (.app (.cn .nat) (.pi (.var 2) (.var 3))) (.app (.app (.var 3) (.cn .zero)) (.app (.var 3) (.sort 2)))))) := by decide
-- 106_compose_3
example : mapAt (imageFn [(.sort 1)]) 0 (mapAt (imageFn []) 0 (.app (.pi (.app (.cn .nat) (.pi (.sort 1) (.lam (.sort 1) (.cn .zero)))) (.pi (.lam (.pi (.sort 0) (.sort 0)) (.app (.sort 2) (.sort 0))) (.app (.cn .zero) (.pi (.sort 0) (.cn .zero))))) (.pi (.lam (.lam (.app (.cn .zero) (.cn .zero)) (.lam (.var 0) (.cn .zero))) (.cn .nat)) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.var 0) (.var 1))) (.pi (.pi (.var 1) (.var 0)) (.cn .nat)))))) = (.app (.pi (.app (.cn .nat) (.pi (.sort 1) (.lam (.sort 1) (.cn .zero)))) (.pi (.lam (.pi (.sort 0) (.sort 0)) (.app (.sort 2) (.sort 0))) (.app (.cn .zero) (.pi (.sort 0) (.cn .zero))))) (.pi (.lam (.lam (.app (.cn .zero) (.cn .zero)) (.lam (.var 0) (.cn .zero))) (.cn .nat)) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.var 0) (.var 1))) (.pi (.pi (.var 1) (.var 0)) (.cn .nat))))) := by decide
example : mapAt (imageFn []) 0 (.app (.pi (.app (.cn .nat) (.pi (.sort 1) (.lam (.sort 1) (.cn .zero)))) (.pi (.lam (.pi (.sort 0) (.sort 0)) (.app (.sort 2) (.sort 0))) (.app (.cn .zero) (.pi (.sort 0) (.cn .zero))))) (.pi (.lam (.lam (.app (.cn .zero) (.cn .zero)) (.lam (.var 0) (.cn .zero))) (.cn .nat)) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.var 0) (.var 1))) (.pi (.pi (.var 1) (.var 0)) (.cn .nat))))) = (.app (.pi (.app (.cn .nat) (.pi (.sort 1) (.lam (.sort 1) (.cn .zero)))) (.pi (.lam (.pi (.sort 0) (.sort 0)) (.app (.sort 2) (.sort 0))) (.app (.cn .zero) (.pi (.sort 0) (.cn .zero))))) (.pi (.lam (.lam (.app (.cn .zero) (.cn .zero)) (.lam (.var 0) (.cn .zero))) (.cn .nat)) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.var 0) (.var 1))) (.pi (.pi (.var 1) (.var 0)) (.cn .nat))))) := by decide
-- 106_beta_3
example : mapAt (imageFn []) 0 (subst (.pi (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))) (.pi (.lam (.cn .nat) (.sort 1)) (.cn .nat))) 0 (.app (.pi (.lam (.pi (.lam (.var 0) (.var 0)) (.lam (.cn .nat) (.var 0))) (.pi (.lam (.cn .zero) (.cn .zero)) (.var 0))) (.app (.sort 2) (.app (.pi (.cn .zero) (.var 2)) (.sort 2)))) (.var 0))) = (.app (.pi (.lam (.pi (.lam (.pi (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))) (.pi (.lam (.cn .nat) (.sort 1)) (.cn .nat))) (.var 0)) (.lam (.cn .nat) (.var 0))) (.pi (.lam (.cn .zero) (.cn .zero)) (.var 0))) (.app (.sort 2) (.app (.pi (.cn .zero) (.pi (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))) (.pi (.lam (.cn .nat) (.sort 1)) (.cn .nat)))) (.sort 2)))) (.pi (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))) (.pi (.lam (.cn .nat) (.sort 1)) (.cn .nat)))) := by decide
example : subst (mapAt (imageFn []) 0 (.pi (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))) (.pi (.lam (.cn .nat) (.sort 1)) (.cn .nat)))) 0 (mapAt (imageFn []) 1 (.app (.pi (.lam (.pi (.lam (.var 0) (.var 0)) (.lam (.cn .nat) (.var 0))) (.pi (.lam (.cn .zero) (.cn .zero)) (.var 0))) (.app (.sort 2) (.app (.pi (.cn .zero) (.var 2)) (.sort 2)))) (.var 0))) = (.app (.pi (.lam (.pi (.lam (.pi (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))) (.pi (.lam (.cn .nat) (.sort 1)) (.cn .nat))) (.var 0)) (.lam (.cn .nat) (.var 0))) (.pi (.lam (.cn .zero) (.cn .zero)) (.var 0))) (.app (.sort 2) (.app (.pi (.cn .zero) (.pi (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))) (.pi (.lam (.cn .nat) (.sort 1)) (.cn .nat)))) (.sort 2)))) (.pi (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))) (.pi (.lam (.cn .nat) (.sort 1)) (.cn .nat)))) := by decide
-- 106_rename_3
example : mapAt (imageFn [(.var 1)]) 0 (mapAt (imageFn []) 0 (.app (.pi (.app (.cn .nat) (.pi (.sort 1) (.lam (.sort 1) (.cn .zero)))) (.pi (.lam (.pi (.sort 0) (.sort 0)) (.app (.sort 2) (.sort 0))) (.app (.cn .zero) (.pi (.sort 0) (.cn .zero))))) (.pi (.lam (.lam (.app (.cn .zero) (.cn .zero)) (.lam (.var 0) (.cn .zero))) (.cn .nat)) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.var 0) (.var 1))) (.pi (.pi (.var 1) (.var 0)) (.cn .nat)))))) = (.app (.pi (.app (.cn .nat) (.pi (.sort 1) (.lam (.sort 1) (.cn .zero)))) (.pi (.lam (.pi (.sort 0) (.sort 0)) (.app (.sort 2) (.sort 0))) (.app (.cn .zero) (.pi (.sort 0) (.cn .zero))))) (.pi (.lam (.lam (.app (.cn .zero) (.cn .zero)) (.lam (.var 0) (.cn .zero))) (.cn .nat)) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.var 0) (.var 1))) (.pi (.pi (.var 1) (.var 0)) (.cn .nat))))) := by decide
example : mapAt (imageFn []) 0 (.app (.pi (.app (.cn .nat) (.pi (.sort 1) (.lam (.sort 1) (.cn .zero)))) (.pi (.lam (.pi (.sort 0) (.sort 0)) (.app (.sort 2) (.sort 0))) (.app (.cn .zero) (.pi (.sort 0) (.cn .zero))))) (.pi (.lam (.lam (.app (.cn .zero) (.cn .zero)) (.lam (.var 0) (.cn .zero))) (.cn .nat)) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.var 0) (.var 1))) (.pi (.pi (.var 1) (.var 0)) (.cn .nat))))) = (.app (.pi (.app (.cn .nat) (.pi (.sort 1) (.lam (.sort 1) (.cn .zero)))) (.pi (.lam (.pi (.sort 0) (.sort 0)) (.app (.sort 2) (.sort 0))) (.app (.cn .zero) (.pi (.sort 0) (.cn .zero))))) (.pi (.lam (.lam (.app (.cn .zero) (.cn .zero)) (.lam (.var 0) (.cn .zero))) (.cn .nat)) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.var 0) (.var 1))) (.pi (.pi (.var 1) (.var 0)) (.cn .nat))))) := by decide
example : ren (fun i => (([1] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.app (.pi (.app (.cn .nat) (.pi (.sort 1) (.lam (.sort 1) (.cn .zero)))) (.pi (.lam (.pi (.sort 0) (.sort 0)) (.app (.sort 2) (.sort 0))) (.app (.cn .zero) (.pi (.sort 0) (.cn .zero))))) (.pi (.lam (.lam (.app (.cn .zero) (.cn .zero)) (.lam (.var 0) (.cn .zero))) (.cn .nat)) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.var 0) (.var 1))) (.pi (.pi (.var 1) (.var 0)) (.cn .nat)))))) = (.app (.pi (.app (.cn .nat) (.pi (.sort 1) (.lam (.sort 1) (.cn .zero)))) (.pi (.lam (.pi (.sort 0) (.sort 0)) (.app (.sort 2) (.sort 0))) (.app (.cn .zero) (.pi (.sort 0) (.cn .zero))))) (.pi (.lam (.lam (.app (.cn .zero) (.cn .zero)) (.lam (.var 0) (.cn .zero))) (.cn .nat)) (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.var 0) (.var 1))) (.pi (.pi (.var 1) (.var 0)) (.cn .nat))))) := by decide
-- 106_compose_4
example : mapAt (imageFn [(.lam (.cn .zero) (.app (.pi (.var 1) (.cn .nat)) (.lam (.cn .nat) (.sort 1)))), (.app (.pi (.cn .nat) (.lam (.cn .nat) (.var 3))) (.app (.sort 2) (.app (.cn .zero) (.cn .nat)))), (.var 0), (.app (.sort 1) (.cn .zero))]) 0 (mapAt (imageFn []) 0 (.pi (.pi (.pi (.lam (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .zero))) (.app (.pi (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 1)))) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.cn .zero))) = (.pi (.pi (.pi (.lam (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .zero))) (.app (.pi (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 1)))) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.cn .zero)) := by decide
example : mapAt (imageFn []) 0 (.pi (.pi (.pi (.lam (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .zero))) (.app (.pi (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 1)))) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.cn .zero)) = (.pi (.pi (.pi (.lam (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .zero))) (.app (.pi (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 1)))) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.cn .zero)) := by decide
-- 106_beta_4
example : mapAt (imageFn []) 0 (subst (.cn .nat) 0 (.lam (.lam (.app (.var 0) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))) (.pi (.app (.lam (.app (.var 0) (.sort 1)) (.app (.sort 1) (.cn .nat))) (.lam (.app (.var 0) (.cn .zero)) (.pi (.sort 0) (.cn .zero)))) (.app (.lam (.lam (.var 1) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.app (.lam (.sort 1) (.sort 1)) (.cn .nat)))))) = (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))) (.pi (.app (.lam (.app (.var 0) (.sort 1)) (.app (.sort 1) (.cn .nat))) (.lam (.app (.var 0) (.cn .zero)) (.pi (.sort 0) (.cn .zero)))) (.app (.lam (.lam (.var 1) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.app (.lam (.sort 1) (.sort 1)) (.cn .nat))))) := by decide
example : subst (mapAt (imageFn []) 0 (.cn .nat)) 0 (mapAt (imageFn []) 1 (.lam (.lam (.app (.var 0) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))) (.pi (.app (.lam (.app (.var 0) (.sort 1)) (.app (.sort 1) (.cn .nat))) (.lam (.app (.var 0) (.cn .zero)) (.pi (.sort 0) (.cn .zero)))) (.app (.lam (.lam (.var 1) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.app (.lam (.sort 1) (.sort 1)) (.cn .nat)))))) = (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))) (.pi (.app (.lam (.app (.var 0) (.sort 1)) (.app (.sort 1) (.cn .nat))) (.lam (.app (.var 0) (.cn .zero)) (.pi (.sort 0) (.cn .zero)))) (.app (.lam (.lam (.var 1) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.app (.lam (.sort 1) (.sort 1)) (.cn .nat))))) := by decide
-- 106_rename_4
example : mapAt (imageFn [(.var 0), (.var 1), (.var 0), (.var 0)]) 0 (mapAt (imageFn []) 0 (.pi (.pi (.pi (.lam (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .zero))) (.app (.pi (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 1)))) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.cn .zero))) = (.pi (.pi (.pi (.lam (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .zero))) (.app (.pi (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 1)))) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.cn .zero)) := by decide
example : mapAt (imageFn []) 0 (.pi (.pi (.pi (.lam (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .zero))) (.app (.pi (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 1)))) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.cn .zero)) = (.pi (.pi (.pi (.lam (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .zero))) (.app (.pi (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 1)))) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.cn .zero)) := by decide
example : ren (fun i => (([0, 1, 0, 0] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.pi (.pi (.pi (.lam (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .zero))) (.app (.pi (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 1)))) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.cn .zero))) = (.pi (.pi (.pi (.lam (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .zero))) (.app (.pi (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 1)))) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.cn .zero)) := by decide
-- 106_compose_5
example : mapAt (imageFn [(.pi (.pi (.app (.sort 2) (.sort 2)) (.lam (.cn .zero) (.cn .zero))) (.app (.cn .zero) (.app (.cn .nat) (.cn .nat)))), (.pi (.var 2) (.app (.app (.cn .nat) (.sort 1)) (.pi (.sort 0) (.cn .zero))))]) 0 (mapAt (imageFn []) 0 (.pi (.sort 1) (.lam (.app (.lam (.pi (.var 0) (.var 0)) (.cn .zero)) (.pi (.app (.var 0) (.cn .nat)) (.pi (.sort 2) (.cn .zero)))) (.lam (.cn .zero) (.cn .nat))))) = (.pi (.sort 1) (.lam (.app (.lam (.pi (.var 0) (.var 0)) (.cn .zero)) (.pi (.app (.var 0) (.cn .nat)) (.pi (.sort 2) (.cn .zero)))) (.lam (.cn .zero) (.cn .nat)))) := by decide
example : mapAt (imageFn []) 0 (.pi (.sort 1) (.lam (.app (.lam (.pi (.var 0) (.var 0)) (.cn .zero)) (.pi (.app (.var 0) (.cn .nat)) (.pi (.sort 2) (.cn .zero)))) (.lam (.cn .zero) (.cn .nat)))) = (.pi (.sort 1) (.lam (.app (.lam (.pi (.var 0) (.var 0)) (.cn .zero)) (.pi (.app (.var 0) (.cn .nat)) (.pi (.sort 2) (.cn .zero)))) (.lam (.cn .zero) (.cn .nat)))) := by decide
-- 106_beta_5
example : mapAt (imageFn []) 0 (subst (.pi (.sort 1) (.app (.lam (.var 0) (.cn .zero)) (.sort 1))) 0 (.lam (.lam (.pi (.lam (.lam (.sort 2) (.cn .zero)) (.sort 1)) (.sort 0)) (.lam (.app (.cn .nat) (.lam (.cn .nat) (.var 0))) (.lam (.lam (.cn .zero) (.sort 0)) (.lam (.var 0) (.sort 1))))) (.pi (.pi (.lam (.app (.cn .zero) (.cn .nat)) (.app (.sort 2) (.cn .zero))) (.app (.app (.cn .zero) (.cn .nat)) (.pi (.sort 0) (.cn .nat)))) (.pi (.app (.cn .zero) (.lam (.cn .zero) (.sort 0))) (.pi (.app (.sort 0) (.cn .nat)) (.lam (.sort 1) (.cn .zero))))))) = (.lam (.lam (.pi (.lam (.lam (.sort 2) (.cn .zero)) (.sort 1)) (.sort 0)) (.lam (.app (.cn .nat) (.lam (.cn .nat) (.var 0))) (.lam (.lam (.cn .zero) (.sort 0)) (.lam (.var 0) (.sort 1))))) (.pi (.pi (.lam (.app (.cn .zero) (.cn .nat)) (.app (.sort 2) (.cn .zero))) (.app (.app (.cn .zero) (.cn .nat)) (.pi (.sort 0) (.cn .nat)))) (.pi (.app (.cn .zero) (.lam (.cn .zero) (.sort 0))) (.pi (.app (.sort 0) (.cn .nat)) (.lam (.sort 1) (.cn .zero)))))) := by decide
example : subst (mapAt (imageFn []) 0 (.pi (.sort 1) (.app (.lam (.var 0) (.cn .zero)) (.sort 1)))) 0 (mapAt (imageFn []) 1 (.lam (.lam (.pi (.lam (.lam (.sort 2) (.cn .zero)) (.sort 1)) (.sort 0)) (.lam (.app (.cn .nat) (.lam (.cn .nat) (.var 0))) (.lam (.lam (.cn .zero) (.sort 0)) (.lam (.var 0) (.sort 1))))) (.pi (.pi (.lam (.app (.cn .zero) (.cn .nat)) (.app (.sort 2) (.cn .zero))) (.app (.app (.cn .zero) (.cn .nat)) (.pi (.sort 0) (.cn .nat)))) (.pi (.app (.cn .zero) (.lam (.cn .zero) (.sort 0))) (.pi (.app (.sort 0) (.cn .nat)) (.lam (.sort 1) (.cn .zero))))))) = (.lam (.lam (.pi (.lam (.lam (.sort 2) (.cn .zero)) (.sort 1)) (.sort 0)) (.lam (.app (.cn .nat) (.lam (.cn .nat) (.var 0))) (.lam (.lam (.cn .zero) (.sort 0)) (.lam (.var 0) (.sort 1))))) (.pi (.pi (.lam (.app (.cn .zero) (.cn .nat)) (.app (.sort 2) (.cn .zero))) (.app (.app (.cn .zero) (.cn .nat)) (.pi (.sort 0) (.cn .nat)))) (.pi (.app (.cn .zero) (.lam (.cn .zero) (.sort 0))) (.pi (.app (.sort 0) (.cn .nat)) (.lam (.sort 1) (.cn .zero)))))) := by decide
-- 106_rename_5
example : mapAt (imageFn [(.var 3), (.var 0)]) 0 (mapAt (imageFn []) 0 (.pi (.sort 1) (.lam (.app (.lam (.pi (.var 0) (.var 0)) (.cn .zero)) (.pi (.app (.var 0) (.cn .nat)) (.pi (.sort 2) (.cn .zero)))) (.lam (.cn .zero) (.cn .nat))))) = (.pi (.sort 1) (.lam (.app (.lam (.pi (.var 0) (.var 0)) (.cn .zero)) (.pi (.app (.var 0) (.cn .nat)) (.pi (.sort 2) (.cn .zero)))) (.lam (.cn .zero) (.cn .nat)))) := by decide
example : mapAt (imageFn []) 0 (.pi (.sort 1) (.lam (.app (.lam (.pi (.var 0) (.var 0)) (.cn .zero)) (.pi (.app (.var 0) (.cn .nat)) (.pi (.sort 2) (.cn .zero)))) (.lam (.cn .zero) (.cn .nat)))) = (.pi (.sort 1) (.lam (.app (.lam (.pi (.var 0) (.var 0)) (.cn .zero)) (.pi (.app (.var 0) (.cn .nat)) (.pi (.sort 2) (.cn .zero)))) (.lam (.cn .zero) (.cn .nat)))) := by decide
example : ren (fun i => (([3, 0] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.pi (.sort 1) (.lam (.app (.lam (.pi (.var 0) (.var 0)) (.cn .zero)) (.pi (.app (.var 0) (.cn .nat)) (.pi (.sort 2) (.cn .zero)))) (.lam (.cn .zero) (.cn .nat))))) = (.pi (.sort 1) (.lam (.app (.lam (.pi (.var 0) (.var 0)) (.cn .zero)) (.pi (.app (.var 0) (.cn .nat)) (.pi (.sort 2) (.cn .zero)))) (.lam (.cn .zero) (.cn .nat)))) := by decide
-- 107_compose_0
example : mapAt (imageFn []) 0 (mapAt (imageFn [(.app (.cn .zero) (.sort 1))]) 0 (.lam (.app (.lam (.app (.app (.cn .zero) (.sort 1)) (.app (.var 0) (.var 0))) (.lam (.app (.cn .nat) (.sort 0)) (.var 2))) (.app (.cn .zero) (.lam (.pi (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .nat))))) (.var 0))) = (.lam (.app (.lam (.app (.app (.cn .zero) (.sort 1)) (.app (.app (.cn .zero) (.sort 1)) (.app (.cn .zero) (.sort 1)))) (.lam (.app (.cn .nat) (.sort 0)) (.app (.cn .zero) (.sort 1)))) (.app (.cn .zero) (.lam (.pi (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .nat))))) (.var 0)) := by decide
example : mapAt (imageFn [(.app (.cn .zero) (.sort 1))]) 0 (.lam (.app (.lam (.app (.app (.cn .zero) (.sort 1)) (.app (.var 0) (.var 0))) (.lam (.app (.cn .nat) (.sort 0)) (.var 2))) (.app (.cn .zero) (.lam (.pi (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .nat))))) (.var 0)) = (.lam (.app (.lam (.app (.app (.cn .zero) (.sort 1)) (.app (.app (.cn .zero) (.sort 1)) (.app (.cn .zero) (.sort 1)))) (.lam (.app (.cn .nat) (.sort 0)) (.app (.cn .zero) (.sort 1)))) (.app (.cn .zero) (.lam (.pi (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.cn .nat))))) (.var 0)) := by decide
-- 107_beta_0
example : mapAt (imageFn [(.app (.cn .zero) (.sort 1))]) 0 (subst (.pi (.app (.sort 1) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.var 1) (.cn .zero)) (.lam (.cn .zero) (.cn .nat)))) 0 (.app (.lam (.lam (.app (.pi (.cn .nat) (.var 2)) (.sort 0)) (.sort 1)) (.pi (.lam (.sort 2) (.lam (.cn .nat) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))))) (.lam (.pi (.pi (.app (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.sort 2) (.cn .zero)) (.lam (.sort 1) (.var 4)))) (.cn .zero)))) = (.app (.lam (.lam (.app (.pi (.cn .nat) (.app (.cn .zero) (.sort 1))) (.sort 0)) (.sort 1)) (.pi (.lam (.sort 2) (.lam (.cn .nat) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))))) (.lam (.pi (.pi (.app (.cn .nat) (.pi (.app (.sort 1) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.app (.cn .zero) (.sort 1)) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))))) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.sort 2) (.cn .zero)) (.lam (.sort 1) (.app (.cn .zero) (.sort 1))))) (.cn .zero))) := by decide
example : subst (mapAt (imageFn [(.app (.cn .zero) (.sort 1))]) 0 (.pi (.app (.sort 1) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.var 1) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))))) 0 (mapAt (imageFn [(.app (.cn .zero) (.sort 1))]) 1 (.app (.lam (.lam (.app (.pi (.cn .nat) (.var 2)) (.sort 0)) (.sort 1)) (.pi (.lam (.sort 2) (.lam (.cn .nat) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))))) (.lam (.pi (.pi (.app (.cn .nat) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.sort 2) (.cn .zero)) (.lam (.sort 1) (.var 4)))) (.cn .zero)))) = (.app (.lam (.lam (.app (.pi (.cn .nat) (.app (.cn .zero) (.sort 1))) (.sort 0)) (.sort 1)) (.pi (.lam (.sort 2) (.lam (.cn .nat) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))))) (.lam (.pi (.pi (.app (.cn .nat) (.pi (.app (.sort 1) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.app (.cn .zero) (.sort 1)) (.cn .zero)) (.lam (.cn .zero) (.cn .nat))))) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.sort 2) (.cn .zero)) (.lam (.sort 1) (.app (.cn .zero) (.sort 1))))) (.cn .zero))) := by decide
-- 107_compose_1
example : mapAt (imageFn [(.app (.app (.app (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.var 2))) (.sort 2)), (.lam (.lam (.app (.cn .zero) (.var 0)) (.app (.cn .zero) (.var 2))) (.app (.app (.sort 1) (.cn .nat)) (.var 2))), (.app (.app (.app (.sort 2) (.cn .nat)) (.lam (.var 1) (.cn .nat))) (.lam (.pi (.sort 2) (.sort 2)) (.lam (.cn .nat) (.sort 1))))]) 0 (mapAt (imageFn [(.pi (.cn .zero) (.var 3)), (.lam (.lam (.pi (.var 0) (.cn .nat)) (.pi (.var 2) (.var 4))) (.lam (.app (.var 2) (.sort 1)) (.pi (.sort 1) (.sort 1))))]) 0 (.pi (.app (.lam (.cn .nat) (.lam (.cn .zero) (.pi (.cn .zero) (.cn .nat)))) (.cn .nat)) (.cn .zero))) = (.pi (.app (.lam (.cn .nat) (.lam (.cn .zero) (.pi (.cn .zero) (.cn .nat)))) (.cn .nat)) (.cn .zero)) := by decide
example : mapAt (imageFn [(.pi (.cn .zero) (.app (.app (.app (.sort 2) (.cn .nat)) (.lam (.var 2) (.cn .nat))) (.lam (.pi (.sort 2) (.sort 2)) (.lam (.cn .nat) (.sort 1))))), (.lam (.lam (.pi (.app (.app (.app (.sort 1) (.cn .zero)) (.lam (.cn .nat) (.var 2))) (.sort 2)) (.cn .nat)) (.pi (.lam (.lam (.app (.cn .zero) (.var 1)) (.app (.cn .zero) (.var 3))) (.app (.app (.sort 1) (.cn .nat)) (.var 3))) (.app (.app (.app (.sort 2) (.cn .nat)) (.lam (.var 3) (.cn .nat))) (.lam (.pi (.sort 2) (.sort 2)) (.lam (.cn .nat) (.sort 1)))))) (.lam (.app (.lam (.lam (.app (.cn .zero) (.var 1)) (.app (.cn .zero) (.var 3))) (.app (.app (.sort 1) (.cn .nat)) (.var 3))) (.sort 1)) (.pi (.sort 1) (.sort 1))))]) 0 (.pi (.app (.lam (.cn .nat) (.lam (.cn .zero) (.pi (.cn .zero) (.cn .nat)))) (.cn .nat)) (.cn .zero)) = (.pi (.app (.lam (.cn .nat) (.lam (.cn .zero) (.pi (.cn .zero) (.cn .nat)))) (.cn .nat)) (.cn .zero)) := by decide
-- 107_beta_1
example : mapAt (imageFn [(.pi (.cn .zero) (.var 3)), (.lam (.lam (.pi (.var 0) (.cn .nat)) (.pi (.var 2) (.var 4))) (.lam (.app (.var 2) (.sort 1)) (.pi (.sort 1) (.sort 1))))]) 0 (subst (.app (.cn .zero) (.lam (.lam (.cn .nat) (.cn .nat)) (.app (.var 2) (.sort 1)))) 0 (.app (.var 2) (.pi (.cn .zero) (.app (.cn .nat) (.app (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.var 4))))))) = (.app (.lam (.lam (.pi (.var 0) (.cn .nat)) (.pi (.var 2) (.var 4))) (.lam (.app (.var 2) (.sort 1)) (.pi (.sort 1) (.sort 1)))) (.pi (.cn .zero) (.app (.cn .nat) (.app (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.lam (.lam (.pi (.var 2) (.cn .nat)) (.pi (.var 4) (.var 6))) (.lam (.app (.var 4) (.sort 1)) (.pi (.sort 1) (.sort 1))))))))) := by decide
example : subst (mapAt (imageFn [(.pi (.cn .zero) (.var 3)), (.lam (.lam (.pi (.var 0) (.cn .nat)) (.pi (.var 2) (.var 4))) (.lam (.app (.var 2) (.sort 1)) (.pi (.sort 1) (.sort 1))))]) 0 (.app (.cn .zero) (.lam (.lam (.cn .nat) (.cn .nat)) (.app (.var 2) (.sort 1))))) 0 (mapAt (imageFn [(.pi (.cn .zero) (.var 3)), (.lam (.lam (.pi (.var 0) (.cn .nat)) (.pi (.var 2) (.var 4))) (.lam (.app (.var 2) (.sort 1)) (.pi (.sort 1) (.sort 1))))]) 1 (.app (.var 2) (.pi (.cn .zero) (.app (.cn .nat) (.app (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.var 4))))))) = (.app (.lam (.lam (.pi (.var 0) (.cn .nat)) (.pi (.var 2) (.var 4))) (.lam (.app (.var 2) (.sort 1)) (.pi (.sort 1) (.sort 1)))) (.pi (.cn .zero) (.app (.cn .nat) (.app (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.lam (.lam (.pi (.var 2) (.cn .nat)) (.pi (.var 4) (.var 6))) (.lam (.app (.var 4) (.sort 1)) (.pi (.sort 1) (.sort 1))))))))) := by decide
-- 107_rename_1
example : mapAt (imageFn [(.var 0), (.var 1), (.var 0)]) 0 (mapAt (imageFn [(.var 2), (.var 0)]) 0 (.pi (.app (.lam (.cn .nat) (.lam (.cn .zero) (.pi (.cn .zero) (.cn .nat)))) (.cn .nat)) (.cn .zero))) = (.pi (.app (.lam (.cn .nat) (.lam (.cn .zero) (.pi (.cn .zero) (.cn .nat)))) (.cn .nat)) (.cn .zero)) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.app (.lam (.cn .nat) (.lam (.cn .zero) (.pi (.cn .zero) (.cn .nat)))) (.cn .nat)) (.cn .zero)) = (.pi (.app (.lam (.cn .nat) (.lam (.cn .zero) (.pi (.cn .zero) (.cn .nat)))) (.cn .nat)) (.cn .zero)) := by decide
example : ren (fun i => (([0, 1, 0] : List Nat)[i]?).getD i) (ren (fun i => (([2, 0] : List Nat)[i]?).getD i) (.pi (.app (.lam (.cn .nat) (.lam (.cn .zero) (.pi (.cn .zero) (.cn .nat)))) (.cn .nat)) (.cn .zero))) = (.pi (.app (.lam (.cn .nat) (.lam (.cn .zero) (.pi (.cn .zero) (.cn .nat)))) (.cn .nat)) (.cn .zero)) := by decide
-- 107_compose_2
example : mapAt (imageFn [(.pi (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 2))) (.cn .nat))]) 0 (mapAt (imageFn [(.pi (.sort 1) (.app (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.sort 1)))), (.lam (.lam (.pi (.cn .zero) (.var 1)) (.cn .zero)) (.pi (.app (.cn .nat) (.var 0)) (.var 2)))]) 0 (.app (.app (.lam (.app (.app (.sort 1) (.cn .nat)) (.pi (.sort 2) (.sort 2))) (.app (.app (.cn .zero) (.var 2)) (.cn .nat))) (.pi (.lam (.app (.var 0) (.sort 1)) (.pi (.var 0) (.var 1))) (.cn .nat))) (.pi (.lam (.lam (.var 0) (.var 2)) (.var 1)) (.lam (.cn .zero) (.cn .nat))))) = (.app (.app (.lam (.app (.app (.sort 1) (.cn .nat)) (.pi (.sort 2) (.sort 2))) (.app (.app (.cn .zero) (.lam (.lam (.pi (.cn .zero) (.pi (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 4))) (.cn .nat))) (.cn .zero)) (.pi (.app (.cn .nat) (.var 0)) (.pi (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 5))) (.cn .nat))))) (.cn .nat))) (.pi (.lam (.app (.pi (.sort 1) (.app (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.sort 1)))) (.sort 1)) (.pi (.var 0) (.var 1))) (.cn .nat))) (.pi (.lam (.lam (.pi (.sort 1) (.app (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.sort 1)))) (.lam (.lam (.pi (.cn .zero) (.pi (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 4))) (.cn .nat))) (.cn .zero)) (.pi (.app (.cn .nat) (.var 0)) (.pi (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 5))) (.cn .nat))))) (.pi (.sort 1) (.app (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.sort 1))))) (.lam (.cn .zero) (.cn .nat)))) := by decide
example : mapAt (imageFn [(.pi (.sort 1) (.app (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.sort 1)))), (.lam (.lam (.pi (.cn .zero) (.pi (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 3))) (.cn .nat))) (.cn .zero)) (.pi (.app (.cn .nat) (.var 0)) (.pi (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 4))) (.cn .nat))))]) 0 (.app (.app (.lam (.app (.app (.sort 1) (.cn .nat)) (.pi (.sort 2) (.sort 2))) (.app (.app (.cn .zero) (.var 2)) (.cn .nat))) (.pi (.lam (.app (.var 0) (.sort 1)) (.pi (.var 0) (.var 1))) (.cn .nat))) (.pi (.lam (.lam (.var 0) (.var 2)) (.var 1)) (.lam (.cn .zero) (.cn .nat)))) = (.app (.app (.lam (.app (.app (.sort 1) (.cn .nat)) (.pi (.sort 2) (.sort 2))) (.app (.app (.cn .zero) (.lam (.lam (.pi (.cn .zero) (.pi (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 4))) (.cn .nat))) (.cn .zero)) (.pi (.app (.cn .nat) (.var 0)) (.pi (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 5))) (.cn .nat))))) (.cn .nat))) (.pi (.lam (.app (.pi (.sort 1) (.app (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.sort 1)))) (.sort 1)) (.pi (.var 0) (.var 1))) (.cn .nat))) (.pi (.lam (.lam (.pi (.sort 1) (.app (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.sort 1)))) (.lam (.lam (.pi (.cn .zero) (.pi (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 4))) (.cn .nat))) (.cn .zero)) (.pi (.app (.cn .nat) (.var 0)) (.pi (.lam (.pi (.cn .zero) (.var 0)) (.app (.cn .nat) (.var 5))) (.cn .nat))))) (.pi (.sort 1) (.app (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.sort 1))))) (.lam (.cn .zero) (.cn .nat)))) := by decide
-- 107_beta_2
example : mapAt (imageFn [(.pi (.sort 1) (.app (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.sort 1)))), (.lam (.lam (.pi (.cn .zero) (.var 1)) (.cn .zero)) (.pi (.app (.cn .nat) (.var 0)) (.var 2)))]) 0 (subst (.lam (.lam (.sort 2) (.app (.cn .zero) (.cn .nat))) (.pi (.app (.var 0) (.cn .nat)) (.sort 0))) 0 (.lam (.cn .zero) (.app (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.cn .nat) (.sort 1))) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .zero)))) (.app (.cn .zero) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))))))) = (.lam (.cn .zero) (.app (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.cn .nat) (.sort 1))) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .zero)))) (.app (.cn .zero) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.cn .zero)))))) := by decide
example : subst (mapAt (imageFn [(.pi (.sort 1) (.app (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.sort 1)))), (.lam (.lam (.pi (.cn .zero) (.var 1)) (.cn .zero)) (.pi (.app (.cn .nat) (.var 0)) (.var 2)))]) 0 (.lam (.lam (.sort 2) (.app (.cn .zero) (.cn .nat))) (.pi (.app (.var 0) (.cn .nat)) (.sort 0)))) 0 (mapAt (imageFn [(.pi (.sort 1) (.app (.app (.cn .nat) (.sort 0)) (.lam (.sort 0) (.sort 1)))), (.lam (.lam (.pi (.cn .zero) (.var 1)) (.cn .zero)) (.pi (.app (.cn .nat) (.var 0)) (.var 2)))]) 1 (.lam (.cn .zero) (.app (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.cn .nat) (.sort 1))) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .zero)))) (.app (.cn .zero) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))))))) = (.lam (.cn .zero) (.app (.lam (.lam (.app (.cn .nat) (.sort 0)) (.app (.cn .nat) (.sort 1))) (.pi (.app (.cn .nat) (.cn .zero)) (.app (.sort 1) (.cn .zero)))) (.app (.cn .zero) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.cn .zero)))))) := by decide
-- 107_rename_2
example : mapAt (imageFn [(.var 0)]) 0 (mapAt (imageFn [(.var 0), (.var 0)]) 0 (.app (.app (.lam (.app (.app (.sort 1) (.cn .nat)) (.pi (.sort 2) (.sort 2))) (.app (.app (.cn .zero) (.var 2)) (.cn .nat))) (.pi (.lam (.app (.var 0) (.sort 1)) (.pi (.var 0) (.var 1))) (.cn .nat))) (.pi (.lam (.lam (.var 0) (.var 2)) (.var 1)) (.lam (.cn .zero) (.cn .nat))))) = (.app (.app (.lam (.app (.app (.sort 1) (.cn .nat)) (.pi (.sort 2) (.sort 2))) (.app (.app (.cn .zero) (.var 1)) (.cn .nat))) (.pi (.lam (.app (.var 0) (.sort 1)) (.pi (.var 0) (.var 1))) (.cn .nat))) (.pi (.lam (.lam (.var 0) (.var 1)) (.var 1)) (.lam (.cn .zero) (.cn .nat)))) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.app (.app (.lam (.app (.app (.sort 1) (.cn .nat)) (.pi (.sort 2) (.sort 2))) (.app (.app (.cn .zero) (.var 2)) (.cn .nat))) (.pi (.lam (.app (.var 0) (.sort 1)) (.pi (.var 0) (.var 1))) (.cn .nat))) (.pi (.lam (.lam (.var 0) (.var 2)) (.var 1)) (.lam (.cn .zero) (.cn .nat)))) = (.app (.app (.lam (.app (.app (.sort 1) (.cn .nat)) (.pi (.sort 2) (.sort 2))) (.app (.app (.cn .zero) (.var 1)) (.cn .nat))) (.pi (.lam (.app (.var 0) (.sort 1)) (.pi (.var 0) (.var 1))) (.cn .nat))) (.pi (.lam (.lam (.var 0) (.var 1)) (.var 1)) (.lam (.cn .zero) (.cn .nat)))) := by decide
example : ren (fun i => (([0] : List Nat)[i]?).getD i) (ren (fun i => (([0, 0] : List Nat)[i]?).getD i) (.app (.app (.lam (.app (.app (.sort 1) (.cn .nat)) (.pi (.sort 2) (.sort 2))) (.app (.app (.cn .zero) (.var 2)) (.cn .nat))) (.pi (.lam (.app (.var 0) (.sort 1)) (.pi (.var 0) (.var 1))) (.cn .nat))) (.pi (.lam (.lam (.var 0) (.var 2)) (.var 1)) (.lam (.cn .zero) (.cn .nat))))) = (.app (.app (.lam (.app (.app (.sort 1) (.cn .nat)) (.pi (.sort 2) (.sort 2))) (.app (.app (.cn .zero) (.var 1)) (.cn .nat))) (.pi (.lam (.app (.var 0) (.sort 1)) (.pi (.var 0) (.var 1))) (.cn .nat))) (.pi (.lam (.lam (.var 0) (.var 1)) (.var 1)) (.lam (.cn .zero) (.cn .nat)))) := by decide
-- 107_compose_3
example : mapAt (imageFn []) 0 (mapAt (imageFn [(.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero))))]) 0 (.lam (.app (.app (.app (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.var 1))) (.app (.pi (.pi (.sort 2) (.cn .zero)) (.lam (.var 1) (.var 0))) (.app (.app (.cn .nat) (.sort 2)) (.pi (.cn .zero) (.sort 2))))) (.var 1))) = (.lam (.app (.app (.app (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero)))))) (.app (.pi (.pi (.sort 2) (.cn .zero)) (.lam (.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero)))) (.var 0))) (.app (.app (.cn .nat) (.sort 2)) (.pi (.cn .zero) (.sort 2))))) (.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero))))) := by decide
example : mapAt (imageFn [(.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero))))]) 0 (.lam (.app (.app (.app (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.var 1))) (.app (.pi (.pi (.sort 2) (.cn .zero)) (.lam (.var 1) (.var 0))) (.app (.app (.cn .nat) (.sort 2)) (.pi (.cn .zero) (.sort 2))))) (.var 1)) = (.lam (.app (.app (.app (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero)))))) (.app (.pi (.pi (.sort 2) (.cn .zero)) (.lam (.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero)))) (.var 0))) (.app (.app (.cn .nat) (.sort 2)) (.pi (.cn .zero) (.sort 2))))) (.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero))))) := by decide
-- 107_beta_3
example : mapAt (imageFn [(.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero))))]) 0 (subst (.app (.lam (.cn .zero) (.app (.var 1) (.sort 1))) (.var 0)) 0 (.app (.pi (.cn .zero) (.cn .nat)) (.var 0))) = (.app (.pi (.cn .zero) (.cn .nat)) (.app (.lam (.cn .zero) (.app (.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero)))) (.sort 1))) (.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero)))))) := by decide
example : subst (mapAt (imageFn [(.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero))))]) 0 (.app (.lam (.cn .zero) (.app (.var 1) (.sort 1))) (.var 0))) 0 (mapAt (imageFn [(.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero))))]) 1 (.app (.pi (.cn .zero) (.cn .nat)) (.var 0))) = (.app (.pi (.cn .zero) (.cn .nat)) (.app (.lam (.cn .zero) (.app (.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero)))) (.sort 1))) (.pi (.pi (.sort 1) (.cn .zero)) (.app (.pi (.var 0) (.sort 2)) (.app (.cn .nat) (.cn .zero)))))) := by decide
-- 107_compose_4
example : mapAt (imageFn []) 0 (mapAt (imageFn [(.pi (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.var 0) (.cn .zero))) (.app (.lam (.sort 0) (.cn .zero)) (.var 0))), (.lam (.cn .nat) (.lam (.app (.cn .zero) (.var 0)) (.pi (.cn .zero) (.cn .zero)))), (.cn .nat), (.cn .nat)]) 0 (.app (.cn .nat) (.app (.lam (.lam (.app (.var 3) (.cn .zero)) (.app (.cn .zero) (.sort 1))) (.lam (.lam (.cn .zero) (.sort 2)) (.lam (.cn .nat) (.var 3)))) (.lam (.lam (.app (.cn .zero) (.sort 2)) (.lam (.cn .zero) (.cn .zero))) (.sort 0))))) = (.app (.cn .nat) (.app (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.sort 1))) (.lam (.lam (.cn .zero) (.sort 2)) (.lam (.cn .nat) (.pi (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.var 0) (.cn .zero))) (.app (.lam (.sort 0) (.cn .zero)) (.var 0)))))) (.lam (.lam (.app (.cn .zero) (.sort 2)) (.lam (.cn .zero) (.cn .zero))) (.sort 0)))) := by decide
example : mapAt (imageFn [(.pi (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.var 0) (.cn .zero))) (.app (.lam (.sort 0) (.cn .zero)) (.var 0))), (.lam (.cn .nat) (.lam (.app (.cn .zero) (.var 0)) (.pi (.cn .zero) (.cn .zero)))), (.cn .nat), (.cn .nat)]) 0 (.app (.cn .nat) (.app (.lam (.lam (.app (.var 3) (.cn .zero)) (.app (.cn .zero) (.sort 1))) (.lam (.lam (.cn .zero) (.sort 2)) (.lam (.cn .nat) (.var 3)))) (.lam (.lam (.app (.cn .zero) (.sort 2)) (.lam (.cn .zero) (.cn .zero))) (.sort 0)))) = (.app (.cn .nat) (.app (.lam (.lam (.app (.cn .nat) (.cn .zero)) (.app (.cn .zero) (.sort 1))) (.lam (.lam (.cn .zero) (.sort 2)) (.lam (.cn .nat) (.pi (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.var 0) (.cn .zero))) (.app (.lam (.sort 0) (.cn .zero)) (.var 0)))))) (.lam (.lam (.app (.cn .zero) (.sort 2)) (.lam (.cn .zero) (.cn .zero))) (.sort 0)))) := by decide
-- 107_beta_4
example : mapAt (imageFn [(.pi (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.var 0) (.cn .zero))) (.app (.lam (.sort 0) (.cn .zero)) (.var 0))), (.lam (.cn .nat) (.lam (.app (.cn .zero) (.var 0)) (.pi (.cn .zero) (.cn .zero)))), (.cn .nat), (.cn .nat)]) 0 (subst (.lam (.pi (.pi (.cn .zero) (.sort 2)) (.cn .nat)) (.pi (.lam (.var 4) (.cn .nat)) (.lam (.cn .nat) (.cn .nat)))) 0 (.lam (.cn .zero) (.sort 1))) = (.lam (.cn .zero) (.sort 1)) := by decide
example : subst (mapAt (imageFn [(.pi (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.var 0) (.cn .zero))) (.app (.lam (.sort 0) (.cn .zero)) (.var 0))), (.lam (.cn .nat) (.lam (.app (.cn .zero) (.var 0)) (.pi (.cn .zero) (.cn .zero)))), (.cn .nat), (.cn .nat)]) 0 (.lam (.pi (.pi (.cn .zero) (.sort 2)) (.cn .nat)) (.pi (.lam (.var 4) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))))) 0 (mapAt (imageFn [(.pi (.pi (.lam (.cn .zero) (.cn .zero)) (.pi (.var 0) (.cn .zero))) (.app (.lam (.sort 0) (.cn .zero)) (.var 0))), (.lam (.cn .nat) (.lam (.app (.cn .zero) (.var 0)) (.pi (.cn .zero) (.cn .zero)))), (.cn .nat), (.cn .nat)]) 1 (.lam (.cn .zero) (.sort 1))) = (.lam (.cn .zero) (.sort 1)) := by decide
-- 107_compose_5
example : mapAt (imageFn [(.var 1)]) 0 (mapAt (imageFn [(.sort 0)]) 0 (.lam (.lam (.cn .zero) (.pi (.app (.pi (.sort 1) (.sort 0)) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.sort 0))))) (.sort 2))) = (.lam (.lam (.cn .zero) (.pi (.app (.pi (.sort 1) (.sort 0)) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.sort 0))))) (.sort 2)) := by decide
example : mapAt (imageFn [(.sort 0)]) 0 (.lam (.lam (.cn .zero) (.pi (.app (.pi (.sort 1) (.sort 0)) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.sort 0))))) (.sort 2)) = (.lam (.lam (.cn .zero) (.pi (.app (.pi (.sort 1) (.sort 0)) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.sort 0))))) (.sort 2)) := by decide
-- 107_beta_5
example : mapAt (imageFn [(.sort 0)]) 0 (subst (.lam (.lam (.cn .zero) (.lam (.cn .nat) (.cn .zero))) (.app (.lam (.var 1) (.var 1)) (.cn .zero))) 0 (.pi (.app (.lam (.pi (.pi (.sort 1) (.cn .nat)) (.pi (.cn .zero) (.cn .zero))) (.var 0)) (.pi (.lam (.lam (.sort 2) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.app (.var 2) (.cn .nat))))) (.lam (.pi (.cn .zero) (.app (.var 0) (.lam (.sort 1) (.cn .nat)))) (.lam (.lam (.pi (.var 2) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.var 3))))) = (.pi (.app (.lam (.pi (.pi (.sort 1) (.cn .nat)) (.pi (.cn .zero) (.cn .zero))) (.var 0)) (.pi (.lam (.lam (.sort 2) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.app (.lam (.lam (.cn .zero) (.lam (.cn .nat) (.cn .zero))) (.app (.lam (.sort 0) (.var 1)) (.cn .zero))) (.cn .nat))))) (.lam (.pi (.cn .zero) (.app (.var 0) (.lam (.sort 1) (.cn .nat)))) (.lam (.lam (.pi (.lam (.lam (.cn .zero) (.lam (.cn .nat) (.cn .zero))) (.app (.lam (.sort 0) (.var 1)) (.cn .zero))) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.lam (.lam (.cn .zero) (.lam (.cn .nat) (.cn .zero))) (.app (.lam (.sort 0) (.var 1)) (.cn .zero)))))) := by decide
example : subst (mapAt (imageFn [(.sort 0)]) 0 (.lam (.lam (.cn .zero) (.lam (.cn .nat) (.cn .zero))) (.app (.lam (.var 1) (.var 1)) (.cn .zero)))) 0 (mapAt (imageFn [(.sort 0)]) 1 (.pi (.app (.lam (.pi (.pi (.sort 1) (.cn .nat)) (.pi (.cn .zero) (.cn .zero))) (.var 0)) (.pi (.lam (.lam (.sort 2) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.app (.var 2) (.cn .nat))))) (.lam (.pi (.cn .zero) (.app (.var 0) (.lam (.sort 1) (.cn .nat)))) (.lam (.lam (.pi (.var 2) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.var 3))))) = (.pi (.app (.lam (.pi (.pi (.sort 1) (.cn .nat)) (.pi (.cn .zero) (.cn .zero))) (.var 0)) (.pi (.lam (.lam (.sort 2) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.app (.lam (.lam (.cn .zero) (.lam (.cn .nat) (.cn .zero))) (.app (.lam (.sort 0) (.var 1)) (.cn .zero))) (.cn .nat))))) (.lam (.pi (.cn .zero) (.app (.var 0) (.lam (.sort 1) (.cn .nat)))) (.lam (.lam (.pi (.lam (.lam (.cn .zero) (.lam (.cn .nat) (.cn .zero))) (.app (.lam (.sort 0) (.var 1)) (.cn .zero))) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.lam (.lam (.cn .zero) (.lam (.cn .nat) (.cn .zero))) (.app (.lam (.sort 0) (.var 1)) (.cn .zero)))))) := by decide
-- 107_rename_5
example : mapAt (imageFn [(.var 2)]) 0 (mapAt (imageFn [(.var 0)]) 0 (.lam (.lam (.cn .zero) (.pi (.app (.pi (.sort 1) (.sort 0)) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.sort 0))))) (.sort 2))) = (.lam (.lam (.cn .zero) (.pi (.app (.pi (.sort 1) (.sort 0)) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.sort 0))))) (.sort 2)) := by decide
example : mapAt (imageFn [(.var 2)]) 0 (.lam (.lam (.cn .zero) (.pi (.app (.pi (.sort 1) (.sort 0)) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.sort 0))))) (.sort 2)) = (.lam (.lam (.cn .zero) (.pi (.app (.pi (.sort 1) (.sort 0)) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.sort 0))))) (.sort 2)) := by decide
example : ren (fun i => (([2] : List Nat)[i]?).getD i) (ren (fun i => (([0] : List Nat)[i]?).getD i) (.lam (.lam (.cn .zero) (.pi (.app (.pi (.sort 1) (.sort 0)) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.sort 0))))) (.sort 2))) = (.lam (.lam (.cn .zero) (.pi (.app (.pi (.sort 1) (.sort 0)) (.lam (.cn .zero) (.cn .zero))) (.pi (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.sort 0))))) (.sort 2)) := by decide
-- 108_compose_0
example : mapAt (imageFn [(.lam (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.lam (.sort 0) (.lam (.var 3) (.cn .zero)))), (.lam (.pi (.app (.cn .zero) (.var 3)) (.app (.cn .nat) (.var 4))) (.lam (.pi (.cn .zero) (.sort 1)) (.lam (.cn .zero) (.cn .nat)))), (.app (.lam (.app (.cn .nat) (.sort 1)) (.lam (.sort 0) (.var 4))) (.cn .zero))]) 0 (mapAt (imageFn [(.cn .zero), (.lam (.var 0) (.cn .zero))]) 0 (.app (.app (.pi (.lam (.app (.var 0) (.sort 0)) (.app (.cn .zero) (.cn .zero))) (.cn .zero)) (.var 1)) (.lam (.lam (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.pi (.cn .nat) (.cn .zero))))) = (.app (.app (.pi (.lam (.app (.cn .zero) (.sort 0)) (.app (.cn .zero) (.cn .zero))) (.cn .zero)) (.lam (.lam (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.lam (.sort 0) (.lam (.var 3) (.cn .zero)))) (.cn .zero))) (.lam (.lam (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.pi (.cn .nat) (.cn .zero)))) := by decide
example : mapAt (imageFn [(.cn .zero), (.lam (.lam (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.lam (.sort 0) (.lam (.var 3) (.cn .zero)))) (.cn .zero))]) 0 (.app (.app (.pi (.lam (.app (.var 0) (.sort 0)) (.app (.cn .zero) (.cn .zero))) (.cn .zero)) (.var 1)) (.lam (.lam (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.pi (.cn .nat) (.cn .zero)))) = (.app (.app (.pi (.lam (.app (.cn .zero) (.sort 0)) (.app (.cn .zero) (.cn .zero))) (.cn .zero)) (.lam (.lam (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .nat))) (.lam (.sort 0) (.lam (.var 3) (.cn .zero)))) (.cn .zero))) (.lam (.lam (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.pi (.cn .nat) (.cn .zero)))) := by decide
-- 108_beta_0
example : mapAt (imageFn [(.cn .zero), (.lam (.var 0) (.cn .zero))]) 0 (subst (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.var 1)) (.app (.cn .zero) (.sort 0)))) 0 (.app (.pi (.var 2) (.pi (.pi (.lam (.var 0) (.cn .zero)) (.lam (.var 3) (.cn .zero))) (.cn .zero))) (.cn .nat))) = (.app (.pi (.lam (.var 0) (.cn .zero)) (.pi (.pi (.lam (.var 0) (.cn .zero)) (.lam (.cn .zero) (.cn .zero))) (.cn .zero))) (.cn .nat)) := by decide
example : subst (mapAt (imageFn [(.cn .zero), (.lam (.var 0) (.cn .zero))]) 0 (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.var 1)) (.app (.cn .zero) (.sort 0))))) 0 (mapAt (imageFn [(.cn .zero), (.lam (.var 0) (.cn .zero))]) 1 (.app (.pi (.var 2) (.pi (.pi (.lam (.var 0) (.cn .zero)) (.lam (.var 3) (.cn .zero))) (.cn .zero))) (.cn .nat))) = (.app (.pi (.lam (.var 0) (.cn .zero)) (.pi (.pi (.lam (.var 0) (.cn .zero)) (.lam (.cn .zero) (.cn .zero))) (.cn .zero))) (.cn .nat)) := by decide
-- 108_rename_0
example : mapAt (imageFn [(.var 2), (.var 0), (.var 0)]) 0 (mapAt (imageFn [(.var 1), (.var 2)]) 0 (.app (.app (.pi (.lam (.app (.var 0) (.sort 0)) (.app (.cn .zero) (.cn .zero))) (.cn .zero)) (.var 1)) (.lam (.lam (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.pi (.cn .nat) (.cn .zero))))) = (.app (.app (.pi (.lam (.app (.var 0) (.sort 0)) (.app (.cn .zero) (.cn .zero))) (.cn .zero)) (.var 0)) (.lam (.lam (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.pi (.cn .nat) (.cn .zero)))) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.app (.app (.pi (.lam (.app (.var 0) (.sort 0)) (.app (.cn .zero) (.cn .zero))) (.cn .zero)) (.var 1)) (.lam (.lam (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.pi (.cn .nat) (.cn .zero)))) = (.app (.app (.pi (.lam (.app (.var 0) (.sort 0)) (.app (.cn .zero) (.cn .zero))) (.cn .zero)) (.var 0)) (.lam (.lam (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.pi (.cn .nat) (.cn .zero)))) := by decide
example : ren (fun i => (([2, 0, 0] : List Nat)[i]?).getD i) (ren (fun i => (([1, 2] : List Nat)[i]?).getD i) (.app (.app (.pi (.lam (.app (.var 0) (.sort 0)) (.app (.cn .zero) (.cn .zero))) (.cn .zero)) (.var 1)) (.lam (.lam (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.pi (.cn .nat) (.cn .zero))))) = (.app (.app (.pi (.lam (.app (.var 0) (.sort 0)) (.app (.cn .zero) (.cn .zero))) (.cn .zero)) (.var 0)) (.lam (.lam (.cn .nat) (.lam (.cn .zero) (.cn .zero))) (.pi (.cn .nat) (.cn .zero)))) := by decide
-- 108_compose_1
example : mapAt (imageFn [(.app (.lam (.lam (.cn .zero) (.sort 1)) (.pi (.cn .nat) (.cn .zero))) (.pi (.var 0) (.app (.cn .nat) (.var 0)))), (.cn .zero), (.pi (.app (.cn .zero) (.cn .nat)) (.pi (.lam (.cn .nat) (.var 2)) (.lam (.var 1) (.cn .nat))))]) 0 (mapAt (imageFn [(.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero))))]) 0 (.app (.pi (.var 0) (.lam (.cn .zero) (.cn .nat))) (.var 0))) = (.app (.pi (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .zero) (.cn .nat))) (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero))))) := by decide
example : mapAt (imageFn [(.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero))))]) 0 (.app (.pi (.var 0) (.lam (.cn .zero) (.cn .nat))) (.var 0)) = (.app (.pi (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .zero) (.cn .nat))) (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero))))) := by decide
-- 108_beta_1
example : mapAt (imageFn [(.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero))))]) 0 (subst (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.var 2))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 1))) 0 (.app (.app (.app (.lam (.lam (.var 1) (.cn .zero)) (.app (.sort 1) (.cn .zero))) (.pi (.cn .zero) (.lam (.sort 0) (.cn .zero)))) (.lam (.lam (.lam (.var 1) (.sort 1)) (.app (.var 1) (.cn .zero))) (.cn .nat))) (.app (.app (.lam (.lam (.sort 1) (.cn .nat)) (.var 2)) (.pi (.var 0) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .zero) (.app (.pi (.sort 2) (.cn .nat)) (.lam (.sort 2) (.var 1))))))) = (.app (.app (.app (.lam (.lam (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))) (.cn .zero)) (.app (.sort 1) (.cn .zero))) (.pi (.cn .zero) (.lam (.sort 0) (.cn .zero)))) (.lam (.lam (.lam (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))) (.sort 1)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 1))) (.cn .zero))) (.cn .nat))) (.app (.app (.lam (.lam (.sort 1) (.cn .nat)) (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 1))) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .zero) (.app (.pi (.sort 2) (.cn .nat)) (.lam (.sort 2) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 1)))))))) := by decide
example : subst (mapAt (imageFn [(.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero))))]) 0 (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.var 2))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 1)))) 0 (mapAt (imageFn [(.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero))))]) 1 (.app (.app (.app (.lam (.lam (.var 1) (.cn .zero)) (.app (.sort 1) (.cn .zero))) (.pi (.cn .zero) (.lam (.sort 0) (.cn .zero)))) (.lam (.lam (.lam (.var 1) (.sort 1)) (.app (.var 1) (.cn .zero))) (.cn .nat))) (.app (.app (.lam (.lam (.sort 1) (.cn .nat)) (.var 2)) (.pi (.var 0) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .zero) (.app (.pi (.sort 2) (.cn .nat)) (.lam (.sort 2) (.var 1))))))) = (.app (.app (.app (.lam (.lam (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))) (.cn .zero)) (.app (.sort 1) (.cn .zero))) (.pi (.cn .zero) (.lam (.sort 0) (.cn .zero)))) (.lam (.lam (.lam (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))) (.sort 1)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 1))) (.cn .zero))) (.cn .nat))) (.app (.app (.lam (.lam (.sort 1) (.cn .nat)) (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 1))) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .zero) (.app (.pi (.sort 2) (.cn .nat)) (.lam (.sort 2) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.pi (.app (.sort 2) (.sort 0)) (.lam (.lam (.cn .nat) (.sort 2)) (.lam (.cn .nat) (.cn .zero)))))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 1)))))))) := by decide
-- 108_rename_1
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0)]) 0 (mapAt (imageFn [(.var 1)]) 0 (.app (.pi (.var 0) (.lam (.cn .zero) (.cn .nat))) (.var 0))) = (.app (.pi (.var 0) (.lam (.cn .zero) (.cn .nat))) (.var 0)) := by decide
example : mapAt (imageFn [(.var 0)]) 0 (.app (.pi (.var 0) (.lam (.cn .zero) (.cn .nat))) (.var 0)) = (.app (.pi (.var 0) (.lam (.cn .zero) (.cn .nat))) (.var 0)) := by decide
example : ren (fun i => (([0, 0, 0] : List Nat)[i]?).getD i) (ren (fun i => (([1] : List Nat)[i]?).getD i) (.app (.pi (.var 0) (.lam (.cn .zero) (.cn .nat))) (.var 0))) = (.app (.pi (.var 0) (.lam (.cn .zero) (.cn .nat))) (.var 0)) := by decide
-- 108_compose_2
example : mapAt (imageFn [(.lam (.lam (.app (.var 0) (.cn .zero)) (.sort 0)) (.pi (.var 0) (.lam (.var 0) (.cn .nat))))]) 0 (mapAt (imageFn []) 0 (.pi (.lam (.app (.pi (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.app (.var 0) (.cn .zero)))) (.sort 0)) (.pi (.cn .nat) (.pi (.lam (.lam (.sort 0) (.sort 2)) (.lam (.sort 2) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 3) (.cn .nat))))))) = (.pi (.lam (.app (.pi (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.app (.var 0) (.cn .zero)))) (.sort 0)) (.pi (.cn .nat) (.pi (.lam (.lam (.sort 0) (.sort 2)) (.lam (.sort 2) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 3) (.cn .nat)))))) := by decide
example : mapAt (imageFn []) 0 (.pi (.lam (.app (.pi (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.app (.var 0) (.cn .zero)))) (.sort 0)) (.pi (.cn .nat) (.pi (.lam (.lam (.sort 0) (.sort 2)) (.lam (.sort 2) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 3) (.cn .nat)))))) = (.pi (.lam (.app (.pi (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.app (.var 0) (.cn .zero)))) (.sort 0)) (.pi (.cn .nat) (.pi (.lam (.lam (.sort 0) (.sort 2)) (.lam (.sort 2) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 3) (.cn .nat)))))) := by decide
-- 108_beta_2
example : mapAt (imageFn []) 0 (subst (.pi (.lam (.app (.cn .nat) (.sort 0)) (.app (.sort 2) (.var 0))) (.lam (.lam (.cn .zero) (.cn .nat)) (.pi (.cn .nat) (.cn .zero)))) 0 (.pi (.cn .nat) (.pi (.app (.pi (.lam (.sort 1) (.cn .zero)) (.pi (.var 1) (.var 3))) (.app (.app (.sort 0) (.sort 0)) (.cn .nat))) (.pi (.app (.app (.var 1) (.var 0)) (.pi (.var 2) (.sort 0))) (.app (.lam (.cn .nat) (.sort 1)) (.app (.cn .zero) (.cn .nat))))))) = (.pi (.cn .nat) (.pi (.app (.pi (.lam (.sort 1) (.cn .zero)) (.pi (.var 1) (.pi (.lam (.app (.cn .nat) (.sort 0)) (.app (.sort 2) (.var 0))) (.lam (.lam (.cn .zero) (.cn .nat)) (.pi (.cn .nat) (.cn .zero)))))) (.app (.app (.sort 0) (.sort 0)) (.cn .nat))) (.pi (.app (.app (.var 1) (.var 0)) (.pi (.pi (.lam (.app (.cn .nat) (.sort 0)) (.app (.sort 2) (.var 0))) (.lam (.lam (.cn .zero) (.cn .nat)) (.pi (.cn .nat) (.cn .zero)))) (.sort 0))) (.app (.lam (.cn .nat) (.sort 1)) (.app (.cn .zero) (.cn .nat)))))) := by decide
example : subst (mapAt (imageFn []) 0 (.pi (.lam (.app (.cn .nat) (.sort 0)) (.app (.sort 2) (.var 0))) (.lam (.lam (.cn .zero) (.cn .nat)) (.pi (.cn .nat) (.cn .zero))))) 0 (mapAt (imageFn []) 1 (.pi (.cn .nat) (.pi (.app (.pi (.lam (.sort 1) (.cn .zero)) (.pi (.var 1) (.var 3))) (.app (.app (.sort 0) (.sort 0)) (.cn .nat))) (.pi (.app (.app (.var 1) (.var 0)) (.pi (.var 2) (.sort 0))) (.app (.lam (.cn .nat) (.sort 1)) (.app (.cn .zero) (.cn .nat))))))) = (.pi (.cn .nat) (.pi (.app (.pi (.lam (.sort 1) (.cn .zero)) (.pi (.var 1) (.pi (.lam (.app (.cn .nat) (.sort 0)) (.app (.sort 2) (.var 0))) (.lam (.lam (.cn .zero) (.cn .nat)) (.pi (.cn .nat) (.cn .zero)))))) (.app (.app (.sort 0) (.sort 0)) (.cn .nat))) (.pi (.app (.app (.var 1) (.var 0)) (.pi (.pi (.lam (.app (.cn .nat) (.sort 0)) (.app (.sort 2) (.var 0))) (.lam (.lam (.cn .zero) (.cn .nat)) (.pi (.cn .nat) (.cn .zero)))) (.sort 0))) (.app (.lam (.cn .nat) (.sort 1)) (.app (.cn .zero) (.cn .nat)))))) := by decide
-- 108_rename_2
example : mapAt (imageFn [(.var 0)]) 0 (mapAt (imageFn []) 0 (.pi (.lam (.app (.pi (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.app (.var 0) (.cn .zero)))) (.sort 0)) (.pi (.cn .nat) (.pi (.lam (.lam (.sort 0) (.sort 2)) (.lam (.sort 2) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 3) (.cn .nat))))))) = (.pi (.lam (.app (.pi (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.app (.var 0) (.cn .zero)))) (.sort 0)) (.pi (.cn .nat) (.pi (.lam (.lam (.sort 0) (.sort 2)) (.lam (.sort 2) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 3) (.cn .nat)))))) := by decide
example : mapAt (imageFn []) 0 (.pi (.lam (.app (.pi (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.app (.var 0) (.cn .zero)))) (.sort 0)) (.pi (.cn .nat) (.pi (.lam (.lam (.sort 0) (.sort 2)) (.lam (.sort 2) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 3) (.cn .nat)))))) = (.pi (.lam (.app (.pi (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.app (.var 0) (.cn .zero)))) (.sort 0)) (.pi (.cn .nat) (.pi (.lam (.lam (.sort 0) (.sort 2)) (.lam (.sort 2) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 3) (.cn .nat)))))) := by decide
example : ren (fun i => (([0] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.pi (.lam (.app (.pi (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.app (.var 0) (.cn .zero)))) (.sort 0)) (.pi (.cn .nat) (.pi (.lam (.lam (.sort 0) (.sort 2)) (.lam (.sort 2) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 3) (.cn .nat))))))) = (.pi (.lam (.app (.pi (.cn .nat) (.sort 2)) (.lam (.cn .zero) (.app (.var 0) (.cn .zero)))) (.sort 0)) (.pi (.cn .nat) (.pi (.lam (.lam (.sort 0) (.sort 2)) (.lam (.sort 2) (.cn .nat))) (.lam (.app (.cn .nat) (.cn .zero)) (.app (.var 3) (.cn .nat)))))) := by decide
-- 108_compose_3
example : mapAt (imageFn [(.lam (.cn .nat) (.cn .nat))]) 0 (mapAt (imageFn []) 0 (.lam (.pi (.lam (.app (.lam (.cn .zero) (.sort 0)) (.sort 0)) (.lam (.cn .nat) (.pi (.sort 2) (.cn .zero)))) (.cn .nat)) (.pi (.lam (.lam (.pi (.var 0) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))) (.cn .nat)) (.lam (.pi (.lam (.var 0) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))) (.cn .nat))))) = (.lam (.pi (.lam (.app (.lam (.cn .zero) (.sort 0)) (.sort 0)) (.lam (.cn .nat) (.pi (.sort 2) (.cn .zero)))) (.cn .nat)) (.pi (.lam (.lam (.pi (.var 0) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))) (.cn .nat)) (.lam (.pi (.lam (.var 0) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))) (.cn .nat)))) := by decide
example : mapAt (imageFn []) 0 (.lam (.pi (.lam (.app (.lam (.cn .zero) (.sort 0)) (.sort 0)) (.lam (.cn .nat) (.pi (.sort 2) (.cn .zero)))) (.cn .nat)) (.pi (.lam (.lam (.pi (.var 0) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))) (.cn .nat)) (.lam (.pi (.lam (.var 0) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))) (.cn .nat)))) = (.lam (.pi (.lam (.app (.lam (.cn .zero) (.sort 0)) (.sort 0)) (.lam (.cn .nat) (.pi (.sort 2) (.cn .zero)))) (.cn .nat)) (.pi (.lam (.lam (.pi (.var 0) (.cn .zero)) (.pi (.cn .nat) (.cn .zero))) (.cn .nat)) (.lam (.pi (.lam (.var 0) (.cn .nat)) (.pi (.cn .zero) (.cn .nat))) (.cn .nat)))) := by decide
-- 108_beta_3
example : mapAt (imageFn []) 0 (subst (.app (.pi (.lam (.cn .nat) (.var 0)) (.sort 1)) (.lam (.lam (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 2)))) 0 (.lam (.lam (.app (.var 0) (.cn .nat)) (.sort 2)) (.pi (.app (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat)) (.lam (.lam (.cn .nat) (.sort 1)) (.cn .zero))) (.pi (.var 2) (.lam (.pi (.sort 0) (.var 3)) (.pi (.cn .nat) (.cn .zero))))))) = (.lam (.lam (.app (.app (.pi (.lam (.cn .nat) (.var 0)) (.sort 1)) (.lam (.lam (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 2)))) (.cn .nat)) (.sort 2)) (.pi (.app (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat)) (.lam (.lam (.cn .nat) (.sort 1)) (.cn .zero))) (.pi (.app (.pi (.lam (.cn .nat) (.var 0)) (.sort 1)) (.lam (.lam (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 2)))) (.lam (.pi (.sort 0) (.var 3)) (.pi (.cn .nat) (.cn .zero)))))) := by decide
example : subst (mapAt (imageFn []) 0 (.app (.pi (.lam (.cn .nat) (.var 0)) (.sort 1)) (.lam (.lam (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 2))))) 0 (mapAt (imageFn []) 1 (.lam (.lam (.app (.var 0) (.cn .nat)) (.sort 2)) (.pi (.app (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat)) (.lam (.lam (.cn .nat) (.sort 1)) (.cn .zero))) (.pi (.var 2) (.lam (.pi (.sort 0) (.var 3)) (.pi (.cn .nat) (.cn .zero))))))) = (.lam (.lam (.app (.app (.pi (.lam (.cn .nat) (.var 0)) (.sort 1)) (.lam (.lam (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 2)))) (.cn .nat)) (.sort 2)) (.pi (.app (.lam (.lam (.cn .zero) (.cn .nat)) (.cn .nat)) (.lam (.lam (.cn .nat) (.sort 1)) (.cn .zero))) (.pi (.app (.pi (.lam (.cn .nat) (.var 0)) (.sort 1)) (.lam (.lam (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 2)))) (.lam (.pi (.sort 0) (.var 3)) (.pi (.cn .nat) (.cn .zero)))))) := by decide
-- 108_compose_4
example : mapAt (imageFn [(.lam (.cn .zero) (.lam (.app (.cn .zero) (.cn .nat)) (.cn .nat))), (.pi (.lam (.sort 1) (.app (.sort 1) (.cn .nat))) (.pi (.app (.cn .nat) (.cn .zero)) (.cn .zero))), (.pi (.cn .zero) (.var 0)), (.lam (.cn .zero) (.var 1))]) 0 (mapAt (imageFn [(.lam (.lam (.lam (.var 2) (.sort 1)) (.cn .nat)) (.lam (.var 4) (.lam (.cn .nat) (.var 6)))), (.pi (.pi (.lam (.cn .nat) (.var 3)) (.var 0)) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .zero))), (.pi (.pi (.sort 2) (.cn .zero)) (.pi (.lam (.sort 1) (.cn .nat)) (.sort 1)))]) 0 (.lam (.cn .nat) (.var 2))) = (.lam (.cn .nat) (.pi (.pi (.lam (.cn .nat) (.pi (.cn .zero) (.var 0))) (.var 0)) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) := by decide
example : mapAt (imageFn [(.lam (.lam (.lam (.pi (.cn .zero) (.var 0)) (.sort 1)) (.cn .nat)) (.lam (.lam (.cn .zero) (.var 2)) (.lam (.cn .nat) (.lam (.cn .zero) (.var 4))))), (.pi (.pi (.lam (.cn .nat) (.pi (.cn .zero) (.var 0))) (.var 0)) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .zero))), (.pi (.pi (.sort 2) (.cn .zero)) (.pi (.lam (.sort 1) (.cn .nat)) (.sort 1)))]) 0 (.lam (.cn .nat) (.var 2)) = (.lam (.cn .nat) (.pi (.pi (.lam (.cn .nat) (.pi (.cn .zero) (.var 0))) (.var 0)) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) := by decide
-- 108_beta_4
example : mapAt (imageFn [(.lam (.lam (.lam (.var 2) (.sort 1)) (.cn .nat)) (.lam (.var 4) (.lam (.cn .nat) (.var 6)))), (.pi (.pi (.lam (.cn .nat) (.var 3)) (.var 0)) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .zero))), (.pi (.pi (.sort 2) (.cn .zero)) (.pi (.lam (.sort 1) (.cn .nat)) (.sort 1)))]) 0 (subst (.sort 1) 0 (.cn .nat)) = (.cn .nat) := by decide
example : subst (mapAt (imageFn [(.lam (.lam (.lam (.var 2) (.sort 1)) (.cn .nat)) (.lam (.var 4) (.lam (.cn .nat) (.var 6)))), (.pi (.pi (.lam (.cn .nat) (.var 3)) (.var 0)) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .zero))), (.pi (.pi (.sort 2) (.cn .zero)) (.pi (.lam (.sort 1) (.cn .nat)) (.sort 1)))]) 0 (.sort 1)) 0 (mapAt (imageFn [(.lam (.lam (.lam (.var 2) (.sort 1)) (.cn .nat)) (.lam (.var 4) (.lam (.cn .nat) (.var 6)))), (.pi (.pi (.lam (.cn .nat) (.var 3)) (.var 0)) (.app (.pi (.cn .nat) (.cn .nat)) (.cn .zero))), (.pi (.pi (.sort 2) (.cn .zero)) (.pi (.lam (.sort 1) (.cn .nat)) (.sort 1)))]) 1 (.cn .nat)) = (.cn .nat) := by decide
-- 108_rename_4
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0), (.var 0)]) 0 (mapAt (imageFn [(.var 2), (.var 1), (.var 1)]) 0 (.lam (.cn .nat) (.var 2))) = (.lam (.cn .nat) (.var 1)) := by decide
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0)]) 0 (.lam (.cn .nat) (.var 2)) = (.lam (.cn .nat) (.var 1)) := by decide
example : ren (fun i => (([0, 0, 0, 0] : List Nat)[i]?).getD i) (ren (fun i => (([2, 1, 1] : List Nat)[i]?).getD i) (.lam (.cn .nat) (.var 2))) = (.lam (.cn .nat) (.var 1)) := by decide
-- 108_compose_5
example : mapAt (imageFn [(.app (.pi (.app (.sort 2) (.sort 1)) (.lam (.sort 1) (.var 1))) (.lam (.lam (.var 1) (.sort 0)) (.pi (.var 2) (.cn .nat)))), (.pi (.app (.lam (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.var 1))) (.app (.sort 0) (.pi (.var 1) (.cn .zero)))), (.lam (.cn .nat) (.pi (.var 2) (.pi (.cn .nat) (.cn .zero)))), (.lam (.app (.pi (.sort 2) (.var 1)) (.app (.var 0) (.sort 1))) (.sort 2))]) 0 (mapAt (imageFn []) 0 (.lam (.pi (.pi (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.var 0) (.var 0))) (.pi (.app (.sort 1) (.sort 2)) (.var 1))) (.lam (.pi (.var 0) (.sort 2)) (.lam (.app (.sort 1) (.cn .nat)) (.pi (.sort 0) (.cn .zero))))) (.pi (.app (.pi (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.var 0) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 0)) (.lam (.cn .zero) (.sort 1))))))) = (.lam (.pi (.pi (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.var 0) (.var 0))) (.pi (.app (.sort 1) (.sort 2)) (.var 1))) (.lam (.pi (.var 0) (.sort 2)) (.lam (.app (.sort 1) (.cn .nat)) (.pi (.sort 0) (.cn .zero))))) (.pi (.app (.pi (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.var 0) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 0)) (.lam (.cn .zero) (.sort 1)))))) := by decide
example : mapAt (imageFn []) 0 (.lam (.pi (.pi (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.var 0) (.var 0))) (.pi (.app (.sort 1) (.sort 2)) (.var 1))) (.lam (.pi (.var 0) (.sort 2)) (.lam (.app (.sort 1) (.cn .nat)) (.pi (.sort 0) (.cn .zero))))) (.pi (.app (.pi (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.var 0) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 0)) (.lam (.cn .zero) (.sort 1)))))) = (.lam (.pi (.pi (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.var 0) (.var 0))) (.pi (.app (.sort 1) (.sort 2)) (.var 1))) (.lam (.pi (.var 0) (.sort 2)) (.lam (.app (.sort 1) (.cn .nat)) (.pi (.sort 0) (.cn .zero))))) (.pi (.app (.pi (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.var 0) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 0)) (.lam (.cn .zero) (.sort 1)))))) := by decide
-- 108_beta_5
example : mapAt (imageFn []) 0 (subst (.sort 0) 0 (.sort 1)) = (.sort 1) := by decide
example : subst (mapAt (imageFn []) 0 (.sort 0)) 0 (mapAt (imageFn []) 1 (.sort 1)) = (.sort 1) := by decide
-- 108_rename_5
example : mapAt (imageFn [(.var 0), (.var 1), (.var 1), (.var 0)]) 0 (mapAt (imageFn []) 0 (.lam (.pi (.pi (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.var 0) (.var 0))) (.pi (.app (.sort 1) (.sort 2)) (.var 1))) (.lam (.pi (.var 0) (.sort 2)) (.lam (.app (.sort 1) (.cn .nat)) (.pi (.sort 0) (.cn .zero))))) (.pi (.app (.pi (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.var 0) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 0)) (.lam (.cn .zero) (.sort 1))))))) = (.lam (.pi (.pi (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.var 0) (.var 0))) (.pi (.app (.sort 1) (.sort 2)) (.var 1))) (.lam (.pi (.var 0) (.sort 2)) (.lam (.app (.sort 1) (.cn .nat)) (.pi (.sort 0) (.cn .zero))))) (.pi (.app (.pi (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.var 0) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 0)) (.lam (.cn .zero) (.sort 1)))))) := by decide
example : mapAt (imageFn []) 0 (.lam (.pi (.pi (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.var 0) (.var 0))) (.pi (.app (.sort 1) (.sort 2)) (.var 1))) (.lam (.pi (.var 0) (.sort 2)) (.lam (.app (.sort 1) (.cn .nat)) (.pi (.sort 0) (.cn .zero))))) (.pi (.app (.pi (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.var 0) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 0)) (.lam (.cn .zero) (.sort 1)))))) = (.lam (.pi (.pi (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.var 0) (.var 0))) (.pi (.app (.sort 1) (.sort 2)) (.var 1))) (.lam (.pi (.var 0) (.sort 2)) (.lam (.app (.sort 1) (.cn .nat)) (.pi (.sort 0) (.cn .zero))))) (.pi (.app (.pi (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.var 0) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 0)) (.lam (.cn .zero) (.sort 1)))))) := by decide
example : ren (fun i => (([0, 1, 1, 0] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.lam (.pi (.pi (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.var 0) (.var 0))) (.pi (.app (.sort 1) (.sort 2)) (.var 1))) (.lam (.pi (.var 0) (.sort 2)) (.lam (.app (.sort 1) (.cn .nat)) (.pi (.sort 0) (.cn .zero))))) (.pi (.app (.pi (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.var 0) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 0)) (.lam (.cn .zero) (.sort 1))))))) = (.lam (.pi (.pi (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.var 0) (.var 0))) (.pi (.app (.sort 1) (.sort 2)) (.var 1))) (.lam (.pi (.var 0) (.sort 2)) (.lam (.app (.sort 1) (.cn .nat)) (.pi (.sort 0) (.cn .zero))))) (.pi (.app (.pi (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.var 0) (.cn .zero))) (.lam (.app (.cn .nat) (.sort 0)) (.lam (.cn .zero) (.sort 1)))))) := by decide
-- 109_compose_0
example : mapAt (imageFn [(.pi (.app (.lam (.sort 1) (.sort 1)) (.cn .zero)) (.lam (.lam (.var 0) (.sort 0)) (.lam (.cn .zero) (.var 1)))), (.pi (.app (.sort 1) (.lam (.cn .nat) (.var 0))) (.pi (.pi (.sort 0) (.sort 2)) (.lam (.cn .nat) (.cn .nat)))), (.app (.app (.lam (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .nat)))), (.app (.cn .nat) (.app (.cn .nat) (.pi (.sort 0) (.cn .zero))))]) 0 (mapAt (imageFn [(.lam (.var 2) (.pi (.app (.sort 1) (.cn .nat)) (.sort 2)))]) 0 (.pi (.lam (.lam (.pi (.app (.cn .nat) (.sort 0)) (.cn .zero)) (.lam (.pi (.var 1) (.var 2)) (.pi (.cn .nat) (.var 0)))) (.app (.pi (.cn .nat) (.lam (.var 1) (.cn .zero))) (.app (.lam (.var 0) (.sort 1)) (.app (.sort 2) (.var 0))))) (.app (.pi (.lam (.var 0) (.cn .zero)) (.lam (.lam (.cn .zero) (.cn .nat)) (.pi (.sort 1) (.cn .nat)))) (.pi (.pi (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.sort 1))) (.sort 1))))) = (.pi (.lam (.lam (.pi (.app (.cn .nat) (.sort 0)) (.cn .zero)) (.lam (.pi (.lam (.app (.app (.lam (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .nat)))) (.pi (.app (.sort 1) (.cn .nat)) (.sort 2))) (.lam (.app (.app (.lam (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .nat)))) (.pi (.app (.sort 1) (.cn .nat)) (.sort 2)))) (.pi (.cn .nat) (.var 0)))) (.app (.pi (.cn .nat) (.lam (.var 1) (.cn .zero))) (.app (.lam (.var 0) (.sort 1)) (.app (.sort 2) (.var 0))))) (.app (.pi (.lam (.var 0) (.cn .zero)) (.lam (.lam (.cn .zero) (.cn .nat)) (.pi (.sort 1) (.cn .nat)))) (.pi (.pi (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.sort 1))) (.sort 1)))) := by decide
example : mapAt (imageFn [(.lam (.app (.app (.lam (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .nat)))) (.pi (.app (.sort 1) (.cn .nat)) (.sort 2)))]) 0 (.pi (.lam (.lam (.pi (.app (.cn .nat) (.sort 0)) (.cn .zero)) (.lam (.pi (.var 1) (.var 2)) (.pi (.cn .nat) (.var 0)))) (.app (.pi (.cn .nat) (.lam (.var 1) (.cn .zero))) (.app (.lam (.var 0) (.sort 1)) (.app (.sort 2) (.var 0))))) (.app (.pi (.lam (.var 0) (.cn .zero)) (.lam (.lam (.cn .zero) (.cn .nat)) (.pi (.sort 1) (.cn .nat)))) (.pi (.pi (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.sort 1))) (.sort 1)))) = (.pi (.lam (.lam (.pi (.app (.cn .nat) (.sort 0)) (.cn .zero)) (.lam (.pi (.lam (.app (.app (.lam (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .nat)))) (.pi (.app (.sort 1) (.cn .nat)) (.sort 2))) (.lam (.app (.app (.lam (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.cn .nat)))) (.pi (.app (.sort 1) (.cn .nat)) (.sort 2)))) (.pi (.cn .nat) (.var 0)))) (.app (.pi (.cn .nat) (.lam (.var 1) (.cn .zero))) (.app (.lam (.var 0) (.sort 1)) (.app (.sort 2) (.var 0))))) (.app (.pi (.lam (.var 0) (.cn .zero)) (.lam (.lam (.cn .zero) (.cn .nat)) (.pi (.sort 1) (.cn .nat)))) (.pi (.pi (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.sort 1))) (.sort 1)))) := by decide
-- 109_beta_0
example : mapAt (imageFn [(.lam (.var 2) (.pi (.app (.sort 1) (.cn .nat)) (.sort 2)))]) 0 (subst (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.sort 1))) (.lam (.pi (.cn .nat) (.var 2)) (.pi (.cn .zero) (.sort 1)))) 0 (.var 1)) = (.lam (.var 2) (.pi (.app (.sort 1) (.cn .nat)) (.sort 2))) := by decide
example : subst (mapAt (imageFn [(.lam (.var 2) (.pi (.app (.sort 1) (.cn .nat)) (.sort 2)))]) 0 (.lam (.lam (.app (.cn .zero) (.cn .nat)) (.app (.cn .nat) (.sort 1))) (.lam (.pi (.cn .nat) (.var 2)) (.pi (.cn .zero) (.sort 1))))) 0 (mapAt (imageFn [(.lam (.var 2) (.pi (.app (.sort 1) (.cn .nat)) (.sort 2)))]) 1 (.var 1)) = (.lam (.var 2) (.pi (.app (.sort 1) (.cn .nat)) (.sort 2))) := by decide
-- 109_compose_1
example : mapAt (imageFn [(.sort 0)]) 0 (mapAt (imageFn [(.pi (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 2) (.cn .nat))) (.app (.app (.sort 1) (.var 0)) (.lam (.sort 2) (.sort 2)))), (.var 0), (.app (.pi (.cn .nat) (.sort 2)) (.app (.app (.sort 1) (.cn .zero)) (.var 0)))]) 0 (.sort 2)) = (.sort 2) := by decide
example : mapAt (imageFn [(.pi (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 2) (.cn .nat))) (.app (.app (.sort 1) (.var 0)) (.lam (.sort 2) (.sort 2)))), (.sort 0), (.app (.pi (.cn .nat) (.sort 2)) (.app (.app (.sort 1) (.cn .zero)) (.sort 0)))]) 0 (.sort 2) = (.sort 2) := by decide
-- 109_beta_1
example : mapAt (imageFn [(.pi (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 2) (.cn .nat))) (.app (.app (.sort 1) (.var 0)) (.lam (.sort 2) (.sort 2)))), (.var 0), (.app (.pi (.cn .nat) (.sort 2)) (.app (.app (.sort 1) (.cn .zero)) (.var 0)))]) 0 (subst (.cn .zero) 0 (.lam (.cn .nat) (.lam (.lam (.sort 0) (.cn .zero)) (.lam (.app (.app (.sort 0) (.cn .nat)) (.pi (.cn .nat) (.var 0))) (.pi (.pi (.cn .nat) (.var 2)) (.app (.sort 1) (.var 3))))))) = (.lam (.cn .nat) (.lam (.lam (.sort 0) (.cn .zero)) (.lam (.app (.app (.sort 0) (.cn .nat)) (.pi (.cn .nat) (.var 0))) (.pi (.pi (.cn .nat) (.var 2)) (.app (.sort 1) (.var 3)))))) := by decide
example : subst (mapAt (imageFn [(.pi (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 2) (.cn .nat))) (.app (.app (.sort 1) (.var 0)) (.lam (.sort 2) (.sort 2)))), (.var 0), (.app (.pi (.cn .nat) (.sort 2)) (.app (.app (.sort 1) (.cn .zero)) (.var 0)))]) 0 (.cn .zero)) 0 (mapAt (imageFn [(.pi (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.sort 2) (.cn .nat))) (.app (.app (.sort 1) (.var 0)) (.lam (.sort 2) (.sort 2)))), (.var 0), (.app (.pi (.cn .nat) (.sort 2)) (.app (.app (.sort 1) (.cn .zero)) (.var 0)))]) 1 (.lam (.cn .nat) (.lam (.lam (.sort 0) (.cn .zero)) (.lam (.app (.app (.sort 0) (.cn .nat)) (.pi (.cn .nat) (.var 0))) (.pi (.pi (.cn .nat) (.var 2)) (.app (.sort 1) (.var 3))))))) = (.lam (.cn .nat) (.lam (.lam (.sort 0) (.cn .zero)) (.lam (.app (.app (.sort 0) (.cn .nat)) (.pi (.cn .nat) (.var 0))) (.pi (.pi (.cn .nat) (.var 2)) (.app (.sort 1) (.var 3)))))) := by decide
-- 109_rename_1
example : mapAt (imageFn [(.var 1)]) 0 (mapAt (imageFn [(.var 0), (.var 0), (.var 0)]) 0 (.sort 2)) = (.sort 2) := by decide
example : mapAt (imageFn [(.var 1), (.var 1), (.var 1)]) 0 (.sort 2) = (.sort 2) := by decide
example : ren (fun i => (([1] : List Nat)[i]?).getD i) (ren (fun i => (([0, 0, 0] : List Nat)[i]?).getD i) (.sort 2)) = (.sort 2) := by decide
-- 109_compose_2
example : mapAt (imageFn [(.pi (.app (.app (.cn .nat) (.var 0)) (.cn .nat)) (.cn .nat)), (.var 0), (.sort 2)]) 0 (mapAt (imageFn []) 0 (.pi (.app (.sort 1) (.cn .zero)) (.app (.lam (.pi (.lam (.cn .nat) (.var 1)) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.pi (.cn .zero) (.pi (.lam (.var 1) (.sort 2)) (.var 0)))))) = (.pi (.app (.sort 1) (.cn .zero)) (.app (.lam (.pi (.lam (.cn .nat) (.var 1)) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.pi (.cn .zero) (.pi (.lam (.var 1) (.sort 2)) (.var 0))))) := by decide
example : mapAt (imageFn []) 0 (.pi (.app (.sort 1) (.cn .zero)) (.app (.lam (.pi (.lam (.cn .nat) (.var 1)) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.pi (.cn .zero) (.pi (.lam (.var 1) (.sort 2)) (.var 0))))) = (.pi (.app (.sort 1) (.cn .zero)) (.app (.lam (.pi (.lam (.cn .nat) (.var 1)) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.pi (.cn .zero) (.pi (.lam (.var 1) (.sort 2)) (.var 0))))) := by decide
-- 109_beta_2
example : mapAt (imageFn []) 0 (subst (.pi (.app (.app (.cn .zero) (.cn .nat)) (.cn .zero)) (.cn .zero)) 0 (.lam (.lam (.cn .zero) (.pi (.pi (.app (.sort 0) (.var 0)) (.lam (.sort 0) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1))))) (.lam (.pi (.app (.cn .nat) (.app (.var 0) (.cn .nat))) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.sort 2) (.sort 0)))) (.sort 2)))) = (.lam (.lam (.cn .zero) (.pi (.pi (.app (.sort 0) (.var 0)) (.lam (.sort 0) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1))))) (.lam (.pi (.app (.cn .nat) (.app (.var 0) (.cn .nat))) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.sort 2) (.sort 0)))) (.sort 2))) := by decide
example : subst (mapAt (imageFn []) 0 (.pi (.app (.app (.cn .zero) (.cn .nat)) (.cn .zero)) (.cn .zero))) 0 (mapAt (imageFn []) 1 (.lam (.lam (.cn .zero) (.pi (.pi (.app (.sort 0) (.var 0)) (.lam (.sort 0) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1))))) (.lam (.pi (.app (.cn .nat) (.app (.var 0) (.cn .nat))) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.sort 2) (.sort 0)))) (.sort 2)))) = (.lam (.lam (.cn .zero) (.pi (.pi (.app (.sort 0) (.var 0)) (.lam (.sort 0) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1))))) (.lam (.pi (.app (.cn .nat) (.app (.var 0) (.cn .nat))) (.pi (.lam (.sort 0) (.cn .nat)) (.app (.sort 2) (.sort 0)))) (.sort 2))) := by decide
-- 109_rename_2
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0)]) 0 (mapAt (imageFn []) 0 (.pi (.app (.sort 1) (.cn .zero)) (.app (.lam (.pi (.lam (.cn .nat) (.var 1)) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.pi (.cn .zero) (.pi (.lam (.var 1) (.sort 2)) (.var 0)))))) = (.pi (.app (.sort 1) (.cn .zero)) (.app (.lam (.pi (.lam (.cn .nat) (.var 1)) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.pi (.cn .zero) (.pi (.lam (.var 1) (.sort 2)) (.var 0))))) := by decide
example : mapAt (imageFn []) 0 (.pi (.app (.sort 1) (.cn .zero)) (.app (.lam (.pi (.lam (.cn .nat) (.var 1)) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.pi (.cn .zero) (.pi (.lam (.var 1) (.sort 2)) (.var 0))))) = (.pi (.app (.sort 1) (.cn .zero)) (.app (.lam (.pi (.lam (.cn .nat) (.var 1)) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.pi (.cn .zero) (.pi (.lam (.var 1) (.sort 2)) (.var 0))))) := by decide
example : ren (fun i => (([0, 0, 0] : List Nat)[i]?).getD i) (ren (fun i => (([] : List Nat)[i]?).getD i) (.pi (.app (.sort 1) (.cn .zero)) (.app (.lam (.pi (.lam (.cn .nat) (.var 1)) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.pi (.cn .zero) (.pi (.lam (.var 1) (.sort 2)) (.var 0)))))) = (.pi (.app (.sort 1) (.cn .zero)) (.app (.lam (.pi (.lam (.cn .nat) (.var 1)) (.cn .zero)) (.app (.cn .zero) (.var 0))) (.pi (.cn .zero) (.pi (.lam (.var 1) (.sort 2)) (.var 0))))) := by decide
-- 109_compose_3
example : mapAt (imageFn [(.cn .zero), (.cn .zero)]) 0 (mapAt (imageFn [(.lam (.sort 1) (.app (.lam (.sort 2) (.var 3)) (.cn .nat)))]) 0 (.cn .nat)) = (.cn .nat) := by decide
example : mapAt (imageFn [(.lam (.sort 1) (.app (.lam (.sort 2) (.cn .zero)) (.cn .nat)))]) 0 (.cn .nat) = (.cn .nat) := by decide
-- 109_beta_3
example : mapAt (imageFn [(.lam (.sort 1) (.app (.lam (.sort 2) (.var 3)) (.cn .nat)))]) 0 (subst (.lam (.var 0) (.pi (.app (.cn .zero) (.var 0)) (.app (.cn .nat) (.cn .zero)))) 0 (.app (.lam (.pi (.lam (.app (.var 1) (.var 0)) (.pi (.cn .nat) (.sort 0))) (.lam (.app (.var 1) (.cn .zero)) (.lam (.sort 1) (.sort 2)))) (.lam (.app (.app (.var 1) (.cn .zero)) (.app (.var 2) (.cn .zero))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 2)))) (.var 0))) = (.app (.lam (.pi (.lam (.app (.lam (.sort 1) (.app (.lam (.sort 2) (.var 3)) (.cn .nat))) (.lam (.lam (.sort 1) (.app (.lam (.sort 2) (.var 3)) (.cn .nat))) (.pi (.app (.cn .zero) (.var 0)) (.app (.cn .nat) (.cn .zero))))) (.pi (.cn .nat) (.sort 0))) (.lam (.app (.lam (.lam (.sort 1) (.app (.lam (.sort 2) (.var 4)) (.cn .nat))) (.pi (.app (.cn .zero) (.var 0)) (.app (.cn .nat) (.cn .zero)))) (.cn .zero)) (.lam (.sort 1) (.sort 2)))) (.lam (.app (.app (.lam (.lam (.sort 1) (.app (.lam (.sort 2) (.var 4)) (.cn .nat))) (.pi (.app (.cn .zero) (.var 0)) (.app (.cn .nat) (.cn .zero)))) (.cn .zero)) (.app (.lam (.sort 1) (.app (.lam (.sort 2) (.var 4)) (.cn .nat))) (.cn .zero))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 2)))) (.lam (.lam (.sort 1) (.app (.lam (.sort 2) (.var 3)) (.cn .nat))) (.pi (.app (.cn .zero) (.var 0)) (.app (.cn .nat) (.cn .zero))))) := by decide
example : subst (mapAt (imageFn [(.lam (.sort 1) (.app (.lam (.sort 2) (.var 3)) (.cn .nat)))]) 0 (.lam (.var 0) (.pi (.app (.cn .zero) (.var 0)) (.app (.cn .nat) (.cn .zero))))) 0 (mapAt (imageFn [(.lam (.sort 1) (.app (.lam (.sort 2) (.var 3)) (.cn .nat)))]) 1 (.app (.lam (.pi (.lam (.app (.var 1) (.var 0)) (.pi (.cn .nat) (.sort 0))) (.lam (.app (.var 1) (.cn .zero)) (.lam (.sort 1) (.sort 2)))) (.lam (.app (.app (.var 1) (.cn .zero)) (.app (.var 2) (.cn .zero))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 2)))) (.var 0))) = (.app (.lam (.pi (.lam (.app (.lam (.sort 1) (.app (.lam (.sort 2) (.var 3)) (.cn .nat))) (.lam (.lam (.sort 1) (.app (.lam (.sort 2) (.var 3)) (.cn .nat))) (.pi (.app (.cn .zero) (.var 0)) (.app (.cn .nat) (.cn .zero))))) (.pi (.cn .nat) (.sort 0))) (.lam (.app (.lam (.lam (.sort 1) (.app (.lam (.sort 2) (.var 4)) (.cn .nat))) (.pi (.app (.cn .zero) (.var 0)) (.app (.cn .nat) (.cn .zero)))) (.cn .zero)) (.lam (.sort 1) (.sort 2)))) (.lam (.app (.app (.lam (.lam (.sort 1) (.app (.lam (.sort 2) (.var 4)) (.cn .nat))) (.pi (.app (.cn .zero) (.var 0)) (.app (.cn .nat) (.cn .zero)))) (.cn .zero)) (.app (.lam (.sort 1) (.app (.lam (.sort 2) (.var 4)) (.cn .nat))) (.cn .zero))) (.app (.lam (.cn .zero) (.cn .zero)) (.sort 2)))) (.lam (.lam (.sort 1) (.app (.lam (.sort 2) (.var 3)) (.cn .nat))) (.pi (.app (.cn .zero) (.var 0)) (.app (.cn .nat) (.cn .zero))))) := by decide
-- 109_compose_4
example : mapAt (imageFn [(.lam (.cn .nat) (.cn .zero)), (.cn .nat), (.app (.lam (.app (.sort 2) (.var 0)) (.lam (.cn .nat) (.var 0))) (.pi (.cn .zero) (.lam (.cn .zero) (.var 2)))), (.cn .zero)]) 0 (mapAt (imageFn [(.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.cn .nat)) (.sort 2)), (.app (.lam (.lam (.var 2) (.cn .zero)) (.app (.sort 2) (.sort 0))) (.var 0))]) 0 (.pi (.lam (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.sort 1))) (.app (.app (.sort 2) (.sort 0)) (.app (.cn .nat) (.cn .nat)))) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.cn .zero)) (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.app (.pi (.lam (.cn .nat) (.var 1)) (.lam (.lam (.cn .zero) (.var 4)) (.pi (.sort 2) (.sort 0)))) (.sort 1)))) = (.pi (.lam (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.sort 1))) (.app (.app (.sort 2) (.sort 0)) (.app (.cn .nat) (.cn .nat)))) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.cn .zero)) (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.app (.pi (.lam (.cn .nat) (.var 1)) (.lam (.lam (.cn .zero) (.app (.lam (.lam (.app (.lam (.app (.sort 2) (.var 3)) (.lam (.cn .nat) (.var 0))) (.pi (.cn .zero) (.lam (.cn .zero) (.var 5)))) (.cn .zero)) (.app (.sort 2) (.sort 0))) (.lam (.cn .nat) (.cn .zero)))) (.pi (.sort 2) (.sort 0)))) (.sort 1))) := by decide
example : mapAt (imageFn [(.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.cn .nat)) (.sort 2)), (.app (.lam (.lam (.app (.lam (.app (.sort 2) (.var 0)) (.lam (.cn .nat) (.var 0))) (.pi (.cn .zero) (.lam (.cn .zero) (.var 2)))) (.cn .zero)) (.app (.sort 2) (.sort 0))) (.lam (.cn .nat) (.cn .zero)))]) 0 (.pi (.lam (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.sort 1))) (.app (.app (.sort 2) (.sort 0)) (.app (.cn .nat) (.cn .nat)))) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.cn .zero)) (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.app (.pi (.lam (.cn .nat) (.var 1)) (.lam (.lam (.cn .zero) (.var 4)) (.pi (.sort 2) (.sort 0)))) (.sort 1))) = (.pi (.lam (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.sort 1))) (.app (.app (.sort 2) (.sort 0)) (.app (.cn .nat) (.cn .nat)))) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.cn .zero)) (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.app (.pi (.lam (.cn .nat) (.var 1)) (.lam (.lam (.cn .zero) (.app (.lam (.lam (.app (.lam (.app (.sort 2) (.var 3)) (.lam (.cn .nat) (.var 0))) (.pi (.cn .zero) (.lam (.cn .zero) (.var 5)))) (.cn .zero)) (.app (.sort 2) (.sort 0))) (.lam (.cn .nat) (.cn .zero)))) (.pi (.sort 2) (.sort 0)))) (.sort 1))) := by decide
-- 109_beta_4
example : mapAt (imageFn [(.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.cn .nat)) (.sort 2)), (.app (.lam (.lam (.var 2) (.cn .zero)) (.app (.sort 2) (.sort 0))) (.var 0))]) 0 (subst (.lam (.cn .nat) (.cn .zero)) 0 (.pi (.pi (.app (.cn .nat) (.lam (.app (.var 1) (.var 0)) (.lam (.cn .nat) (.cn .nat)))) (.lam (.var 0) (.sort 1))) (.lam (.app (.lam (.lam (.var 2) (.cn .zero)) (.cn .nat)) (.cn .nat)) (.app (.pi (.cn .nat) (.var 0)) (.sort 2))))) = (.pi (.pi (.app (.cn .nat) (.lam (.app (.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.cn .nat)) (.sort 2)) (.lam (.cn .nat) (.cn .zero))) (.lam (.cn .nat) (.cn .nat)))) (.lam (.var 0) (.sort 1))) (.lam (.app (.lam (.lam (.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.cn .nat)) (.sort 2)) (.cn .zero)) (.cn .nat)) (.cn .nat)) (.app (.pi (.cn .nat) (.var 0)) (.sort 2)))) := by decide
example : subst (mapAt (imageFn [(.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.cn .nat)) (.sort 2)), (.app (.lam (.lam (.var 2) (.cn .zero)) (.app (.sort 2) (.sort 0))) (.var 0))]) 0 (.lam (.cn .nat) (.cn .zero))) 0 (mapAt (imageFn [(.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.cn .nat)) (.sort 2)), (.app (.lam (.lam (.var 2) (.cn .zero)) (.app (.sort 2) (.sort 0))) (.var 0))]) 1 (.pi (.pi (.app (.cn .nat) (.lam (.app (.var 1) (.var 0)) (.lam (.cn .nat) (.cn .nat)))) (.lam (.var 0) (.sort 1))) (.lam (.app (.lam (.lam (.var 2) (.cn .zero)) (.cn .nat)) (.cn .nat)) (.app (.pi (.cn .nat) (.var 0)) (.sort 2))))) = (.pi (.pi (.app (.cn .nat) (.lam (.app (.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.cn .nat)) (.sort 2)) (.lam (.cn .nat) (.cn .zero))) (.lam (.cn .nat) (.cn .nat)))) (.lam (.var 0) (.sort 1))) (.lam (.app (.lam (.lam (.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.cn .nat)) (.sort 2)) (.cn .zero)) (.cn .nat)) (.cn .nat)) (.app (.pi (.cn .nat) (.var 0)) (.sort 2)))) := by decide
-- 109_rename_4
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0), (.var 0)]) 0 (mapAt (imageFn [(.var 2), (.var 3)]) 0 (.pi (.lam (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.sort 1))) (.app (.app (.sort 2) (.sort 0)) (.app (.cn .nat) (.cn .nat)))) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.cn .zero)) (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.app (.pi (.lam (.cn .nat) (.var 1)) (.lam (.lam (.cn .zero) (.var 4)) (.pi (.sort 2) (.sort 0)))) (.sort 1)))) = (.pi (.lam (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.sort 1))) (.app (.app (.sort 2) (.sort 0)) (.app (.cn .nat) (.cn .nat)))) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.cn .zero)) (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.app (.pi (.lam (.cn .nat) (.var 1)) (.lam (.lam (.cn .zero) (.var 3)) (.pi (.sort 2) (.sort 0)))) (.sort 1))) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.lam (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.sort 1))) (.app (.app (.sort 2) (.sort 0)) (.app (.cn .nat) (.cn .nat)))) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.cn .zero)) (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.app (.pi (.lam (.cn .nat) (.var 1)) (.lam (.lam (.cn .zero) (.var 4)) (.pi (.sort 2) (.sort 0)))) (.sort 1))) = (.pi (.lam (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.sort 1))) (.app (.app (.sort 2) (.sort 0)) (.app (.cn .nat) (.cn .nat)))) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.cn .zero)) (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.app (.pi (.lam (.cn .nat) (.var 1)) (.lam (.lam (.cn .zero) (.var 3)) (.pi (.sort 2) (.sort 0)))) (.sort 1))) := by decide
example : ren (fun i => (([0, 0, 0, 0] : List Nat)[i]?).getD i) (ren (fun i => (([2, 3] : List Nat)[i]?).getD i) (.pi (.lam (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.sort 1))) (.app (.app (.sort 2) (.sort 0)) (.app (.cn .nat) (.cn .nat)))) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.cn .zero)) (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.app (.pi (.lam (.cn .nat) (.var 1)) (.lam (.lam (.cn .zero) (.var 4)) (.pi (.sort 2) (.sort 0)))) (.sort 1)))) = (.pi (.lam (.pi (.pi (.lam (.cn .nat) (.cn .nat)) (.app (.cn .nat) (.sort 1))) (.app (.app (.sort 2) (.sort 0)) (.app (.cn .nat) (.cn .nat)))) (.app (.app (.lam (.cn .zero) (.cn .nat)) (.cn .zero)) (.lam (.lam (.cn .nat) (.cn .nat)) (.lam (.sort 1) (.sort 0))))) (.app (.pi (.lam (.cn .nat) (.var 1)) (.lam (.lam (.cn .zero) (.var 3)) (.pi (.sort 2) (.sort 0)))) (.sort 1))) := by decide
-- 109_compose_5
example : mapAt (imageFn [(.lam (.app (.app (.sort 0) (.sort 2)) (.pi (.cn .nat) (.var 1))) (.pi (.app (.sort 1) (.sort 0)) (.app (.var 2) (.cn .zero)))), (.lam (.pi (.lam (.var 0) (.cn .zero)) (.var 1)) (.sort 2)), (.pi (.pi (.sort 0) (.app (.cn .nat) (.cn .zero))) (.var 1)), (.cn .zero)]) 0 (mapAt (imageFn [(.var 2), (.var 3)]) 0 (.pi (.app (.cn .zero) (.app (.lam (.pi (.sort 2) (.sort 2)) (.app (.cn .nat) (.cn .nat))) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 0) (.cn .zero))))) (.app (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 0)) (.lam (.var 1) (.cn .nat)))) (.app (.lam (.pi (.sort 2) (.var 0)) (.app (.cn .zero) (.sort 1))) (.lam (.sort 2) (.lam (.var 2) (.sort 2))))))) = (.pi (.app (.cn .zero) (.app (.lam (.pi (.sort 2) (.sort 2)) (.app (.cn .nat) (.cn .nat))) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 0) (.cn .zero))))) (.app (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 0)) (.lam (.var 1) (.cn .nat)))) (.app (.lam (.pi (.sort 2) (.var 0)) (.app (.cn .zero) (.sort 1))) (.lam (.sort 2) (.lam (.pi (.pi (.sort 0) (.app (.cn .nat) (.cn .zero))) (.var 3)) (.sort 2)))))) := by decide
example : mapAt (imageFn [(.pi (.pi (.sort 0) (.app (.cn .nat) (.cn .zero))) (.var 1)), (.cn .zero)]) 0 (.pi (.app (.cn .zero) (.app (.lam (.pi (.sort 2) (.sort 2)) (.app (.cn .nat) (.cn .nat))) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 0) (.cn .zero))))) (.app (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 0)) (.lam (.var 1) (.cn .nat)))) (.app (.lam (.pi (.sort 2) (.var 0)) (.app (.cn .zero) (.sort 1))) (.lam (.sort 2) (.lam (.var 2) (.sort 2)))))) = (.pi (.app (.cn .zero) (.app (.lam (.pi (.sort 2) (.sort 2)) (.app (.cn .nat) (.cn .nat))) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 0) (.cn .zero))))) (.app (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 0)) (.lam (.var 1) (.cn .nat)))) (.app (.lam (.pi (.sort 2) (.var 0)) (.app (.cn .zero) (.sort 1))) (.lam (.sort 2) (.lam (.pi (.pi (.sort 0) (.app (.cn .nat) (.cn .zero))) (.var 3)) (.sort 2)))))) := by decide
-- 109_beta_5
example : mapAt (imageFn [(.var 2), (.var 3)]) 0 (subst (.pi (.app (.app (.cn .zero) (.var 1)) (.app (.var 1) (.var 1))) (.cn .zero)) 0 (.pi (.pi (.app (.lam (.app (.cn .zero) (.cn .nat)) (.pi (.var 3) (.cn .zero))) (.pi (.pi (.sort 1) (.var 1)) (.lam (.sort 0) (.cn .zero)))) (.sort 0)) (.var 1))) = (.pi (.pi (.app (.lam (.app (.cn .zero) (.cn .nat)) (.pi (.var 4) (.cn .zero))) (.pi (.pi (.sort 1) (.pi (.app (.app (.cn .zero) (.var 4)) (.app (.var 4) (.var 4))) (.cn .zero))) (.lam (.sort 0) (.cn .zero)))) (.sort 0)) (.pi (.app (.app (.cn .zero) (.var 4)) (.app (.var 4) (.var 4))) (.cn .zero))) := by decide
example : subst (mapAt (imageFn [(.var 2), (.var 3)]) 0 (.pi (.app (.app (.cn .zero) (.var 1)) (.app (.var 1) (.var 1))) (.cn .zero))) 0 (mapAt (imageFn [(.var 2), (.var 3)]) 1 (.pi (.pi (.app (.lam (.app (.cn .zero) (.cn .nat)) (.pi (.var 3) (.cn .zero))) (.pi (.pi (.sort 1) (.var 1)) (.lam (.sort 0) (.cn .zero)))) (.sort 0)) (.var 1))) = (.pi (.pi (.app (.lam (.app (.cn .zero) (.cn .nat)) (.pi (.var 4) (.cn .zero))) (.pi (.pi (.sort 1) (.pi (.app (.app (.cn .zero) (.var 4)) (.app (.var 4) (.var 4))) (.cn .zero))) (.lam (.sort 0) (.cn .zero)))) (.sort 0)) (.pi (.app (.app (.cn .zero) (.var 4)) (.app (.var 4) (.var 4))) (.cn .zero))) := by decide
-- 109_rename_5
example : mapAt (imageFn [(.var 0), (.var 0), (.var 0), (.var 0)]) 0 (mapAt (imageFn [(.var 1), (.var 2)]) 0 (.pi (.app (.cn .zero) (.app (.lam (.pi (.sort 2) (.sort 2)) (.app (.cn .nat) (.cn .nat))) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 0) (.cn .zero))))) (.app (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 0)) (.lam (.var 1) (.cn .nat)))) (.app (.lam (.pi (.sort 2) (.var 0)) (.app (.cn .zero) (.sort 1))) (.lam (.sort 2) (.lam (.var 2) (.sort 2))))))) = (.pi (.app (.cn .zero) (.app (.lam (.pi (.sort 2) (.sort 2)) (.app (.cn .nat) (.cn .nat))) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 0) (.cn .zero))))) (.app (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 0)) (.lam (.var 1) (.cn .nat)))) (.app (.lam (.pi (.sort 2) (.var 0)) (.app (.cn .zero) (.sort 1))) (.lam (.sort 2) (.lam (.var 2) (.sort 2)))))) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.app (.cn .zero) (.app (.lam (.pi (.sort 2) (.sort 2)) (.app (.cn .nat) (.cn .nat))) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 0) (.cn .zero))))) (.app (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 0)) (.lam (.var 1) (.cn .nat)))) (.app (.lam (.pi (.sort 2) (.var 0)) (.app (.cn .zero) (.sort 1))) (.lam (.sort 2) (.lam (.var 2) (.sort 2)))))) = (.pi (.app (.cn .zero) (.app (.lam (.pi (.sort 2) (.sort 2)) (.app (.cn .nat) (.cn .nat))) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 0) (.cn .zero))))) (.app (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 0)) (.lam (.var 1) (.cn .nat)))) (.app (.lam (.pi (.sort 2) (.var 0)) (.app (.cn .zero) (.sort 1))) (.lam (.sort 2) (.lam (.var 2) (.sort 2)))))) := by decide
example : ren (fun i => (([0, 0, 0, 0] : List Nat)[i]?).getD i) (ren (fun i => (([1, 2] : List Nat)[i]?).getD i) (.pi (.app (.cn .zero) (.app (.lam (.pi (.sort 2) (.sort 2)) (.app (.cn .nat) (.cn .nat))) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 0) (.cn .zero))))) (.app (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 0)) (.lam (.var 1) (.cn .nat)))) (.app (.lam (.pi (.sort 2) (.var 0)) (.app (.cn .zero) (.sort 1))) (.lam (.sort 2) (.lam (.var 2) (.sort 2))))))) = (.pi (.app (.cn .zero) (.app (.lam (.pi (.sort 2) (.sort 2)) (.app (.cn .nat) (.cn .nat))) (.pi (.app (.sort 2) (.sort 2)) (.app (.sort 0) (.cn .zero))))) (.app (.app (.cn .zero) (.lam (.pi (.cn .zero) (.sort 0)) (.lam (.var 1) (.cn .nat)))) (.app (.lam (.pi (.sort 2) (.var 0)) (.app (.cn .zero) (.sort 1))) (.lam (.sort 2) (.lam (.var 2) (.sort 2)))))) := by decide
end SeedLeanFormal.Naturality082
#eval IO.println "SEEDLEAN082_NATURALITY_FIXTURES_COMPLETE"

/-! Additive v0.8.3. Declarative typing in the frozen calculus only.
The full substitution theorem below is a native proof candidate until checked.
The pointwise typed-image contract does not itself assert context well-formedness. -/
namespace SeedLeanFormal.Binder083
open SeedLeanFormal Dependent080 Context081 Naturality082
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem lift_succ (t : Term) (i : Nat) :
    lift 1 0 (lift i 0 t) = lift (i+1) 0 t :=
  lift_same_cutoff t 1 i 0

theorem upSub_vars (r : Nat → Nat) :
    upSub (fun i => Term.var (r i)) = fun i => Term.var (upRen r i) := by
  funext i
  cases i <;> rfl

theorem psub_vars (t : Term) (r : Nat → Nat) :
    psub (fun i => Term.var (r i)) t = ren r t := by
  induction t generalizing r with
  | sort u => rfl
  | cn c => rfl
  | var i => rfl
  | pi a b ia ib => simp only [psub, ren, upSub_vars, ia, ib]
  | lam a b ia ib => simp only [psub, ren, upSub_vars, ia, ib]
  | app f x ihf ix => simp only [psub, ren, ihf, ix]

theorem ren_map (t : Term) (r : Nat → Nat) :
    ren r t = mapAt (fun i => Term.var (r i)) 0 t := by
  rw [← psub_vars t r, psub_map_zero]

theorem ren_id (t : Term) : ren (fun i => i) t = t := by
  have h := psub_vars t (fun i => i)
  rw [← h]
  exact psub_id t

theorem psub_closed (t : Term) (s : Nat → Term) (ht : Scoped 0 t) :
    psub s t = t := by
  rw [psub_map_zero]
  exact map_above_scope s t 0 ht

theorem ren_closed (t : Term) (r : Nat → Nat) (ht : Scoped 0 t) :
    ren r t = t := by
  rw [← psub_vars t r]
  exact psub_closed t _ ht

theorem ren_up_lift (t : Term) (r : Nat → Nat) :
    ren (upRen r) (lift 1 0 t) = lift 1 0 (ren r t) := by
  simpa only [ren_succ] using ren_shift_up t r

theorem psub_up_lift (t : Term) (s : Nat → Term) :
    psub (upSub s) (lift 1 0 t) = lift 1 0 (psub s t) := by
  simpa only [ren_succ] using psub_shift_up t s

theorem psub_subst0 (s : Nat → Term) (x b : Term) :
    psub s (subst x 0 b) = subst (psub s x) 0 (psub (upSub s) b) := by
  simpa only [psub_head] using psub_beta_natural s x b

theorem ren_subst0 (r : Nat → Nat) (x b : Term) :
    ren r (subst x 0 b) = subst (ren r x) 0 (ren (upRen r) b) := by
  simpa only [upSub_vars, psub_vars] using
    psub_subst0 (fun i => Term.var (r i)) x b

theorem psub_conversion (e : Env) (s : Nat → Term) (a b : Term)
    (hc : Conv e a b) (he : CheckedEnv e) : Conv e (psub s a) (psub s b) := by
  simpa only [psub_map_zero] using checked_map_conversion e s a b hc he 0

theorem ren_conversion (e : Env) (r : Nat → Nat) (a b : Term)
    (hc : Conv e a b) (he : CheckedEnv e) : Conv e (ren r a) (ren r b) := by
  simpa only [psub_vars] using psub_conversion e (fun i => Term.var (r i)) a b hc he

-- A type-respecting renaming preserves the full lifted lookup type literally.
-- No injectivity assumption: contraction is allowed when these types agree.
def Renaming (g h : Ctx) (r : Nat → Nat) : Prop :=
  ∀ i b, ctxLookup g i = some b →
    ∃ c, ctxLookup h (r i) = some c ∧
      ren r (lift (i+1) 0 b) = lift (r i+1) 0 c

theorem renaming_id (g : Ctx) : Renaming g g (fun i => i) := by
  intro i b hb
  exact ⟨b,hb,ren_id _⟩

theorem renaming_head (g : Ctx) (a : Term) :
    Renaming g (a::g) Nat.succ := by
  intro i b hb
  refine ⟨b, hb, ?_⟩
  rw [ren_succ, lift_succ]

theorem renaming_up (g h : Ctx) (r : Nat → Nat) (a : Term)
    (hr : Renaming g h r) : Renaming (a::g) (ren r a::h) (upRen r) := by
  intro i b hb
  cases i with
  | zero =>
    change some a = some b at hb
    have he : a = b := Option.some.inj hb
    subst b
    exact ⟨ren r a,rfl,ren_up_lift a r⟩
  | succ i =>
    change ctxLookup g i = some b at hb
    obtain ⟨c,hc,eq⟩ := hr i b hb
    refine ⟨c,hc,?_⟩
    change ren (upRen r) (lift ((i+1)+1) 0 b) = lift ((r i+1)+1) 0 c
    rw [← lift_succ b (i+1), ren_up_lift, eq, lift_succ]

theorem renaming_comp (g h j : Ctx) (r q : Nat → Nat)
    (hr : Renaming g h r) (hq : Renaming h j q) :
    Renaming g j (fun i => q (r i)) := by
  intro i b hb
  obtain ⟨c,hc,eq⟩ := hr i b hb
  obtain ⟨d,hd,eq'⟩ := hq (r i) c hc
  refine ⟨d,hd,?_⟩
  rw [← ren_comp (lift (i+1) 0 b) r q, eq, eq']

-- Genuine transport on the entire frozen HasType relation, not endpoint rechecking.
theorem ren_typing (e : Env) (g : Ctx) (t a : Term) (ht : HasType e g t a)
    (he : CheckedEnv e) (h : Ctx) (r : Nat → Nat) (hr : Renaming g h r) :
    HasType e h (ren r t) (ren r a) := by
  induction ht generalizing h r with
  | sort g u => exact HasType.sort h u
  | var g i a hl =>
    obtain ⟨b,hb,eq⟩ := hr i a hl
    rw [eq]
    exact HasType.var h (r i) b hb
  | cn g c a hl =>
    rw [ren_closed a r (checked_global_scope e he c a hl)]
    exact HasType.cn h c a hl
  | @pi g a b u v ha hb ia ib =>
    exact HasType.pi (ia h r hr) (ib (ren r a::h) (upRen r) (renaming_up g h r a hr))
  | @lam g a b t u ha hb ia ib =>
    exact HasType.lam (ia h r hr) (ib (ren r a::h) (upRen r) (renaming_up g h r a hr))
  | app hf hx ihf ihx =>
    rw [ren_subst0]
    exact HasType.app (ihf h r hr) (ihx h r hr)
  | conv ht hc hb it ib =>
    exact HasType.conv (it h r hr) (ren_conversion e r _ _ hc he) (ib h r hr)

theorem head_weakening (e : Env) (g : Ctx) (t a b : Term)
    (he : CheckedEnv e) (ht : HasType e g t a) :
    HasType e (b::g) (lift 1 0 t) (lift 1 0 a) := by
  simpa only [ren_succ] using ren_typing e g t a ht he (b::g) Nat.succ (renaming_head g b)

theorem wellformed_head_weakening (e : Env) (g : Ctx) (t a b : Term) (u : Nat)
    (he : CheckedEnv e) (hg : WellFormedCtx e g)
    (hb : HasType e g b (.sort u)) (ht : HasType e g t a) :
    WellFormedCtx e (b::g) ∧ HasType e (b::g) (lift 1 0 t) (lift 1 0 a) :=
  ⟨WellFormedCtx.push hg hb,head_weakening e g t a b he ht⟩

-- Typed images are defined pointwise for all actual source lookups; no
-- obligation on unused indices outside the context. Images are simultaneous.
def TypedSub (e : Env) (g h : Ctx) (s : Nat → Term) : Prop :=
  ∀ i b, ctxLookup g i = some b →
    HasType e h (s i) (psub s (lift (i+1) 0 b))

theorem typedSub_id (e : Env) (g : Ctx) : TypedSub e g g Term.var := by
  intro i b hb
  rw [psub_id]
  exact HasType.var g i b hb

theorem typedSub_of_renaming (e : Env) (g h : Ctx) (r : Nat → Nat)
    (hr : Renaming g h r) : TypedSub e g h (fun i => Term.var (r i)) := by
  intro i b hb
  obtain ⟨c,hc,eq⟩ := hr i b hb
  rw [psub_vars, eq]
  exact HasType.var h (r i) c hc

-- Central new binder-extension theorem: old images weaken under the freshly
-- mapped domain; the new bound variable has exactly the lifted mapped type.
theorem typedSub_up (e : Env) (g h : Ctx) (s : Nat → Term) (a : Term)
    (he : CheckedEnv e) (hs : TypedSub e g h s) :
    TypedSub e (a::g) (psub s a::h) (upSub s) := by
  intro i b hb
  cases i with
  | zero =>
    change some a = some b at hb
    have eq : a = b := Option.some.inj hb
    subst b
    change HasType e (psub s a::h) (.var 0) (psub (upSub s) (lift 1 0 a))
    rw [psub_up_lift]
    exact HasType.var (psub s a::h) 0 (psub s a) rfl
  | succ i =>
    change ctxLookup g i = some b at hb
    change HasType e (psub s a::h) (ren Nat.succ (s i))
      (psub (upSub s) (lift ((i+1)+1) 0 b))
    rw [← lift_succ b (i+1), psub_up_lift, ren_succ]
    exact head_weakening e h (s i) (psub s (lift (i+1) 0 b)) (psub s a) he (hs i b hb)

-- With binder extension and application naturality available, the full
-- substitution induction becomes possible. It concerns the declarative
-- relation only, not completeness or correctness of Python.
theorem psub_typing (e : Env) (g : Ctx) (t a : Term) (ht : HasType e g t a)
    (he : CheckedEnv e) (h : Ctx) (s : Nat → Term) (hs : TypedSub e g h s) :
    HasType e h (psub s t) (psub s a) := by
  induction ht generalizing h s with
  | sort g u => exact HasType.sort h u
  | var g i a hl => exact hs i a hl
  | cn g c a hl =>
    rw [psub_closed a s (checked_global_scope e he c a hl)]
    exact HasType.cn h c a hl
  | @pi g a b u v ha hb ia ib =>
    exact HasType.pi (ia h s hs) (ib (psub s a::h) (upSub s) (typedSub_up e g h s a he hs))
  | @lam g a b t u ha hb ia ib =>
    exact HasType.lam (ia h s hs) (ib (psub s a::h) (upSub s) (typedSub_up e g h s a he hs))
  | app hf hx ihf ihx =>
    rw [psub_subst0]
    exact HasType.app (ihf h s hs) (ihx h s hs)
  | conv ht hc hb it ib =>
    exact HasType.conv (it h s hs) (psub_conversion e s _ _ hc he) (ib h s hs)

theorem typedSub_comp (e : Env) (g h j : Ctx) (s q : Nat → Term)
    (he : CheckedEnv e) (hs : TypedSub e g h s) (hq : TypedSub e h j q) :
    TypedSub e g j (fun i => psub q (s i)) := by
  intro i b hb
  rw [← psub_comp (lift (i+1) 0 b) s q]
  exact psub_typing e h (s i) (psub s (lift (i+1) 0 b)) (hs i b hb) he j q hq

theorem wellformed_binder_extension (e : Env) (g h : Ctx) (s : Nat → Term)
    (a : Term) (u : Nat) (he : CheckedEnv e)
    (hg : WellFormedCtx e g) (hh : WellFormedCtx e h) (hs : TypedSub e g h s)
    (ha : HasType e g a (.sort u)) :
    WellFormedCtx e (a::g) ∧ WellFormedCtx e (psub s a::h) ∧
      TypedSub e (a::g) (psub s a::h) (upSub s) :=
  ⟨WellFormedCtx.push hg ha, WellFormedCtx.push hh (psub_typing e g a (.sort u) ha he h s hs),
    typedSub_up e g h s a he hs⟩

theorem typedSub_head (e : Env) (g : Ctx) (a x : Term)
    (hx : HasType e g x a) : TypedSub e (a::g) g (headImage x) := by
  intro i b hb
  cases i with
  | zero =>
    change some a = some b at hb
    have eq : a = b := Option.some.inj hb
    subst b
    change HasType e g x (psub (headImage x) (lift 1 0 a))
    rw [psub_head, subst_lift_cancel]
    exact hx
  | succ i =>
    change ctxLookup g i = some b at hb
    change HasType e g (.var i) (psub (headImage x) (lift ((i+1)+1) 0 b))
    rw [← lift_succ b (i+1), psub_head, subst_lift_cancel]
    exact HasType.var g i b hb

theorem head_substitution (e : Env) (g : Ctx) (a x b t : Term)
    (he : CheckedEnv e) (hx : HasType e g x a) (hb : HasType e (a::g) b t) :
    HasType e g (subst x 0 b) (subst x 0 t) := by
  simpa only [psub_head] using
    psub_typing e (a::g) b t hb he g (headImage x) (typedSub_head e g a x hx)

-- Root beta with explicit typed premises; not blanket preservation for raw Conv.
theorem typed_root_beta (e : Env) (g : Ctx) (a x b t : Term) (u : Nat)
    (he : CheckedEnv e) (ha : HasType e g a (.sort u))
    (hx : HasType e g x a) (hb : HasType e (a::g) b t) :
    HasType e g (.app (.lam a b) x) (subst x 0 t) ∧
    HasType e g (subst x 0 b) (subst x 0 t) ∧
    Conv e (.app (.lam a b) x) (subst x 0 b) :=
  ⟨HasType.app (HasType.lam ha hb) hx, head_substitution e g a x b t he hx hb, Conv.beta a b x⟩

-- Adapter from a finite exact image checker, without a target endpoint check.
theorem ctxLookup_exists (g : Ctx) (i : Nat) (hi : i < g.length) :
    ∃ b, ctxLookup g i = some b := by
  induction g generalizing i with
  | nil => simp at hi
  | cons b g ih =>
    cases i with
    | zero => exact ⟨b,rfl⟩
    | succ i =>
      have h' : i < g.length := by
        simp only [List.length_cons] at hi
        omega
      exact ih i h'

theorem finite_images_typed (e : Env) (fuel : Nat) (g h : Ctx) (images : List Term)
    (hl : images.length = g.length) (hc : checkImages e fuel g h images 0 images = true) :
    TypedSub e g h (imageFn images) := by
  intro i b hb
  have hi : i < images.length := by rw [hl]; exact ctxLookup_bound g i b hb
  obtain ⟨x,hx⟩ := ctxLookup_exists images i hi
  have ht := checked_image_lookup e g h images images 0 i x b
    (checkImages_sound e fuel g h images images 0 hc) hx
    (by simpa only [Nat.zero_add] using hb)
  simp only [Nat.zero_add] at ht
  rw [psub_map_zero]
  change HasType e h (imageFn images i) (imageType images i b)
  simpa [imageFn, hx] using ht

theorem finite_map_transport (e : Env) (fuel : Nat) (g h : Ctx) (images : List Term)
    (t a : Term) (he : CheckedEnv e) (ht : HasType e g t a)
    (hl : images.length = g.length) (hc : checkImages e fuel g h images 0 images = true) :
    HasType e h (mapAt (imageFn images) 0 t) (mapAt (imageFn images) 0 a) := by
  simpa only [psub_map_zero] using
    psub_typing e g t a ht he h (imageFn images) (finite_images_typed e fuel g h images hl hc)

theorem unshifted_head_counterexample :
    ¬ Renaming [natT] [.sort 1,natT] (fun i => i) := by
  intro hr
  obtain ⟨b,hb,eq⟩ := hr 0 natT rfl
  have he : Term.sort 1 = b := Option.some.inj hb
  subst b
  simp [ren, lift, natT] at eq

theorem unshifted_image_counterexample :
    psub (upSub (fun _ => Term.var 0)) (.var 1) ≠ .var 0 := by decide

theorem illformed_extension_counterexample :
    HasType [] [.var 0] (.sort 0) (.sort 1) ∧ ¬ WellFormedCtx [] [.var 0] := by
  constructor
  · exact HasType.sort [.var 0] 0
  · intro hw
    have hs := wellformed_context_scope [] [.var 0] hw
    have hh : Scoped 0 (.var 0) := hs.1
    simp [Scoped] at hh

end SeedLeanFormal.Binder083
#print axioms SeedLeanFormal.Binder083.lift_succ
#print axioms SeedLeanFormal.Binder083.upSub_vars
#print axioms SeedLeanFormal.Binder083.psub_vars
#print axioms SeedLeanFormal.Binder083.ren_map
#print axioms SeedLeanFormal.Binder083.ren_id
#print axioms SeedLeanFormal.Binder083.psub_closed
#print axioms SeedLeanFormal.Binder083.ren_closed
#print axioms SeedLeanFormal.Binder083.ren_up_lift
#print axioms SeedLeanFormal.Binder083.psub_up_lift
#print axioms SeedLeanFormal.Binder083.psub_subst0
#print axioms SeedLeanFormal.Binder083.ren_subst0
#print axioms SeedLeanFormal.Binder083.psub_conversion
#print axioms SeedLeanFormal.Binder083.ren_conversion
#print axioms SeedLeanFormal.Binder083.renaming_id
#print axioms SeedLeanFormal.Binder083.renaming_head
#print axioms SeedLeanFormal.Binder083.renaming_up
#print axioms SeedLeanFormal.Binder083.renaming_comp
#print axioms SeedLeanFormal.Binder083.ren_typing
#print axioms SeedLeanFormal.Binder083.head_weakening
#print axioms SeedLeanFormal.Binder083.wellformed_head_weakening
#print axioms SeedLeanFormal.Binder083.typedSub_id
#print axioms SeedLeanFormal.Binder083.typedSub_of_renaming
#print axioms SeedLeanFormal.Binder083.typedSub_up
#print axioms SeedLeanFormal.Binder083.psub_typing
#print axioms SeedLeanFormal.Binder083.typedSub_comp
#print axioms SeedLeanFormal.Binder083.wellformed_binder_extension
#print axioms SeedLeanFormal.Binder083.typedSub_head
#print axioms SeedLeanFormal.Binder083.head_substitution
#print axioms SeedLeanFormal.Binder083.typed_root_beta
#print axioms SeedLeanFormal.Binder083.ctxLookup_exists
#print axioms SeedLeanFormal.Binder083.finite_images_typed
#print axioms SeedLeanFormal.Binder083.finite_map_transport
#print axioms SeedLeanFormal.Binder083.unshifted_head_counterexample
#print axioms SeedLeanFormal.Binder083.unshifted_image_counterexample
#print axioms SeedLeanFormal.Binder083.illformed_extension_counterexample
#eval IO.println "SEEDLEAN083_BINDER_SPEC_COMPLETE"


namespace SeedLeanFormal.Binder083
open SeedLeanFormal Dependent080 Context081 Naturality082
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
-- dependent_weakening
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.var 1), (.var 0), (.sort 1)] [(.var 1), (.var 2)] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 1), (.var 2)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1), (.var 2)]) 0 (.var 1) = (.var 2) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
example : HasType [] [(.var 1), (.var 0), (.sort 1)] (.var 1) (.var 2) := by
  exact finite_map_transport [] 101 [(.var 0), (.sort 1)] [(.var 1), (.var 0), (.sort 1)] [(.var 1), (.var 2)] (.var 0) (.var 1) CheckedEnv.empty
    (exactAt_sound [] 101 [(.var 0), (.sort 1)] (.var 0) (.var 1) (by decide)) (by decide) (by decide)
-- weakening_under_lambda
example : mapCheck [] 101 [(.cn .nat)] [(.cn .nat), (.cn .nat)] [(.var 1)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.lam (.cn .nat) (.var 1)) = (.lam (.cn .nat) (.var 2)) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.cn .nat) (.cn .nat)) = (.pi (.cn .nat) (.cn .nat)) := by decide
example : lift 1 0 (.lam (.cn .nat) (.var 1)) = (.lam (.cn .nat) (.var 2)) := by decide
example : HasType [] [(.cn .nat), (.cn .nat)] (.lam (.cn .nat) (.var 2)) (.pi (.cn .nat) (.cn .nat)) := by
  exact finite_map_transport [] 101 [(.cn .nat)] [(.cn .nat), (.cn .nat)] [(.var 1)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty
    (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) (by decide) (by decide)
-- weakening_dependent_pi
example : mapCheck [] 101 [(.sort 1)] [(.var 0), (.sort 1)] [(.var 1)] (.pi (.var 0) (.var 1)) (.sort 1) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.var 0) (.var 1)) = (.pi (.var 1) (.var 2)) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.sort 1) = (.sort 1) := by decide
example : lift 1 0 (.pi (.var 0) (.var 1)) = (.pi (.var 1) (.var 2)) := by decide
example : HasType [] [(.var 0), (.sort 1)] (.pi (.var 1) (.var 2)) (.sort 1) := by
  exact finite_map_transport [] 101 [(.sort 1)] [(.var 0), (.sort 1)] [(.var 1)] (.pi (.var 0) (.var 1)) (.sort 1) CheckedEnv.empty
    (exactAt_sound [] 101 [(.sort 1)] (.pi (.var 0) (.var 1)) (.sort 1) (by decide)) (by decide) (by decide)
-- exchange
example : mapCheck [] 101 [(.cn .nat), (.sort 1)] [(.sort 1), (.cn .nat)] [(.var 1), (.var 0)] (.var 0) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 1), (.var 0)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1), (.var 0)]) 0 (.cn .nat) = (.cn .nat) := by decide
example : HasType [] [(.sort 1), (.cn .nat)] (.var 1) (.cn .nat) := by
  exact finite_map_transport [] 101 [(.cn .nat), (.sort 1)] [(.sort 1), (.cn .nat)] [(.var 1), (.var 0)] (.var 0) (.cn .nat) CheckedEnv.empty
    (exactAt_sound [] 101 [(.cn .nat), (.sort 1)] (.var 0) (.cn .nat) (by decide)) (by decide) (by decide)
-- contraction
example : mapCheck [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat)] [(.var 0), (.var 0)] (.app (.cn .succ) (.var 1)) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.app (.cn .succ) (.var 1)) = (.app (.cn .succ) (.var 0)) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.cn .nat) = (.cn .nat) := by decide
example : HasType [] [(.cn .nat)] (.app (.cn .succ) (.var 0)) (.cn .nat) := by
  exact finite_map_transport [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat)] [(.var 0), (.var 0)] (.app (.cn .succ) (.var 1)) (.cn .nat) CheckedEnv.empty
    (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.app (.cn .succ) (.var 1)) (.cn .nat) (by decide)) (by decide) (by decide)
-- dependent_rename
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.cn .nat), (.var 0), (.sort 1)] [(.var 1), (.var 2)] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 1), (.var 2)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1), (.var 2)]) 0 (.var 1) = (.var 2) := by decide
example : HasType [] [(.cn .nat), (.var 0), (.sort 1)] (.var 1) (.var 2) := by
  exact finite_map_transport [] 101 [(.var 0), (.sort 1)] [(.cn .nat), (.var 0), (.sort 1)] [(.var 1), (.var 2)] (.var 0) (.var 1) CheckedEnv.empty
    (exactAt_sound [] 101 [(.var 0), (.sort 1)] (.var 0) (.var 1) (by decide)) (by decide) (by decide)
-- dependent_close
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.cn .nat)] [(.var 0), (.cn .nat)] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.var 1) = (.cn .nat) := by decide
example : psub (upSub (imageFn [(.cn .nat)])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.cn .nat)])) (.var 1) = (.cn .nat) := by decide
example : HasType [] [(.cn .nat)] (.var 0) (.cn .nat) := by
  exact finite_map_transport [] 101 [(.var 0), (.sort 1)] [(.cn .nat)] [(.var 0), (.cn .nat)] (.var 0) (.var 1) CheckedEnv.empty
    (exactAt_sound [] 101 [(.var 0), (.sort 1)] (.var 0) (.var 1) (by decide)) (by decide) (by decide)
-- dependent_keep
example : mapCheck [] 101 [(.var 1), (.var 0), (.sort 1)] [(.cn .nat), (.cn .nat)] [(.var 0), (.var 1), (.cn .nat)] (.var 1) (.var 2) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 1), (.cn .nat)]) 0 (.var 1) = (.var 1) := by decide
example : mapAt (imageFn [(.var 0), (.var 1), (.cn .nat)]) 0 (.var 2) = (.cn .nat) := by decide
example : psub (upSub (imageFn [(.var 0), (.cn .nat)])) (.var 1) = (.var 1) := by decide
example : psub (upSub (imageFn [(.var 0), (.cn .nat)])) (.var 2) = (.cn .nat) := by decide
example : HasType [] [(.cn .nat), (.cn .nat)] (.var 1) (.cn .nat) := by
  exact finite_map_transport [] 101 [(.var 1), (.var 0), (.sort 1)] [(.cn .nat), (.cn .nat)] [(.var 0), (.var 1), (.cn .nat)] (.var 1) (.var 2) CheckedEnv.empty
    (exactAt_sound [] 101 [(.var 1), (.var 0), (.sort 1)] (.var 1) (.var 2) (by decide)) (by decide) (by decide)
-- dependent_lambda
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.var 0), (.sort 1)] [(.var 0), (.var 1)] (.lam (.var 1) (.var 1)) (.pi (.var 1) (.var 2)) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 1)]) 0 (.lam (.var 1) (.var 1)) = (.lam (.var 1) (.var 1)) := by decide
example : mapAt (imageFn [(.var 0), (.var 1)]) 0 (.pi (.var 1) (.var 2)) = (.pi (.var 1) (.var 2)) := by decide
example : psub (upSub (imageFn [(.var 0)])) (.lam (.var 1) (.var 1)) = (.lam (.var 1) (.var 1)) := by decide
example : psub (upSub (imageFn [(.var 0)])) (.pi (.var 1) (.var 2)) = (.pi (.var 1) (.var 2)) := by decide
example : HasType [] [(.var 0), (.sort 1)] (.lam (.var 1) (.var 1)) (.pi (.var 1) (.var 2)) := by
  exact finite_map_transport [] 101 [(.var 0), (.sort 1)] [(.var 0), (.sort 1)] [(.var 0), (.var 1)] (.lam (.var 1) (.var 1)) (.pi (.var 1) (.var 2)) CheckedEnv.empty
    (exactAt_sound [] 101 [(.var 0), (.sort 1)] (.lam (.var 1) (.var 1)) (.pi (.var 1) (.var 2)) (by decide)) (by decide) (by decide)
-- beta_open
example : mapCheck [] 101 [(.var 1), (.var 0), (.sort 1)] [(.var 0), (.sort 1)] [(.var 0), (.var 0), (.var 1)] (.var 0) (.var 2) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0), (.var 1)]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0), (.var 1)]) 0 (.var 2) = (.var 1) := by decide
example : HasType [] [(.var 0), (.sort 1)] (.var 0) (.var 1) := by
  exact finite_map_transport [] 101 [(.var 1), (.var 0), (.sort 1)] [(.var 0), (.sort 1)] [(.var 0), (.var 0), (.var 1)] (.var 0) (.var 2) CheckedEnv.empty
    (exactAt_sound [] 101 [(.var 1), (.var 0), (.sort 1)] (.var 0) (.var 2) (by decide)) (by decide) (by decide)
-- beta_under_lambda
example : mapCheck [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat)] [(.var 0), (.var 0)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.lam (.cn .nat) (.var 1)) = (.lam (.cn .nat) (.var 1)) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.cn .nat) (.cn .nat)) = (.pi (.cn .nat) (.cn .nat)) := by decide
example : HasType [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) := by
  exact finite_map_transport [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat)] [(.var 0), (.var 0)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty
    (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) (by decide) (by decide)
-- beta_dependent_type
example : mapCheck [] 101 [(.sort 1)] [] [(.cn .nat)] (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) = true := by decide
example : mapAt (imageFn [(.cn .nat)]) 0 (.lam (.var 0) (.var 0)) = (.lam (.cn .nat) (.var 0)) := by decide
example : mapAt (imageFn [(.cn .nat)]) 0 (.pi (.var 0) (.var 1)) = (.pi (.cn .nat) (.cn .nat)) := by decide
example : HasType [] [] (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) := by
  exact finite_map_transport [] 101 [(.sort 1)] [] [(.cn .nat)] (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) CheckedEnv.empty
    (exactAt_sound [] 101 [(.sort 1)] (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (by decide)) (by decide) (by decide)
-- empty_rename
example : mapCheck [] 101 [] [] [] (.cn .zero) (.cn .nat) = true := by decide
example : mapAt (imageFn []) 0 (.cn .zero) = (.cn .zero) := by decide
example : mapAt (imageFn []) 0 (.cn .nat) = (.cn .nat) := by decide
example : HasType [] [] (.cn .zero) (.cn .nat) := by
  exact finite_map_transport [] 101 [] [] [] (.cn .zero) (.cn .nat) CheckedEnv.empty
    (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (by decide) (by decide)
-- primitive_recursor
example : mapCheck [] 101 [] [(.cn .nat)] [] (.cn (.natRec 0)) (.pi (.pi (.cn .nat) (.sort 0)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) = true := by decide
example : mapAt (imageFn []) 0 (.cn (.natRec 0)) = (.cn (.natRec 0)) := by decide
example : mapAt (imageFn []) 0 (.pi (.pi (.cn .nat) (.sort 0)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) = (.pi (.pi (.cn .nat) (.sort 0)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) := by decide
example : lift 1 0 (.cn (.natRec 0)) = (.cn (.natRec 0)) := by decide
example : HasType [] [(.cn .nat)] (.cn (.natRec 0)) (.pi (.pi (.cn .nat) (.sort 0)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) := by
  exact finite_map_transport [] 101 [] [(.cn .nat)] [] (.cn (.natRec 0)) (.pi (.pi (.cn .nat) (.sort 0)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) CheckedEnv.empty
    (exactAt_sound [] 101 [] (.cn (.natRec 0)) (.pi (.pi (.cn .nat) (.sort 0)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (by decide)) (by decide) (by decide)
-- 101_0_weak
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] [(.var 1)] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 101_0_ren
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] [(.var 0), (.var 0)] (.var 1) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) := by decide
-- 101_0_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))]) 0 (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))])) (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) := by decide
-- 101_0_beta
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .succ) (.cn .zero)))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) = true := by decide
example : mapAt (imageFn [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .succ) (.cn .zero)))]) 0 (.var 0) = (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .succ) (.cn .zero))) := by decide
example : mapAt (imageFn [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .succ) (.cn .zero)))]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) := by decide
-- 101_1_weak
example : mapCheck [] 101 [(.cn .nat)] [(.cn .nat), (.cn .nat)] [(.var 1)] (.var 0) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.cn .nat) = (.cn .nat) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 101_1_ren
example : mapCheck [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat)] [(.var 0), (.var 0)] (.var 1) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.cn .nat) = (.cn .nat) := by decide
-- 101_1_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.cn .nat)] [(.var 0), (.cn .nat)] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.var 1) = (.cn .nat) := by decide
example : psub (upSub (imageFn [(.cn .nat)])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.cn .nat)])) (.var 1) = (.cn .nat) := by decide
-- 101_1_beta
example : mapCheck [] 101 [(.cn .nat)] [] [(.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.cn .zero))] (.var 0) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.cn .zero))]) 0 (.var 0) = (.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.cn .zero)) := by decide
example : mapAt (imageFn [(.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.cn .zero))]) 0 (.cn .nat) = (.cn .nat) := by decide
-- 102_0_weak
example : mapCheck [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.var 1)] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 102_0_ren
example : mapCheck [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.var 0), (.var 0)] (.var 1) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 102_0_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.var 0), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))]) 0 (.var 1) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))])) (.var 1) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 102_0_beta
example : mapCheck [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [] [(.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))]) 0 (.var 0) = (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))) := by decide
example : mapAt (imageFn [(.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))]) 0 (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 102_1_weak
example : mapCheck [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.var 1)] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 102_1_ren
example : mapCheck [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.var 0), (.var 0)] (.var 1) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- 102_1_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.var 0), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))]) 0 (.var 1) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))])) (.var 1) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- 102_1_beta
example : mapCheck [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [] [(.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.var 0))))))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
example : mapAt (imageFn [(.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.var 0))))))]) 0 (.var 0) = (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.var 0)))))) := by decide
example : mapAt (imageFn [(.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.var 0))))))]) 0 (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- 103_0_weak
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.var 1)] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 103_0_ren
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.var 0), (.var 0)] (.var 1) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 103_0_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))]) 0 (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))])) (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 103_0_beta
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ)))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ)))]) 0 (.var 0) = (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ))) := by decide
example : mapAt (imageFn [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ)))]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 103_1_weak
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.var 1)] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 103_1_ren
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.var 0), (.var 0)] (.var 1) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 103_1_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))]) 0 (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))])) (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 103_1_beta
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.cn .succ))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.var 0))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.cn .succ))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.var 0))))]) 0 (.var 0) = (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.cn .succ))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.var 0)))) := by decide
example : mapAt (imageFn [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.cn .succ))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.var 0))))]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 104_0_weak
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.var 1)] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 104_0_ren
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.var 0), (.var 0)] (.var 1) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- 104_0_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))]) 0 (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))])) (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- 104_0_beta
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
example : mapAt (imageFn [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))]) 0 (.var 0) = (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) := by decide
example : mapAt (imageFn [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- 104_1_weak
example : mapCheck [] 101 [(.cn .nat)] [(.cn .nat), (.cn .nat)] [(.var 1)] (.var 0) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.cn .nat) = (.cn .nat) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 104_1_ren
example : mapCheck [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat)] [(.var 0), (.var 0)] (.var 1) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.cn .nat) = (.cn .nat) := by decide
-- 104_1_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.cn .nat)] [(.var 0), (.cn .nat)] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.var 1) = (.cn .nat) := by decide
example : psub (upSub (imageFn [(.cn .nat)])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.cn .nat)])) (.var 1) = (.cn .nat) := by decide
-- 104_1_beta
example : mapCheck [] 101 [(.cn .nat)] [] [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))))] (.var 0) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))))]) 0 (.var 0) = (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) := by decide
example : mapAt (imageFn [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))))]) 0 (.cn .nat) = (.cn .nat) := by decide
-- 105_0_weak
example : mapCheck [] 101 [(.cn .nat)] [(.cn .nat), (.cn .nat)] [(.var 1)] (.var 0) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.cn .nat) = (.cn .nat) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 105_0_ren
example : mapCheck [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat)] [(.var 0), (.var 0)] (.var 1) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.cn .nat) = (.cn .nat) := by decide
-- 105_0_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.cn .nat)] [(.var 0), (.cn .nat)] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.var 1) = (.cn .nat) := by decide
example : psub (upSub (imageFn [(.cn .nat)])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.cn .nat)])) (.var 1) = (.cn .nat) := by decide
-- 105_0_beta
example : mapCheck [] 101 [(.cn .nat)] [] [(.cn .zero)] (.var 0) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.cn .zero)]) 0 (.var 0) = (.cn .zero) := by decide
example : mapAt (imageFn [(.cn .zero)]) 0 (.cn .nat) = (.cn .nat) := by decide
-- 105_1_weak
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] [(.var 1)] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 105_1_ren
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] [(.var 0), (.var 0)] (.var 1) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) := by decide
-- 105_1_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))]) 0 (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))])) (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) := by decide
-- 105_1_beta
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] [] [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = true := by decide
example : mapAt (imageFn [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))]) 0 (.var 0) = (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))) := by decide
example : mapAt (imageFn [(.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) := by decide
-- 106_0_weak
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.var 1)] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 106_0_ren
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.var 0), (.var 0)] (.var 1) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 106_0_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))]) 0 (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))])) (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 106_0_beta
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] [] [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 2)))) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 2)))) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))))]) 0 (.var 0) = (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 2)))) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) := by decide
example : mapAt (imageFn [(.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 2)))) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))))]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 106_1_weak
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.var 1)] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 106_1_ren
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.var 0), (.var 0)] (.var 1) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 106_1_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))]) 0 (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))])) (.var 1) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 106_1_beta
example : mapCheck [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [] [(.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .zero))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .zero))]) 0 (.var 0) = (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .zero)) := by decide
example : mapAt (imageFn [(.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .zero))]) 0 (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 107_0_weak
example : mapCheck [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.var 1)] (.var 0) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 107_0_ren
example : mapCheck [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.var 0), (.var 0)] (.var 1) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 107_0_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [(.var 0), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))]) 0 (.var 1) = (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
example : psub (upSub (imageFn [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))])) (.var 1) = (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 107_0_beta
example : mapCheck [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] [] [(.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))] (.var 0) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = true := by decide
example : mapAt (imageFn [(.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))]) 0 (.var 0) = (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0))) := by decide
example : mapAt (imageFn [(.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))]) 0 (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) = (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) := by decide
-- 107_1_weak
example : mapCheck [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.var 1)] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 107_1_ren
example : mapCheck [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.var 0), (.var 0)] (.var 1) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- 107_1_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.var 0), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))]) 0 (.var 1) = (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))])) (.var 1) = (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- 107_1_beta
example : mapCheck [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [] [(.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
example : mapAt (imageFn [(.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))]) 0 (.var 0) = (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) := by decide
example : mapAt (imageFn [(.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))]) 0 (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- 108_0_weak
example : mapCheck [] 101 [(.cn .nat)] [(.cn .nat), (.cn .nat)] [(.var 1)] (.var 0) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.cn .nat) = (.cn .nat) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 108_0_ren
example : mapCheck [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat)] [(.var 0), (.var 0)] (.var 1) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.cn .nat) = (.cn .nat) := by decide
-- 108_0_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.cn .nat)] [(.var 0), (.cn .nat)] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.var 1) = (.cn .nat) := by decide
example : psub (upSub (imageFn [(.cn .nat)])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.cn .nat)])) (.var 1) = (.cn .nat) := by decide
-- 108_0_beta
example : mapCheck [] 101 [(.cn .nat)] [] [(.cn .zero)] (.var 0) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.cn .zero)]) 0 (.var 0) = (.cn .zero) := by decide
example : mapAt (imageFn [(.cn .zero)]) 0 (.cn .nat) = (.cn .nat) := by decide
-- 108_1_weak
example : mapCheck [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] [(.var 1)] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 108_1_ren
example : mapCheck [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] [(.var 0), (.var 0)] (.var 1) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) := by decide
-- 108_1_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] [(.var 0), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))]) 0 (.var 1) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))])) (.var 1) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) := by decide
-- 108_1_beta
example : mapCheck [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] [] [(.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = true := by decide
example : mapAt (imageFn [(.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero))]) 0 (.var 0) = (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) := by decide
example : mapAt (imageFn [(.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero))]) 0 (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) = (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) := by decide
-- 109_0_weak
example : mapCheck [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.var 1)] (.var 0) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 109_0_ren
example : mapCheck [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.var 0), (.var 0)] (.var 1) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- 109_0_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [(.var 0), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))]) 0 (.var 1) = (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
example : psub (upSub (imageFn [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))])) (.var 1) = (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- 109_0_beta
example : mapCheck [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] [] [(.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.var 1)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))] (.var 0) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = true := by decide
example : mapAt (imageFn [(.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.var 1)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))]) 0 (.var 0) = (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.var 1)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) := by decide
example : mapAt (imageFn [(.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.var 1)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))]) 0 (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) = (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) := by decide
-- 109_1_weak
example : mapCheck [] 101 [(.cn .nat)] [(.cn .nat), (.cn .nat)] [(.var 1)] (.var 0) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.var 0) = (.var 1) := by decide
example : mapAt (imageFn [(.var 1)]) 0 (.cn .nat) = (.cn .nat) := by decide
example : lift 1 0 (.var 0) = (.var 1) := by decide
-- 109_1_ren
example : mapCheck [] 101 [(.cn .nat), (.cn .nat)] [(.cn .nat)] [(.var 0), (.var 0)] (.var 1) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.var 1) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.var 0)]) 0 (.cn .nat) = (.cn .nat) := by decide
-- 109_1_ext
example : mapCheck [] 101 [(.var 0), (.sort 1)] [(.cn .nat)] [(.var 0), (.cn .nat)] (.var 0) (.var 1) = true := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.var 0) = (.var 0) := by decide
example : mapAt (imageFn [(.var 0), (.cn .nat)]) 0 (.var 1) = (.cn .nat) := by decide
example : psub (upSub (imageFn [(.cn .nat)])) (.var 0) = (.var 0) := by decide
example : psub (upSub (imageFn [(.cn .nat)])) (.var 1) = (.cn .nat) := by decide
-- 109_1_beta
example : mapCheck [] 101 [(.cn .nat)] [] [(.cn .zero)] (.var 0) (.cn .nat) = true := by decide
example : mapAt (imageFn [(.cn .zero)]) 0 (.var 0) = (.cn .zero) := by decide
example : mapAt (imageFn [(.cn .zero)]) 0 (.cn .nat) = (.cn .nat) := by decide
-- named extension 101/0
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.pi (.lam (.app (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.cn .nat))) (.lam (.cn .zero) (.pi (.cn .zero) (.var 4)))) (.lam (.pi (.lam (.var 2) (.sort 1)) (.pi (.sort 1) (.cn .nat))) (.app (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.var 0), (.lam (.cn .nat) (.lam (.app (.sort 1) (.cn .zero)) (.cn .zero)))])))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.pi (.lam (.app (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.cn .nat))) (.lam (.cn .zero) (.pi (.cn .zero) (.var 4)))) (.lam (.pi (.lam (.var 2) (.sort 1)) (.pi (.sort 1) (.cn .nat))) (.app (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.var 0), (.lam (.cn .nat) (.lam (.app (.sort 1) (.cn .zero)) (.cn .zero)))])))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.pi (.lam (.app (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.cn .nat))) (.lam (.cn .zero) (.pi (.cn .zero) (.var 4)))) (.lam (.pi (.lam (.var 2) (.sort 1)) (.pi (.sort 1) (.cn .nat))) (.app (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.var 0), (.lam (.cn .nat) (.lam (.app (.sort 1) (.cn .zero)) (.cn .zero)))])))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.pi (.lam (.app (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.cn .nat))) (.lam (.cn .zero) (.pi (.cn .zero) (.var 4)))) (.lam (.pi (.lam (.var 2) (.sort 1)) (.pi (.sort 1) (.cn .nat))) (.app (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.var 0), (.lam (.cn .nat) (.lam (.app (.sort 1) (.cn .zero)) (.cn .zero)))])))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.pi (.lam (.app (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.cn .nat))) (.lam (.cn .zero) (.pi (.cn .zero) (.var 4)))) (.lam (.pi (.lam (.var 2) (.sort 1)) (.pi (.sort 1) (.cn .nat))) (.app (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.var 0), (.lam (.cn .nat) (.lam (.app (.sort 1) (.cn .zero)) (.cn .zero)))])))))) 4 = (.var 4) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.pi (.lam (.app (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.cn .nat))) (.lam (.cn .zero) (.pi (.cn .zero) (.var 4)))) (.lam (.pi (.lam (.var 2) (.sort 1)) (.pi (.sort 1) (.cn .nat))) (.app (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.var 0), (.lam (.cn .nat) (.lam (.app (.sort 1) (.cn .zero)) (.cn .zero)))])))))) 5 = (.app (.pi (.lam (.app (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.cn .nat))) (.lam (.cn .zero) (.pi (.cn .zero) (.var 9)))) (.lam (.pi (.lam (.var 7) (.sort 1)) (.pi (.sort 1) (.cn .nat))) (.app (.app (.cn .nat) (.cn .nat)) (.lam (.var 6) (.cn .nat))))) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.pi (.lam (.app (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.cn .nat))) (.lam (.cn .zero) (.pi (.cn .zero) (.var 4)))) (.lam (.pi (.lam (.var 2) (.sort 1)) (.pi (.sort 1) (.cn .nat))) (.app (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.var 0), (.lam (.cn .nat) (.lam (.app (.sort 1) (.cn .zero)) (.cn .zero)))])))))) 6 = (.var 5) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.pi (.lam (.app (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.cn .nat))) (.lam (.cn .zero) (.pi (.cn .zero) (.var 4)))) (.lam (.pi (.lam (.var 2) (.sort 1)) (.pi (.sort 1) (.cn .nat))) (.app (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.var 0), (.lam (.cn .nat) (.lam (.app (.sort 1) (.cn .zero)) (.cn .zero)))])))))) 7 = (.lam (.cn .nat) (.lam (.app (.sort 1) (.cn .zero)) (.cn .zero))) := by decide
-- named extension 101/1
example : (imageFn [(.cn .nat), (.app (.lam (.lam (.app (.cn .zero) (.sort 2)) (.pi (.cn .zero) (.cn .nat))) (.app (.pi (.cn .zero) (.cn .nat)) (.cn .zero))) (.lam (.sort 1) (.lam (.app (.var 0) (.cn .nat)) (.pi (.cn .nat) (.sort 1))))), (.cn .zero), (.app (.pi (.cn .zero) (.app (.app (.var 0) (.cn .zero)) (.cn .zero))) (.cn .zero))]) 0 = (.cn .nat) := by decide
example : (imageFn [(.cn .nat), (.app (.lam (.lam (.app (.cn .zero) (.sort 2)) (.pi (.cn .zero) (.cn .nat))) (.app (.pi (.cn .zero) (.cn .nat)) (.cn .zero))) (.lam (.sort 1) (.lam (.app (.var 0) (.cn .nat)) (.pi (.cn .nat) (.sort 1))))), (.cn .zero), (.app (.pi (.cn .zero) (.app (.app (.var 0) (.cn .zero)) (.cn .zero))) (.cn .zero))]) 1 = (.app (.lam (.lam (.app (.cn .zero) (.sort 2)) (.pi (.cn .zero) (.cn .nat))) (.app (.pi (.cn .zero) (.cn .nat)) (.cn .zero))) (.lam (.sort 1) (.lam (.app (.var 0) (.cn .nat)) (.pi (.cn .nat) (.sort 1))))) := by decide
example : (imageFn [(.cn .nat), (.app (.lam (.lam (.app (.cn .zero) (.sort 2)) (.pi (.cn .zero) (.cn .nat))) (.app (.pi (.cn .zero) (.cn .nat)) (.cn .zero))) (.lam (.sort 1) (.lam (.app (.var 0) (.cn .nat)) (.pi (.cn .nat) (.sort 1))))), (.cn .zero), (.app (.pi (.cn .zero) (.app (.app (.var 0) (.cn .zero)) (.cn .zero))) (.cn .zero))]) 2 = (.cn .zero) := by decide
example : (imageFn [(.cn .nat), (.app (.lam (.lam (.app (.cn .zero) (.sort 2)) (.pi (.cn .zero) (.cn .nat))) (.app (.pi (.cn .zero) (.cn .nat)) (.cn .zero))) (.lam (.sort 1) (.lam (.app (.var 0) (.cn .nat)) (.pi (.cn .nat) (.sort 1))))), (.cn .zero), (.app (.pi (.cn .zero) (.app (.app (.var 0) (.cn .zero)) (.cn .zero))) (.cn .zero))]) 3 = (.app (.pi (.cn .zero) (.app (.app (.var 0) (.cn .zero)) (.cn .zero))) (.cn .zero)) := by decide
-- named extension 101/2
example : (imageFn [(.pi (.sort 2) (.app (.pi (.pi (.sort 0) (.var 2)) (.pi (.var 2) (.cn .zero))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.var 3) (.var 3))))), (.sort 2), (.lam (.app (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))) (.app (.app (.sort 0) (.var 0)) (.pi (.var 0) (.cn .nat)))) (.cn .nat))]) 0 = (.pi (.sort 2) (.app (.pi (.pi (.sort 0) (.var 2)) (.pi (.var 2) (.cn .zero))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.var 3) (.var 3))))) := by decide
example : (imageFn [(.pi (.sort 2) (.app (.pi (.pi (.sort 0) (.var 2)) (.pi (.var 2) (.cn .zero))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.var 3) (.var 3))))), (.sort 2), (.lam (.app (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))) (.app (.app (.sort 0) (.var 0)) (.pi (.var 0) (.cn .nat)))) (.cn .nat))]) 1 = (.sort 2) := by decide
example : (imageFn [(.pi (.sort 2) (.app (.pi (.pi (.sort 0) (.var 2)) (.pi (.var 2) (.cn .zero))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.var 3) (.var 3))))), (.sort 2), (.lam (.app (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))) (.app (.app (.sort 0) (.var 0)) (.pi (.var 0) (.cn .nat)))) (.cn .nat))]) 2 = (.lam (.app (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))) (.app (.app (.sort 0) (.var 0)) (.pi (.var 0) (.cn .nat)))) (.cn .nat)) := by decide
-- named extension 101/3
example : (upSub (upSub (imageFn [(.pi (.app (.app (.var 2) (.app (.cn .nat) (.cn .zero))) (.lam (.pi (.sort 0) (.cn .nat)) (.lam (.cn .zero) (.cn .nat)))) (.sort 1)), (.pi (.cn .zero) (.pi (.var 3) (.var 5))), (.pi (.app (.pi (.cn .nat) (.lam (.cn .zero) (.var 3))) (.pi (.pi (.var 2) (.var 1)) (.sort 1))) (.cn .zero))]))) 0 = (.var 0) := by decide
example : (upSub (upSub (imageFn [(.pi (.app (.app (.var 2) (.app (.cn .nat) (.cn .zero))) (.lam (.pi (.sort 0) (.cn .nat)) (.lam (.cn .zero) (.cn .nat)))) (.sort 1)), (.pi (.cn .zero) (.pi (.var 3) (.var 5))), (.pi (.app (.pi (.cn .nat) (.lam (.cn .zero) (.var 3))) (.pi (.pi (.var 2) (.var 1)) (.sort 1))) (.cn .zero))]))) 1 = (.var 1) := by decide
example : (upSub (upSub (imageFn [(.pi (.app (.app (.var 2) (.app (.cn .nat) (.cn .zero))) (.lam (.pi (.sort 0) (.cn .nat)) (.lam (.cn .zero) (.cn .nat)))) (.sort 1)), (.pi (.cn .zero) (.pi (.var 3) (.var 5))), (.pi (.app (.pi (.cn .nat) (.lam (.cn .zero) (.var 3))) (.pi (.pi (.var 2) (.var 1)) (.sort 1))) (.cn .zero))]))) 2 = (.pi (.app (.app (.var 4) (.app (.cn .nat) (.cn .zero))) (.lam (.pi (.sort 0) (.cn .nat)) (.lam (.cn .zero) (.cn .nat)))) (.sort 1)) := by decide
example : (upSub (upSub (imageFn [(.pi (.app (.app (.var 2) (.app (.cn .nat) (.cn .zero))) (.lam (.pi (.sort 0) (.cn .nat)) (.lam (.cn .zero) (.cn .nat)))) (.sort 1)), (.pi (.cn .zero) (.pi (.var 3) (.var 5))), (.pi (.app (.pi (.cn .nat) (.lam (.cn .zero) (.var 3))) (.pi (.pi (.var 2) (.var 1)) (.sort 1))) (.cn .zero))]))) 3 = (.pi (.cn .zero) (.pi (.var 5) (.var 7))) := by decide
example : (upSub (upSub (imageFn [(.pi (.app (.app (.var 2) (.app (.cn .nat) (.cn .zero))) (.lam (.pi (.sort 0) (.cn .nat)) (.lam (.cn .zero) (.cn .nat)))) (.sort 1)), (.pi (.cn .zero) (.pi (.var 3) (.var 5))), (.pi (.app (.pi (.cn .nat) (.lam (.cn .zero) (.var 3))) (.pi (.pi (.var 2) (.var 1)) (.sort 1))) (.cn .zero))]))) 4 = (.pi (.app (.pi (.cn .nat) (.lam (.cn .zero) (.var 5))) (.pi (.pi (.var 4) (.var 3)) (.sort 1))) (.cn .zero)) := by decide
-- named extension 102/0
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.sort 0) (.sort 0)), (.sort 2), (.lam (.cn .nat) (.cn .zero)), (.lam (.app (.cn .nat) (.lam (.pi (.sort 0) (.sort 2)) (.lam (.var 0) (.cn .zero)))) (.pi (.sort 1) (.lam (.lam (.cn .nat) (.var 2)) (.var 1))))])))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.sort 0) (.sort 0)), (.sort 2), (.lam (.cn .nat) (.cn .zero)), (.lam (.app (.cn .nat) (.lam (.pi (.sort 0) (.sort 2)) (.lam (.var 0) (.cn .zero)))) (.pi (.sort 1) (.lam (.lam (.cn .nat) (.var 2)) (.var 1))))])))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.sort 0) (.sort 0)), (.sort 2), (.lam (.cn .nat) (.cn .zero)), (.lam (.app (.cn .nat) (.lam (.pi (.sort 0) (.sort 2)) (.lam (.var 0) (.cn .zero)))) (.pi (.sort 1) (.lam (.lam (.cn .nat) (.var 2)) (.var 1))))])))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.sort 0) (.sort 0)), (.sort 2), (.lam (.cn .nat) (.cn .zero)), (.lam (.app (.cn .nat) (.lam (.pi (.sort 0) (.sort 2)) (.lam (.var 0) (.cn .zero)))) (.pi (.sort 1) (.lam (.lam (.cn .nat) (.var 2)) (.var 1))))])))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.sort 0) (.sort 0)), (.sort 2), (.lam (.cn .nat) (.cn .zero)), (.lam (.app (.cn .nat) (.lam (.pi (.sort 0) (.sort 2)) (.lam (.var 0) (.cn .zero)))) (.pi (.sort 1) (.lam (.lam (.cn .nat) (.var 2)) (.var 1))))])))))) 4 = (.var 4) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.sort 0) (.sort 0)), (.sort 2), (.lam (.cn .nat) (.cn .zero)), (.lam (.app (.cn .nat) (.lam (.pi (.sort 0) (.sort 2)) (.lam (.var 0) (.cn .zero)))) (.pi (.sort 1) (.lam (.lam (.cn .nat) (.var 2)) (.var 1))))])))))) 5 = (.app (.sort 0) (.sort 0)) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.sort 0) (.sort 0)), (.sort 2), (.lam (.cn .nat) (.cn .zero)), (.lam (.app (.cn .nat) (.lam (.pi (.sort 0) (.sort 2)) (.lam (.var 0) (.cn .zero)))) (.pi (.sort 1) (.lam (.lam (.cn .nat) (.var 2)) (.var 1))))])))))) 6 = (.sort 2) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.sort 0) (.sort 0)), (.sort 2), (.lam (.cn .nat) (.cn .zero)), (.lam (.app (.cn .nat) (.lam (.pi (.sort 0) (.sort 2)) (.lam (.var 0) (.cn .zero)))) (.pi (.sort 1) (.lam (.lam (.cn .nat) (.var 2)) (.var 1))))])))))) 7 = (.lam (.cn .nat) (.cn .zero)) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.app (.sort 0) (.sort 0)), (.sort 2), (.lam (.cn .nat) (.cn .zero)), (.lam (.app (.cn .nat) (.lam (.pi (.sort 0) (.sort 2)) (.lam (.var 0) (.cn .zero)))) (.pi (.sort 1) (.lam (.lam (.cn .nat) (.var 2)) (.var 1))))])))))) 8 = (.lam (.app (.cn .nat) (.lam (.pi (.sort 0) (.sort 2)) (.lam (.var 0) (.cn .zero)))) (.pi (.sort 1) (.lam (.lam (.cn .nat) (.var 2)) (.var 1)))) := by decide
-- named extension 102/1
example : (upSub (upSub (imageFn [(.lam (.pi (.lam (.cn .zero) (.pi (.var 0) (.sort 0))) (.app (.app (.sort 1) (.cn .nat)) (.var 0))) (.app (.lam (.lam (.var 0) (.sort 0)) (.pi (.cn .nat) (.cn .zero))) (.lam (.var 0) (.app (.cn .zero) (.var 0))))), (.app (.cn .nat) (.app (.cn .zero) (.sort 1))), (.cn .nat)]))) 0 = (.var 0) := by decide
example : (upSub (upSub (imageFn [(.lam (.pi (.lam (.cn .zero) (.pi (.var 0) (.sort 0))) (.app (.app (.sort 1) (.cn .nat)) (.var 0))) (.app (.lam (.lam (.var 0) (.sort 0)) (.pi (.cn .nat) (.cn .zero))) (.lam (.var 0) (.app (.cn .zero) (.var 0))))), (.app (.cn .nat) (.app (.cn .zero) (.sort 1))), (.cn .nat)]))) 1 = (.var 1) := by decide
example : (upSub (upSub (imageFn [(.lam (.pi (.lam (.cn .zero) (.pi (.var 0) (.sort 0))) (.app (.app (.sort 1) (.cn .nat)) (.var 0))) (.app (.lam (.lam (.var 0) (.sort 0)) (.pi (.cn .nat) (.cn .zero))) (.lam (.var 0) (.app (.cn .zero) (.var 0))))), (.app (.cn .nat) (.app (.cn .zero) (.sort 1))), (.cn .nat)]))) 2 = (.lam (.pi (.lam (.cn .zero) (.pi (.var 0) (.sort 0))) (.app (.app (.sort 1) (.cn .nat)) (.var 0))) (.app (.lam (.lam (.var 0) (.sort 0)) (.pi (.cn .nat) (.cn .zero))) (.lam (.var 0) (.app (.cn .zero) (.var 0))))) := by decide
example : (upSub (upSub (imageFn [(.lam (.pi (.lam (.cn .zero) (.pi (.var 0) (.sort 0))) (.app (.app (.sort 1) (.cn .nat)) (.var 0))) (.app (.lam (.lam (.var 0) (.sort 0)) (.pi (.cn .nat) (.cn .zero))) (.lam (.var 0) (.app (.cn .zero) (.var 0))))), (.app (.cn .nat) (.app (.cn .zero) (.sort 1))), (.cn .nat)]))) 3 = (.app (.cn .nat) (.app (.cn .zero) (.sort 1))) := by decide
example : (upSub (upSub (imageFn [(.lam (.pi (.lam (.cn .zero) (.pi (.var 0) (.sort 0))) (.app (.app (.sort 1) (.cn .nat)) (.var 0))) (.app (.lam (.lam (.var 0) (.sort 0)) (.pi (.cn .nat) (.cn .zero))) (.lam (.var 0) (.app (.cn .zero) (.var 0))))), (.app (.cn .nat) (.app (.cn .zero) (.sort 1))), (.cn .nat)]))) 4 = (.cn .nat) := by decide
-- named extension 102/2
example : (upSub (imageFn [(.lam (.pi (.app (.app (.sort 1) (.cn .nat)) (.lam (.var 0) (.cn .nat))) (.sort 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.var 0))) (.lam (.cn .nat) (.lam (.var 3) (.sort 0))))), (.app (.lam (.pi (.lam (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 0))) (.pi (.pi (.sort 2) (.cn .nat)) (.sort 0))) (.lam (.lam (.pi (.cn .zero) (.var 0)) (.cn .nat)) (.cn .zero))), (.app (.pi (.cn .zero) (.pi (.pi (.var 0) (.var 1)) (.app (.sort 0) (.var 1)))) (.lam (.lam (.lam (.cn .nat) (.sort 1)) (.app (.sort 0) (.cn .nat))) (.app (.pi (.var 0) (.cn .zero)) (.var 0)))), (.pi (.pi (.pi (.var 0) (.lam (.cn .nat) (.sort 2))) (.pi (.pi (.sort 0) (.cn .nat)) (.lam (.var 0) (.cn .nat)))) (.cn .nat))])) 0 = (.var 0) := by decide
example : (upSub (imageFn [(.lam (.pi (.app (.app (.sort 1) (.cn .nat)) (.lam (.var 0) (.cn .nat))) (.sort 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.var 0))) (.lam (.cn .nat) (.lam (.var 3) (.sort 0))))), (.app (.lam (.pi (.lam (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 0))) (.pi (.pi (.sort 2) (.cn .nat)) (.sort 0))) (.lam (.lam (.pi (.cn .zero) (.var 0)) (.cn .nat)) (.cn .zero))), (.app (.pi (.cn .zero) (.pi (.pi (.var 0) (.var 1)) (.app (.sort 0) (.var 1)))) (.lam (.lam (.lam (.cn .nat) (.sort 1)) (.app (.sort 0) (.cn .nat))) (.app (.pi (.var 0) (.cn .zero)) (.var 0)))), (.pi (.pi (.pi (.var 0) (.lam (.cn .nat) (.sort 2))) (.pi (.pi (.sort 0) (.cn .nat)) (.lam (.var 0) (.cn .nat)))) (.cn .nat))])) 1 = (.lam (.pi (.app (.app (.sort 1) (.cn .nat)) (.lam (.var 1) (.cn .nat))) (.sort 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.var 0))) (.lam (.cn .nat) (.lam (.var 4) (.sort 0))))) := by decide
example : (upSub (imageFn [(.lam (.pi (.app (.app (.sort 1) (.cn .nat)) (.lam (.var 0) (.cn .nat))) (.sort 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.var 0))) (.lam (.cn .nat) (.lam (.var 3) (.sort 0))))), (.app (.lam (.pi (.lam (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 0))) (.pi (.pi (.sort 2) (.cn .nat)) (.sort 0))) (.lam (.lam (.pi (.cn .zero) (.var 0)) (.cn .nat)) (.cn .zero))), (.app (.pi (.cn .zero) (.pi (.pi (.var 0) (.var 1)) (.app (.sort 0) (.var 1)))) (.lam (.lam (.lam (.cn .nat) (.sort 1)) (.app (.sort 0) (.cn .nat))) (.app (.pi (.var 0) (.cn .zero)) (.var 0)))), (.pi (.pi (.pi (.var 0) (.lam (.cn .nat) (.sort 2))) (.pi (.pi (.sort 0) (.cn .nat)) (.lam (.var 0) (.cn .nat)))) (.cn .nat))])) 2 = (.app (.lam (.pi (.lam (.var 1) (.sort 1)) (.lam (.cn .zero) (.var 0))) (.pi (.pi (.sort 2) (.cn .nat)) (.sort 0))) (.lam (.lam (.pi (.cn .zero) (.var 0)) (.cn .nat)) (.cn .zero))) := by decide
example : (upSub (imageFn [(.lam (.pi (.app (.app (.sort 1) (.cn .nat)) (.lam (.var 0) (.cn .nat))) (.sort 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.var 0))) (.lam (.cn .nat) (.lam (.var 3) (.sort 0))))), (.app (.lam (.pi (.lam (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 0))) (.pi (.pi (.sort 2) (.cn .nat)) (.sort 0))) (.lam (.lam (.pi (.cn .zero) (.var 0)) (.cn .nat)) (.cn .zero))), (.app (.pi (.cn .zero) (.pi (.pi (.var 0) (.var 1)) (.app (.sort 0) (.var 1)))) (.lam (.lam (.lam (.cn .nat) (.sort 1)) (.app (.sort 0) (.cn .nat))) (.app (.pi (.var 0) (.cn .zero)) (.var 0)))), (.pi (.pi (.pi (.var 0) (.lam (.cn .nat) (.sort 2))) (.pi (.pi (.sort 0) (.cn .nat)) (.lam (.var 0) (.cn .nat)))) (.cn .nat))])) 3 = (.app (.pi (.cn .zero) (.pi (.pi (.var 0) (.var 1)) (.app (.sort 0) (.var 1)))) (.lam (.lam (.lam (.cn .nat) (.sort 1)) (.app (.sort 0) (.cn .nat))) (.app (.pi (.var 0) (.cn .zero)) (.var 0)))) := by decide
example : (upSub (imageFn [(.lam (.pi (.app (.app (.sort 1) (.cn .nat)) (.lam (.var 0) (.cn .nat))) (.sort 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.var 0))) (.lam (.cn .nat) (.lam (.var 3) (.sort 0))))), (.app (.lam (.pi (.lam (.var 0) (.sort 1)) (.lam (.cn .zero) (.var 0))) (.pi (.pi (.sort 2) (.cn .nat)) (.sort 0))) (.lam (.lam (.pi (.cn .zero) (.var 0)) (.cn .nat)) (.cn .zero))), (.app (.pi (.cn .zero) (.pi (.pi (.var 0) (.var 1)) (.app (.sort 0) (.var 1)))) (.lam (.lam (.lam (.cn .nat) (.sort 1)) (.app (.sort 0) (.cn .nat))) (.app (.pi (.var 0) (.cn .zero)) (.var 0)))), (.pi (.pi (.pi (.var 0) (.lam (.cn .nat) (.sort 2))) (.pi (.pi (.sort 0) (.cn .nat)) (.lam (.var 0) (.cn .nat)))) (.cn .nat))])) 4 = (.pi (.pi (.pi (.var 1) (.lam (.cn .nat) (.sort 2))) (.pi (.pi (.sort 0) (.cn .nat)) (.lam (.var 0) (.cn .nat)))) (.cn .nat)) := by decide
-- named extension 102/3
example : (upSub (upSub (imageFn [(.cn .nat)]))) 0 = (.var 0) := by decide
example : (upSub (upSub (imageFn [(.cn .nat)]))) 1 = (.var 1) := by decide
example : (upSub (upSub (imageFn [(.cn .nat)]))) 2 = (.cn .nat) := by decide
-- named extension 103/0
example : (upSub (imageFn [(.cn .nat), (.app (.app (.lam (.pi (.var 1) (.cn .nat)) (.app (.cn .zero) (.var 2))) (.lam (.lam (.sort 2) (.var 3)) (.app (.cn .nat) (.cn .nat)))) (.pi (.lam (.app (.cn .nat) (.sort 2)) (.lam (.sort 1) (.cn .zero))) (.cn .zero))), (.lam (.var 0) (.pi (.pi (.lam (.sort 2) (.cn .nat)) (.cn .nat)) (.pi (.app (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.sort 2))))), (.var 3)])) 0 = (.var 0) := by decide
example : (upSub (imageFn [(.cn .nat), (.app (.app (.lam (.pi (.var 1) (.cn .nat)) (.app (.cn .zero) (.var 2))) (.lam (.lam (.sort 2) (.var 3)) (.app (.cn .nat) (.cn .nat)))) (.pi (.lam (.app (.cn .nat) (.sort 2)) (.lam (.sort 1) (.cn .zero))) (.cn .zero))), (.lam (.var 0) (.pi (.pi (.lam (.sort 2) (.cn .nat)) (.cn .nat)) (.pi (.app (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.sort 2))))), (.var 3)])) 1 = (.cn .nat) := by decide
example : (upSub (imageFn [(.cn .nat), (.app (.app (.lam (.pi (.var 1) (.cn .nat)) (.app (.cn .zero) (.var 2))) (.lam (.lam (.sort 2) (.var 3)) (.app (.cn .nat) (.cn .nat)))) (.pi (.lam (.app (.cn .nat) (.sort 2)) (.lam (.sort 1) (.cn .zero))) (.cn .zero))), (.lam (.var 0) (.pi (.pi (.lam (.sort 2) (.cn .nat)) (.cn .nat)) (.pi (.app (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.sort 2))))), (.var 3)])) 2 = (.app (.app (.lam (.pi (.var 2) (.cn .nat)) (.app (.cn .zero) (.var 3))) (.lam (.lam (.sort 2) (.var 4)) (.app (.cn .nat) (.cn .nat)))) (.pi (.lam (.app (.cn .nat) (.sort 2)) (.lam (.sort 1) (.cn .zero))) (.cn .zero))) := by decide
example : (upSub (imageFn [(.cn .nat), (.app (.app (.lam (.pi (.var 1) (.cn .nat)) (.app (.cn .zero) (.var 2))) (.lam (.lam (.sort 2) (.var 3)) (.app (.cn .nat) (.cn .nat)))) (.pi (.lam (.app (.cn .nat) (.sort 2)) (.lam (.sort 1) (.cn .zero))) (.cn .zero))), (.lam (.var 0) (.pi (.pi (.lam (.sort 2) (.cn .nat)) (.cn .nat)) (.pi (.app (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.sort 2))))), (.var 3)])) 3 = (.lam (.var 1) (.pi (.pi (.lam (.sort 2) (.cn .nat)) (.cn .nat)) (.pi (.app (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.sort 2))))) := by decide
example : (upSub (imageFn [(.cn .nat), (.app (.app (.lam (.pi (.var 1) (.cn .nat)) (.app (.cn .zero) (.var 2))) (.lam (.lam (.sort 2) (.var 3)) (.app (.cn .nat) (.cn .nat)))) (.pi (.lam (.app (.cn .nat) (.sort 2)) (.lam (.sort 1) (.cn .zero))) (.cn .zero))), (.lam (.var 0) (.pi (.pi (.lam (.sort 2) (.cn .nat)) (.cn .nat)) (.pi (.app (.cn .zero) (.cn .nat)) (.pi (.cn .zero) (.sort 2))))), (.var 3)])) 4 = (.var 4) := by decide
-- named extension 103/1
example : (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.lam (.cn .zero) (.app (.pi (.app (.sort 1) (.sort 2)) (.pi (.var 1) (.var 2))) (.cn .nat))), (.app (.lam (.cn .zero) (.var 0)) (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.cn .zero)) (.cn .zero))))]))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.lam (.cn .zero) (.app (.pi (.app (.sort 1) (.sort 2)) (.pi (.var 1) (.var 2))) (.cn .nat))), (.app (.lam (.cn .zero) (.var 0)) (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.cn .zero)) (.cn .zero))))]))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.lam (.cn .zero) (.app (.pi (.app (.sort 1) (.sort 2)) (.pi (.var 1) (.var 2))) (.cn .nat))), (.app (.lam (.cn .zero) (.var 0)) (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.cn .zero)) (.cn .zero))))]))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.lam (.cn .zero) (.app (.pi (.app (.sort 1) (.sort 2)) (.pi (.var 1) (.var 2))) (.cn .nat))), (.app (.lam (.cn .zero) (.var 0)) (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.cn .zero)) (.cn .zero))))]))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.lam (.cn .zero) (.app (.pi (.app (.sort 1) (.sort 2)) (.pi (.var 1) (.var 2))) (.cn .nat))), (.app (.lam (.cn .zero) (.var 0)) (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.cn .zero)) (.cn .zero))))]))))) 4 = (.cn .zero) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.lam (.cn .zero) (.app (.pi (.app (.sort 1) (.sort 2)) (.pi (.var 1) (.var 2))) (.cn .nat))), (.app (.lam (.cn .zero) (.var 0)) (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.cn .zero)) (.cn .zero))))]))))) 5 = (.lam (.cn .zero) (.app (.pi (.app (.sort 1) (.sort 2)) (.pi (.var 1) (.var 2))) (.cn .nat))) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.lam (.cn .zero) (.app (.pi (.app (.sort 1) (.sort 2)) (.pi (.var 1) (.var 2))) (.cn .nat))), (.app (.lam (.cn .zero) (.var 0)) (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.cn .zero)) (.cn .zero))))]))))) 6 = (.app (.lam (.cn .zero) (.var 0)) (.lam (.app (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.lam (.lam (.var 0) (.cn .zero)) (.cn .zero)))) := by decide
-- named extension 103/2
example : (imageFn [(.pi (.cn .nat) (.cn .zero)), (.cn .nat)]) 0 = (.pi (.cn .nat) (.cn .zero)) := by decide
example : (imageFn [(.pi (.cn .nat) (.cn .zero)), (.cn .nat)]) 1 = (.cn .nat) := by decide
-- named extension 103/3
example : (upSub (upSub (upSub (upSub (imageFn [(.lam (.sort 2) (.cn .zero)), (.pi (.var 0) (.cn .zero))]))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.lam (.sort 2) (.cn .zero)), (.pi (.var 0) (.cn .zero))]))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.lam (.sort 2) (.cn .zero)), (.pi (.var 0) (.cn .zero))]))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.lam (.sort 2) (.cn .zero)), (.pi (.var 0) (.cn .zero))]))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.lam (.sort 2) (.cn .zero)), (.pi (.var 0) (.cn .zero))]))))) 4 = (.lam (.sort 2) (.cn .zero)) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.lam (.sort 2) (.cn .zero)), (.pi (.var 0) (.cn .zero))]))))) 5 = (.pi (.var 4) (.cn .zero)) := by decide
-- named extension 104/0
example : (imageFn [(.app (.pi (.cn .zero) (.pi (.lam (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 1)))) (.app (.lam (.pi (.var 0) (.var 0)) (.app (.cn .nat) (.var 1))) (.app (.pi (.var 0) (.cn .zero)) (.cn .nat)))), (.pi (.lam (.lam (.pi (.cn .zero) (.sort 0)) (.app (.cn .nat) (.sort 1))) (.lam (.cn .nat) (.app (.cn .nat) (.cn .zero)))) (.var 0)), (.app (.lam (.cn .zero) (.pi (.app (.var 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))) (.lam (.lam (.app (.sort 0) (.cn .nat)) (.pi (.sort 1) (.var 1))) (.var 0)))]) 0 = (.app (.pi (.cn .zero) (.pi (.lam (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 1)))) (.app (.lam (.pi (.var 0) (.var 0)) (.app (.cn .nat) (.var 1))) (.app (.pi (.var 0) (.cn .zero)) (.cn .nat)))) := by decide
example : (imageFn [(.app (.pi (.cn .zero) (.pi (.lam (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 1)))) (.app (.lam (.pi (.var 0) (.var 0)) (.app (.cn .nat) (.var 1))) (.app (.pi (.var 0) (.cn .zero)) (.cn .nat)))), (.pi (.lam (.lam (.pi (.cn .zero) (.sort 0)) (.app (.cn .nat) (.sort 1))) (.lam (.cn .nat) (.app (.cn .nat) (.cn .zero)))) (.var 0)), (.app (.lam (.cn .zero) (.pi (.app (.var 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))) (.lam (.lam (.app (.sort 0) (.cn .nat)) (.pi (.sort 1) (.var 1))) (.var 0)))]) 1 = (.pi (.lam (.lam (.pi (.cn .zero) (.sort 0)) (.app (.cn .nat) (.sort 1))) (.lam (.cn .nat) (.app (.cn .nat) (.cn .zero)))) (.var 0)) := by decide
example : (imageFn [(.app (.pi (.cn .zero) (.pi (.lam (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 1)))) (.app (.lam (.pi (.var 0) (.var 0)) (.app (.cn .nat) (.var 1))) (.app (.pi (.var 0) (.cn .zero)) (.cn .nat)))), (.pi (.lam (.lam (.pi (.cn .zero) (.sort 0)) (.app (.cn .nat) (.sort 1))) (.lam (.cn .nat) (.app (.cn .nat) (.cn .zero)))) (.var 0)), (.app (.lam (.cn .zero) (.pi (.app (.var 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))) (.lam (.lam (.app (.sort 0) (.cn .nat)) (.pi (.sort 1) (.var 1))) (.var 0)))]) 2 = (.app (.lam (.cn .zero) (.pi (.app (.var 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))) (.lam (.lam (.app (.sort 0) (.cn .nat)) (.pi (.sort 1) (.var 1))) (.var 0))) := by decide
-- named extension 104/1
example : (upSub (imageFn [(.cn .zero)])) 0 = (.var 0) := by decide
example : (upSub (imageFn [(.cn .zero)])) 1 = (.cn .zero) := by decide
-- named extension 104/2
example : (upSub (upSub (upSub (imageFn [(.sort 2), (.pi (.pi (.cn .nat) (.var 0)) (.pi (.app (.pi (.sort 0) (.sort 2)) (.pi (.sort 0) (.cn .nat))) (.sort 1))), (.app (.app (.pi (.pi (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.cn .nat)) (.app (.cn .zero) (.pi (.app (.cn .nat) (.cn .nat)) (.app (.sort 2) (.var 0)))))])))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (imageFn [(.sort 2), (.pi (.pi (.cn .nat) (.var 0)) (.pi (.app (.pi (.sort 0) (.sort 2)) (.pi (.sort 0) (.cn .nat))) (.sort 1))), (.app (.app (.pi (.pi (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.cn .nat)) (.app (.cn .zero) (.pi (.app (.cn .nat) (.cn .nat)) (.app (.sort 2) (.var 0)))))])))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (imageFn [(.sort 2), (.pi (.pi (.cn .nat) (.var 0)) (.pi (.app (.pi (.sort 0) (.sort 2)) (.pi (.sort 0) (.cn .nat))) (.sort 1))), (.app (.app (.pi (.pi (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.cn .nat)) (.app (.cn .zero) (.pi (.app (.cn .nat) (.cn .nat)) (.app (.sort 2) (.var 0)))))])))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (imageFn [(.sort 2), (.pi (.pi (.cn .nat) (.var 0)) (.pi (.app (.pi (.sort 0) (.sort 2)) (.pi (.sort 0) (.cn .nat))) (.sort 1))), (.app (.app (.pi (.pi (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.cn .nat)) (.app (.cn .zero) (.pi (.app (.cn .nat) (.cn .nat)) (.app (.sort 2) (.var 0)))))])))) 3 = (.sort 2) := by decide
example : (upSub (upSub (upSub (imageFn [(.sort 2), (.pi (.pi (.cn .nat) (.var 0)) (.pi (.app (.pi (.sort 0) (.sort 2)) (.pi (.sort 0) (.cn .nat))) (.sort 1))), (.app (.app (.pi (.pi (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.cn .nat)) (.app (.cn .zero) (.pi (.app (.cn .nat) (.cn .nat)) (.app (.sort 2) (.var 0)))))])))) 4 = (.pi (.pi (.cn .nat) (.var 0)) (.pi (.app (.pi (.sort 0) (.sort 2)) (.pi (.sort 0) (.cn .nat))) (.sort 1))) := by decide
example : (upSub (upSub (upSub (imageFn [(.sort 2), (.pi (.pi (.cn .nat) (.var 0)) (.pi (.app (.pi (.sort 0) (.sort 2)) (.pi (.sort 0) (.cn .nat))) (.sort 1))), (.app (.app (.pi (.pi (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.cn .nat)) (.app (.cn .zero) (.pi (.app (.cn .nat) (.cn .nat)) (.app (.sort 2) (.var 0)))))])))) 5 = (.app (.app (.pi (.pi (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.cn .nat)) (.app (.cn .zero) (.pi (.app (.cn .nat) (.cn .nat)) (.app (.sort 2) (.var 0))))) := by decide
-- named extension 104/3
example : (upSub (imageFn [(.app (.cn .zero) (.lam (.var 0) (.sort 0))), (.sort 0), (.app (.pi (.pi (.app (.sort 0) (.sort 1)) (.app (.var 0) (.sort 2))) (.app (.lam (.sort 0) (.var 0)) (.app (.sort 2) (.cn .zero)))) (.app (.cn .nat) (.sort 0)))])) 0 = (.var 0) := by decide
example : (upSub (imageFn [(.app (.cn .zero) (.lam (.var 0) (.sort 0))), (.sort 0), (.app (.pi (.pi (.app (.sort 0) (.sort 1)) (.app (.var 0) (.sort 2))) (.app (.lam (.sort 0) (.var 0)) (.app (.sort 2) (.cn .zero)))) (.app (.cn .nat) (.sort 0)))])) 1 = (.app (.cn .zero) (.lam (.var 1) (.sort 0))) := by decide
example : (upSub (imageFn [(.app (.cn .zero) (.lam (.var 0) (.sort 0))), (.sort 0), (.app (.pi (.pi (.app (.sort 0) (.sort 1)) (.app (.var 0) (.sort 2))) (.app (.lam (.sort 0) (.var 0)) (.app (.sort 2) (.cn .zero)))) (.app (.cn .nat) (.sort 0)))])) 2 = (.sort 0) := by decide
example : (upSub (imageFn [(.app (.cn .zero) (.lam (.var 0) (.sort 0))), (.sort 0), (.app (.pi (.pi (.app (.sort 0) (.sort 1)) (.app (.var 0) (.sort 2))) (.app (.lam (.sort 0) (.var 0)) (.app (.sort 2) (.cn .zero)))) (.app (.cn .nat) (.sort 0)))])) 3 = (.app (.pi (.pi (.app (.sort 0) (.sort 1)) (.app (.var 0) (.sort 2))) (.app (.lam (.sort 0) (.var 0)) (.app (.sort 2) (.cn .zero)))) (.app (.cn .nat) (.sort 0))) := by decide
-- named extension 105/0
example : (imageFn [(.lam (.lam (.app (.app (.cn .zero) (.var 2)) (.var 1)) (.var 2)) (.cn .nat)), (.lam (.app (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.var 2) (.cn .zero)))) (.pi (.var 2) (.cn .zero))), (.cn .zero)]) 0 = (.lam (.lam (.app (.app (.cn .zero) (.var 2)) (.var 1)) (.var 2)) (.cn .nat)) := by decide
example : (imageFn [(.lam (.lam (.app (.app (.cn .zero) (.var 2)) (.var 1)) (.var 2)) (.cn .nat)), (.lam (.app (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.var 2) (.cn .zero)))) (.pi (.var 2) (.cn .zero))), (.cn .zero)]) 1 = (.lam (.app (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.var 2) (.cn .zero)))) (.pi (.var 2) (.cn .zero))) := by decide
example : (imageFn [(.lam (.lam (.app (.app (.cn .zero) (.var 2)) (.var 1)) (.var 2)) (.cn .nat)), (.lam (.app (.pi (.lam (.sort 1) (.cn .zero)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.var 2) (.cn .zero)))) (.pi (.var 2) (.cn .zero))), (.cn .zero)]) 2 = (.cn .zero) := by decide
-- named extension 105/1
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.sort 0), (.lam (.pi (.sort 2) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.cn .zero)), (.lam (.pi (.lam (.cn .zero) (.app (.var 0) (.sort 0))) (.app (.var 0) (.app (.cn .zero) (.cn .nat)))) (.cn .nat))])))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.sort 0), (.lam (.pi (.sort 2) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.cn .zero)), (.lam (.pi (.lam (.cn .zero) (.app (.var 0) (.sort 0))) (.app (.var 0) (.app (.cn .zero) (.cn .nat)))) (.cn .nat))])))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.sort 0), (.lam (.pi (.sort 2) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.cn .zero)), (.lam (.pi (.lam (.cn .zero) (.app (.var 0) (.sort 0))) (.app (.var 0) (.app (.cn .zero) (.cn .nat)))) (.cn .nat))])))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.sort 0), (.lam (.pi (.sort 2) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.cn .zero)), (.lam (.pi (.lam (.cn .zero) (.app (.var 0) (.sort 0))) (.app (.var 0) (.app (.cn .zero) (.cn .nat)))) (.cn .nat))])))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.sort 0), (.lam (.pi (.sort 2) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.cn .zero)), (.lam (.pi (.lam (.cn .zero) (.app (.var 0) (.sort 0))) (.app (.var 0) (.app (.cn .zero) (.cn .nat)))) (.cn .nat))])))))) 4 = (.var 4) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.sort 0), (.lam (.pi (.sort 2) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.cn .zero)), (.lam (.pi (.lam (.cn .zero) (.app (.var 0) (.sort 0))) (.app (.var 0) (.app (.cn .zero) (.cn .nat)))) (.cn .nat))])))))) 5 = (.sort 0) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.sort 0), (.lam (.pi (.sort 2) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.cn .zero)), (.lam (.pi (.lam (.cn .zero) (.app (.var 0) (.sort 0))) (.app (.var 0) (.app (.cn .zero) (.cn .nat)))) (.cn .nat))])))))) 6 = (.lam (.pi (.sort 2) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.cn .zero)) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.sort 0), (.lam (.pi (.sort 2) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.cn .zero)), (.lam (.pi (.lam (.cn .zero) (.app (.var 0) (.sort 0))) (.app (.var 0) (.app (.cn .zero) (.cn .nat)))) (.cn .nat))])))))) 7 = (.lam (.pi (.lam (.cn .zero) (.app (.var 0) (.sort 0))) (.app (.var 0) (.app (.cn .zero) (.cn .nat)))) (.cn .nat)) := by decide
-- named extension 105/2
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.var 0), (.cn .zero), (.pi (.lam (.cn .zero) (.app (.app (.var 1) (.sort 0)) (.app (.sort 0) (.cn .nat)))) (.lam (.app (.var 0) (.pi (.sort 2) (.sort 2))) (.app (.lam (.cn .zero) (.var 1)) (.sort 1))))])))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.var 0), (.cn .zero), (.pi (.lam (.cn .zero) (.app (.app (.var 1) (.sort 0)) (.app (.sort 0) (.cn .nat)))) (.lam (.app (.var 0) (.pi (.sort 2) (.sort 2))) (.app (.lam (.cn .zero) (.var 1)) (.sort 1))))])))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.var 0), (.cn .zero), (.pi (.lam (.cn .zero) (.app (.app (.var 1) (.sort 0)) (.app (.sort 0) (.cn .nat)))) (.lam (.app (.var 0) (.pi (.sort 2) (.sort 2))) (.app (.lam (.cn .zero) (.var 1)) (.sort 1))))])))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.var 0), (.cn .zero), (.pi (.lam (.cn .zero) (.app (.app (.var 1) (.sort 0)) (.app (.sort 0) (.cn .nat)))) (.lam (.app (.var 0) (.pi (.sort 2) (.sort 2))) (.app (.lam (.cn .zero) (.var 1)) (.sort 1))))])))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.var 0), (.cn .zero), (.pi (.lam (.cn .zero) (.app (.app (.var 1) (.sort 0)) (.app (.sort 0) (.cn .nat)))) (.lam (.app (.var 0) (.pi (.sort 2) (.sort 2))) (.app (.lam (.cn .zero) (.var 1)) (.sort 1))))])))))) 4 = (.var 4) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.var 0), (.cn .zero), (.pi (.lam (.cn .zero) (.app (.app (.var 1) (.sort 0)) (.app (.sort 0) (.cn .nat)))) (.lam (.app (.var 0) (.pi (.sort 2) (.sort 2))) (.app (.lam (.cn .zero) (.var 1)) (.sort 1))))])))))) 5 = (.var 5) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.var 0), (.cn .zero), (.pi (.lam (.cn .zero) (.app (.app (.var 1) (.sort 0)) (.app (.sort 0) (.cn .nat)))) (.lam (.app (.var 0) (.pi (.sort 2) (.sort 2))) (.app (.lam (.cn .zero) (.var 1)) (.sort 1))))])))))) 6 = (.cn .zero) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.var 0), (.cn .zero), (.pi (.lam (.cn .zero) (.app (.app (.var 1) (.sort 0)) (.app (.sort 0) (.cn .nat)))) (.lam (.app (.var 0) (.pi (.sort 2) (.sort 2))) (.app (.lam (.cn .zero) (.var 1)) (.sort 1))))])))))) 7 = (.pi (.lam (.cn .zero) (.app (.app (.var 6) (.sort 0)) (.app (.sort 0) (.cn .nat)))) (.lam (.app (.var 0) (.pi (.sort 2) (.sort 2))) (.app (.lam (.cn .zero) (.var 1)) (.sort 1)))) := by decide
-- named extension 105/3
example : (upSub (upSub (upSub (imageFn [(.pi (.app (.app (.app (.cn .zero) (.cn .zero)) (.cn .zero)) (.pi (.pi (.sort 0) (.sort 0)) (.lam (.sort 1) (.var 2)))) (.lam (.lam (.cn .nat) (.pi (.cn .nat) (.cn .zero))) (.cn .nat))), (.pi (.lam (.app (.lam (.var 2) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.cn .zero)) (.app (.cn .zero) (.lam (.lam (.cn .nat) (.var 2)) (.var 2)))), (.pi (.lam (.cn .zero) (.var 0)) (.pi (.var 2) (.lam (.var 1) (.cn .nat))))])))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (imageFn [(.pi (.app (.app (.app (.cn .zero) (.cn .zero)) (.cn .zero)) (.pi (.pi (.sort 0) (.sort 0)) (.lam (.sort 1) (.var 2)))) (.lam (.lam (.cn .nat) (.pi (.cn .nat) (.cn .zero))) (.cn .nat))), (.pi (.lam (.app (.lam (.var 2) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.cn .zero)) (.app (.cn .zero) (.lam (.lam (.cn .nat) (.var 2)) (.var 2)))), (.pi (.lam (.cn .zero) (.var 0)) (.pi (.var 2) (.lam (.var 1) (.cn .nat))))])))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (imageFn [(.pi (.app (.app (.app (.cn .zero) (.cn .zero)) (.cn .zero)) (.pi (.pi (.sort 0) (.sort 0)) (.lam (.sort 1) (.var 2)))) (.lam (.lam (.cn .nat) (.pi (.cn .nat) (.cn .zero))) (.cn .nat))), (.pi (.lam (.app (.lam (.var 2) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.cn .zero)) (.app (.cn .zero) (.lam (.lam (.cn .nat) (.var 2)) (.var 2)))), (.pi (.lam (.cn .zero) (.var 0)) (.pi (.var 2) (.lam (.var 1) (.cn .nat))))])))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (imageFn [(.pi (.app (.app (.app (.cn .zero) (.cn .zero)) (.cn .zero)) (.pi (.pi (.sort 0) (.sort 0)) (.lam (.sort 1) (.var 2)))) (.lam (.lam (.cn .nat) (.pi (.cn .nat) (.cn .zero))) (.cn .nat))), (.pi (.lam (.app (.lam (.var 2) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.cn .zero)) (.app (.cn .zero) (.lam (.lam (.cn .nat) (.var 2)) (.var 2)))), (.pi (.lam (.cn .zero) (.var 0)) (.pi (.var 2) (.lam (.var 1) (.cn .nat))))])))) 3 = (.pi (.app (.app (.app (.cn .zero) (.cn .zero)) (.cn .zero)) (.pi (.pi (.sort 0) (.sort 0)) (.lam (.sort 1) (.var 5)))) (.lam (.lam (.cn .nat) (.pi (.cn .nat) (.cn .zero))) (.cn .nat))) := by decide
example : (upSub (upSub (upSub (imageFn [(.pi (.app (.app (.app (.cn .zero) (.cn .zero)) (.cn .zero)) (.pi (.pi (.sort 0) (.sort 0)) (.lam (.sort 1) (.var 2)))) (.lam (.lam (.cn .nat) (.pi (.cn .nat) (.cn .zero))) (.cn .nat))), (.pi (.lam (.app (.lam (.var 2) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.cn .zero)) (.app (.cn .zero) (.lam (.lam (.cn .nat) (.var 2)) (.var 2)))), (.pi (.lam (.cn .zero) (.var 0)) (.pi (.var 2) (.lam (.var 1) (.cn .nat))))])))) 4 = (.pi (.lam (.app (.lam (.var 5) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.cn .zero)) (.app (.cn .zero) (.lam (.lam (.cn .nat) (.var 5)) (.var 5)))) := by decide
example : (upSub (upSub (upSub (imageFn [(.pi (.app (.app (.app (.cn .zero) (.cn .zero)) (.cn .zero)) (.pi (.pi (.sort 0) (.sort 0)) (.lam (.sort 1) (.var 2)))) (.lam (.lam (.cn .nat) (.pi (.cn .nat) (.cn .zero))) (.cn .nat))), (.pi (.lam (.app (.lam (.var 2) (.cn .nat)) (.lam (.cn .zero) (.cn .nat))) (.cn .zero)) (.app (.cn .zero) (.lam (.lam (.cn .nat) (.var 2)) (.var 2)))), (.pi (.lam (.cn .zero) (.var 0)) (.pi (.var 2) (.lam (.var 1) (.cn .nat))))])))) 5 = (.pi (.lam (.cn .zero) (.var 0)) (.pi (.var 5) (.lam (.var 1) (.cn .nat)))) := by decide
-- named extension 106/0
example : (upSub (imageFn [(.app (.lam (.lam (.pi (.sort 0) (.cn .nat)) (.pi (.cn .zero) (.var 1))) (.lam (.app (.cn .nat) (.sort 1)) (.app (.sort 1) (.sort 0)))) (.pi (.cn .nat) (.app (.lam (.cn .zero) (.cn .nat)) (.pi (.cn .nat) (.sort 2)))))])) 0 = (.var 0) := by decide
example : (upSub (imageFn [(.app (.lam (.lam (.pi (.sort 0) (.cn .nat)) (.pi (.cn .zero) (.var 1))) (.lam (.app (.cn .nat) (.sort 1)) (.app (.sort 1) (.sort 0)))) (.pi (.cn .nat) (.app (.lam (.cn .zero) (.cn .nat)) (.pi (.cn .nat) (.sort 2)))))])) 1 = (.app (.lam (.lam (.pi (.sort 0) (.cn .nat)) (.pi (.cn .zero) (.var 1))) (.lam (.app (.cn .nat) (.sort 1)) (.app (.sort 1) (.sort 0)))) (.pi (.cn .nat) (.app (.lam (.cn .zero) (.cn .nat)) (.pi (.cn .nat) (.sort 2))))) := by decide
-- named extension 106/1
example : (imageFn [(.sort 2), (.lam (.lam (.app (.lam (.sort 2) (.sort 1)) (.lam (.sort 2) (.var 1))) (.pi (.lam (.var 2) (.var 0)) (.pi (.sort 0) (.var 3)))) (.cn .zero)), (.var 1), (.pi (.pi (.app (.pi (.var 0) (.sort 2)) (.var 0)) (.app (.app (.var 1) (.var 0)) (.var 0))) (.app (.sort 1) (.lam (.app (.var 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))))]) 0 = (.sort 2) := by decide
example : (imageFn [(.sort 2), (.lam (.lam (.app (.lam (.sort 2) (.sort 1)) (.lam (.sort 2) (.var 1))) (.pi (.lam (.var 2) (.var 0)) (.pi (.sort 0) (.var 3)))) (.cn .zero)), (.var 1), (.pi (.pi (.app (.pi (.var 0) (.sort 2)) (.var 0)) (.app (.app (.var 1) (.var 0)) (.var 0))) (.app (.sort 1) (.lam (.app (.var 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))))]) 1 = (.lam (.lam (.app (.lam (.sort 2) (.sort 1)) (.lam (.sort 2) (.var 1))) (.pi (.lam (.var 2) (.var 0)) (.pi (.sort 0) (.var 3)))) (.cn .zero)) := by decide
example : (imageFn [(.sort 2), (.lam (.lam (.app (.lam (.sort 2) (.sort 1)) (.lam (.sort 2) (.var 1))) (.pi (.lam (.var 2) (.var 0)) (.pi (.sort 0) (.var 3)))) (.cn .zero)), (.var 1), (.pi (.pi (.app (.pi (.var 0) (.sort 2)) (.var 0)) (.app (.app (.var 1) (.var 0)) (.var 0))) (.app (.sort 1) (.lam (.app (.var 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))))]) 2 = (.var 1) := by decide
example : (imageFn [(.sort 2), (.lam (.lam (.app (.lam (.sort 2) (.sort 1)) (.lam (.sort 2) (.var 1))) (.pi (.lam (.var 2) (.var 0)) (.pi (.sort 0) (.var 3)))) (.cn .zero)), (.var 1), (.pi (.pi (.app (.pi (.var 0) (.sort 2)) (.var 0)) (.app (.app (.var 1) (.var 0)) (.var 0))) (.app (.sort 1) (.lam (.app (.var 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))))]) 3 = (.pi (.pi (.app (.pi (.var 0) (.sort 2)) (.var 0)) (.app (.app (.var 1) (.var 0)) (.var 0))) (.app (.sort 1) (.lam (.app (.var 0) (.cn .zero)) (.app (.cn .nat) (.cn .nat))))) := by decide
-- named extension 106/2
example : (upSub (upSub (upSub (upSub (imageFn [(.sort 2), (.pi (.sort 2) (.pi (.lam (.cn .nat) (.app (.cn .zero) (.cn .nat))) (.cn .nat))), (.pi (.var 0) (.lam (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.pi (.cn .zero) (.cn .zero)) (.pi (.var 2) (.var 3)))))]))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.sort 2), (.pi (.sort 2) (.pi (.lam (.cn .nat) (.app (.cn .zero) (.cn .nat))) (.cn .nat))), (.pi (.var 0) (.lam (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.pi (.cn .zero) (.cn .zero)) (.pi (.var 2) (.var 3)))))]))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.sort 2), (.pi (.sort 2) (.pi (.lam (.cn .nat) (.app (.cn .zero) (.cn .nat))) (.cn .nat))), (.pi (.var 0) (.lam (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.pi (.cn .zero) (.cn .zero)) (.pi (.var 2) (.var 3)))))]))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.sort 2), (.pi (.sort 2) (.pi (.lam (.cn .nat) (.app (.cn .zero) (.cn .nat))) (.cn .nat))), (.pi (.var 0) (.lam (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.pi (.cn .zero) (.cn .zero)) (.pi (.var 2) (.var 3)))))]))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.sort 2), (.pi (.sort 2) (.pi (.lam (.cn .nat) (.app (.cn .zero) (.cn .nat))) (.cn .nat))), (.pi (.var 0) (.lam (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.pi (.cn .zero) (.cn .zero)) (.pi (.var 2) (.var 3)))))]))))) 4 = (.sort 2) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.sort 2), (.pi (.sort 2) (.pi (.lam (.cn .nat) (.app (.cn .zero) (.cn .nat))) (.cn .nat))), (.pi (.var 0) (.lam (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.pi (.cn .zero) (.cn .zero)) (.pi (.var 2) (.var 3)))))]))))) 5 = (.pi (.sort 2) (.pi (.lam (.cn .nat) (.app (.cn .zero) (.cn .nat))) (.cn .nat))) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.sort 2), (.pi (.sort 2) (.pi (.lam (.cn .nat) (.app (.cn .zero) (.cn .nat))) (.cn .nat))), (.pi (.var 0) (.lam (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.pi (.cn .zero) (.cn .zero)) (.pi (.var 2) (.var 3)))))]))))) 6 = (.pi (.var 4) (.lam (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.sort 2) (.cn .zero))) (.pi (.pi (.cn .zero) (.cn .zero)) (.pi (.var 2) (.var 3))))) := by decide
-- named extension 106/3
example : (upSub (imageFn [(.cn .zero), (.app (.pi (.lam (.pi (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.app (.var 4) (.var 0)) (.lam (.var 2) (.var 0)))) (.pi (.app (.pi (.cn .nat) (.sort 0)) (.pi (.cn .nat) (.var 4))) (.lam (.pi (.var 3) (.var 4)) (.app (.cn .nat) (.cn .nat)))))])) 0 = (.var 0) := by decide
example : (upSub (imageFn [(.cn .zero), (.app (.pi (.lam (.pi (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.app (.var 4) (.var 0)) (.lam (.var 2) (.var 0)))) (.pi (.app (.pi (.cn .nat) (.sort 0)) (.pi (.cn .nat) (.var 4))) (.lam (.pi (.var 3) (.var 4)) (.app (.cn .nat) (.cn .nat)))))])) 1 = (.cn .zero) := by decide
example : (upSub (imageFn [(.cn .zero), (.app (.pi (.lam (.pi (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.app (.var 4) (.var 0)) (.lam (.var 2) (.var 0)))) (.pi (.app (.pi (.cn .nat) (.sort 0)) (.pi (.cn .nat) (.var 4))) (.lam (.pi (.var 3) (.var 4)) (.app (.cn .nat) (.cn .nat)))))])) 2 = (.app (.pi (.lam (.pi (.sort 1) (.cn .zero)) (.cn .nat)) (.app (.app (.var 5) (.var 0)) (.lam (.var 3) (.var 0)))) (.pi (.app (.pi (.cn .nat) (.sort 0)) (.pi (.cn .nat) (.var 5))) (.lam (.pi (.var 4) (.var 5)) (.app (.cn .nat) (.cn .nat))))) := by decide
-- named extension 107/0
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .nat) (.pi (.pi (.cn .zero) (.cn .nat)) (.sort 2))) (.pi (.pi (.sort 0) (.app (.var 0) (.sort 0))) (.lam (.app (.cn .zero) (.var 0)) (.sort 2)))), (.pi (.app (.pi (.var 0) (.app (.cn .nat) (.sort 0))) (.pi (.lam (.cn .zero) (.cn .nat)) (.app (.sort 1) (.cn .nat)))) (.cn .nat)), (.pi (.pi (.cn .nat) (.lam (.lam (.var 0) (.cn .nat)) (.app (.sort 0) (.var 1)))) (.lam (.cn .zero) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.pi (.pi (.app (.pi (.cn .zero) (.var 1)) (.lam (.var 0) (.sort 1))) (.lam (.lam (.sort 1) (.sort 2)) (.lam (.sort 0) (.sort 2)))) (.pi (.lam (.pi (.sort 0) (.cn .zero)) (.app (.cn .zero) (.var 1))) (.lam (.pi (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .nat)))))])))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .nat) (.pi (.pi (.cn .zero) (.cn .nat)) (.sort 2))) (.pi (.pi (.sort 0) (.app (.var 0) (.sort 0))) (.lam (.app (.cn .zero) (.var 0)) (.sort 2)))), (.pi (.app (.pi (.var 0) (.app (.cn .nat) (.sort 0))) (.pi (.lam (.cn .zero) (.cn .nat)) (.app (.sort 1) (.cn .nat)))) (.cn .nat)), (.pi (.pi (.cn .nat) (.lam (.lam (.var 0) (.cn .nat)) (.app (.sort 0) (.var 1)))) (.lam (.cn .zero) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.pi (.pi (.app (.pi (.cn .zero) (.var 1)) (.lam (.var 0) (.sort 1))) (.lam (.lam (.sort 1) (.sort 2)) (.lam (.sort 0) (.sort 2)))) (.pi (.lam (.pi (.sort 0) (.cn .zero)) (.app (.cn .zero) (.var 1))) (.lam (.pi (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .nat)))))])))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .nat) (.pi (.pi (.cn .zero) (.cn .nat)) (.sort 2))) (.pi (.pi (.sort 0) (.app (.var 0) (.sort 0))) (.lam (.app (.cn .zero) (.var 0)) (.sort 2)))), (.pi (.app (.pi (.var 0) (.app (.cn .nat) (.sort 0))) (.pi (.lam (.cn .zero) (.cn .nat)) (.app (.sort 1) (.cn .nat)))) (.cn .nat)), (.pi (.pi (.cn .nat) (.lam (.lam (.var 0) (.cn .nat)) (.app (.sort 0) (.var 1)))) (.lam (.cn .zero) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.pi (.pi (.app (.pi (.cn .zero) (.var 1)) (.lam (.var 0) (.sort 1))) (.lam (.lam (.sort 1) (.sort 2)) (.lam (.sort 0) (.sort 2)))) (.pi (.lam (.pi (.sort 0) (.cn .zero)) (.app (.cn .zero) (.var 1))) (.lam (.pi (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .nat)))))])))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .nat) (.pi (.pi (.cn .zero) (.cn .nat)) (.sort 2))) (.pi (.pi (.sort 0) (.app (.var 0) (.sort 0))) (.lam (.app (.cn .zero) (.var 0)) (.sort 2)))), (.pi (.app (.pi (.var 0) (.app (.cn .nat) (.sort 0))) (.pi (.lam (.cn .zero) (.cn .nat)) (.app (.sort 1) (.cn .nat)))) (.cn .nat)), (.pi (.pi (.cn .nat) (.lam (.lam (.var 0) (.cn .nat)) (.app (.sort 0) (.var 1)))) (.lam (.cn .zero) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.pi (.pi (.app (.pi (.cn .zero) (.var 1)) (.lam (.var 0) (.sort 1))) (.lam (.lam (.sort 1) (.sort 2)) (.lam (.sort 0) (.sort 2)))) (.pi (.lam (.pi (.sort 0) (.cn .zero)) (.app (.cn .zero) (.var 1))) (.lam (.pi (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .nat)))))])))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .nat) (.pi (.pi (.cn .zero) (.cn .nat)) (.sort 2))) (.pi (.pi (.sort 0) (.app (.var 0) (.sort 0))) (.lam (.app (.cn .zero) (.var 0)) (.sort 2)))), (.pi (.app (.pi (.var 0) (.app (.cn .nat) (.sort 0))) (.pi (.lam (.cn .zero) (.cn .nat)) (.app (.sort 1) (.cn .nat)))) (.cn .nat)), (.pi (.pi (.cn .nat) (.lam (.lam (.var 0) (.cn .nat)) (.app (.sort 0) (.var 1)))) (.lam (.cn .zero) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.pi (.pi (.app (.pi (.cn .zero) (.var 1)) (.lam (.var 0) (.sort 1))) (.lam (.lam (.sort 1) (.sort 2)) (.lam (.sort 0) (.sort 2)))) (.pi (.lam (.pi (.sort 0) (.cn .zero)) (.app (.cn .zero) (.var 1))) (.lam (.pi (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .nat)))))])))))) 4 = (.var 4) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .nat) (.pi (.pi (.cn .zero) (.cn .nat)) (.sort 2))) (.pi (.pi (.sort 0) (.app (.var 0) (.sort 0))) (.lam (.app (.cn .zero) (.var 0)) (.sort 2)))), (.pi (.app (.pi (.var 0) (.app (.cn .nat) (.sort 0))) (.pi (.lam (.cn .zero) (.cn .nat)) (.app (.sort 1) (.cn .nat)))) (.cn .nat)), (.pi (.pi (.cn .nat) (.lam (.lam (.var 0) (.cn .nat)) (.app (.sort 0) (.var 1)))) (.lam (.cn .zero) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.pi (.pi (.app (.pi (.cn .zero) (.var 1)) (.lam (.var 0) (.sort 1))) (.lam (.lam (.sort 1) (.sort 2)) (.lam (.sort 0) (.sort 2)))) (.pi (.lam (.pi (.sort 0) (.cn .zero)) (.app (.cn .zero) (.var 1))) (.lam (.pi (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .nat)))))])))))) 5 = (.pi (.lam (.cn .nat) (.pi (.pi (.cn .zero) (.cn .nat)) (.sort 2))) (.pi (.pi (.sort 0) (.app (.var 0) (.sort 0))) (.lam (.app (.cn .zero) (.var 0)) (.sort 2)))) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .nat) (.pi (.pi (.cn .zero) (.cn .nat)) (.sort 2))) (.pi (.pi (.sort 0) (.app (.var 0) (.sort 0))) (.lam (.app (.cn .zero) (.var 0)) (.sort 2)))), (.pi (.app (.pi (.var 0) (.app (.cn .nat) (.sort 0))) (.pi (.lam (.cn .zero) (.cn .nat)) (.app (.sort 1) (.cn .nat)))) (.cn .nat)), (.pi (.pi (.cn .nat) (.lam (.lam (.var 0) (.cn .nat)) (.app (.sort 0) (.var 1)))) (.lam (.cn .zero) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.pi (.pi (.app (.pi (.cn .zero) (.var 1)) (.lam (.var 0) (.sort 1))) (.lam (.lam (.sort 1) (.sort 2)) (.lam (.sort 0) (.sort 2)))) (.pi (.lam (.pi (.sort 0) (.cn .zero)) (.app (.cn .zero) (.var 1))) (.lam (.pi (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .nat)))))])))))) 6 = (.pi (.app (.pi (.var 5) (.app (.cn .nat) (.sort 0))) (.pi (.lam (.cn .zero) (.cn .nat)) (.app (.sort 1) (.cn .nat)))) (.cn .nat)) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .nat) (.pi (.pi (.cn .zero) (.cn .nat)) (.sort 2))) (.pi (.pi (.sort 0) (.app (.var 0) (.sort 0))) (.lam (.app (.cn .zero) (.var 0)) (.sort 2)))), (.pi (.app (.pi (.var 0) (.app (.cn .nat) (.sort 0))) (.pi (.lam (.cn .zero) (.cn .nat)) (.app (.sort 1) (.cn .nat)))) (.cn .nat)), (.pi (.pi (.cn .nat) (.lam (.lam (.var 0) (.cn .nat)) (.app (.sort 0) (.var 1)))) (.lam (.cn .zero) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.pi (.pi (.app (.pi (.cn .zero) (.var 1)) (.lam (.var 0) (.sort 1))) (.lam (.lam (.sort 1) (.sort 2)) (.lam (.sort 0) (.sort 2)))) (.pi (.lam (.pi (.sort 0) (.cn .zero)) (.app (.cn .zero) (.var 1))) (.lam (.pi (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .nat)))))])))))) 7 = (.pi (.pi (.cn .nat) (.lam (.lam (.var 0) (.cn .nat)) (.app (.sort 0) (.var 1)))) (.lam (.cn .zero) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .nat) (.pi (.pi (.cn .zero) (.cn .nat)) (.sort 2))) (.pi (.pi (.sort 0) (.app (.var 0) (.sort 0))) (.lam (.app (.cn .zero) (.var 0)) (.sort 2)))), (.pi (.app (.pi (.var 0) (.app (.cn .nat) (.sort 0))) (.pi (.lam (.cn .zero) (.cn .nat)) (.app (.sort 1) (.cn .nat)))) (.cn .nat)), (.pi (.pi (.cn .nat) (.lam (.lam (.var 0) (.cn .nat)) (.app (.sort 0) (.var 1)))) (.lam (.cn .zero) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))), (.pi (.pi (.app (.pi (.cn .zero) (.var 1)) (.lam (.var 0) (.sort 1))) (.lam (.lam (.sort 1) (.sort 2)) (.lam (.sort 0) (.sort 2)))) (.pi (.lam (.pi (.sort 0) (.cn .zero)) (.app (.cn .zero) (.var 1))) (.lam (.pi (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .nat)))))])))))) 8 = (.pi (.pi (.app (.pi (.cn .zero) (.var 6)) (.lam (.var 5) (.sort 1))) (.lam (.lam (.sort 1) (.sort 2)) (.lam (.sort 0) (.sort 2)))) (.pi (.lam (.pi (.sort 0) (.cn .zero)) (.app (.cn .zero) (.var 1))) (.lam (.pi (.sort 2) (.sort 1)) (.lam (.sort 2) (.cn .nat))))) := by decide
-- named extension 107/1
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.pi (.sort 2) (.pi (.sort 0) (.pi (.app (.cn .zero) (.cn .zero)) (.sort 1)))), (.lam (.cn .nat) (.lam (.lam (.lam (.var 1) (.var 4)) (.app (.cn .nat) (.var 1))) (.lam (.pi (.cn .nat) (.var 2)) (.app (.cn .nat) (.var 0)))))])))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.pi (.sort 2) (.pi (.sort 0) (.pi (.app (.cn .zero) (.cn .zero)) (.sort 1)))), (.lam (.cn .nat) (.lam (.lam (.lam (.var 1) (.var 4)) (.app (.cn .nat) (.var 1))) (.lam (.pi (.cn .nat) (.var 2)) (.app (.cn .nat) (.var 0)))))])))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.pi (.sort 2) (.pi (.sort 0) (.pi (.app (.cn .zero) (.cn .zero)) (.sort 1)))), (.lam (.cn .nat) (.lam (.lam (.lam (.var 1) (.var 4)) (.app (.cn .nat) (.var 1))) (.lam (.pi (.cn .nat) (.var 2)) (.app (.cn .nat) (.var 0)))))])))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.pi (.sort 2) (.pi (.sort 0) (.pi (.app (.cn .zero) (.cn .zero)) (.sort 1)))), (.lam (.cn .nat) (.lam (.lam (.lam (.var 1) (.var 4)) (.app (.cn .nat) (.var 1))) (.lam (.pi (.cn .nat) (.var 2)) (.app (.cn .nat) (.var 0)))))])))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.pi (.sort 2) (.pi (.sort 0) (.pi (.app (.cn .zero) (.cn .zero)) (.sort 1)))), (.lam (.cn .nat) (.lam (.lam (.lam (.var 1) (.var 4)) (.app (.cn .nat) (.var 1))) (.lam (.pi (.cn .nat) (.var 2)) (.app (.cn .nat) (.var 0)))))])))))) 4 = (.var 4) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.pi (.sort 2) (.pi (.sort 0) (.pi (.app (.cn .zero) (.cn .zero)) (.sort 1)))), (.lam (.cn .nat) (.lam (.lam (.lam (.var 1) (.var 4)) (.app (.cn .nat) (.var 1))) (.lam (.pi (.cn .nat) (.var 2)) (.app (.cn .nat) (.var 0)))))])))))) 5 = (.cn .zero) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.pi (.sort 2) (.pi (.sort 0) (.pi (.app (.cn .zero) (.cn .zero)) (.sort 1)))), (.lam (.cn .nat) (.lam (.lam (.lam (.var 1) (.var 4)) (.app (.cn .nat) (.var 1))) (.lam (.pi (.cn .nat) (.var 2)) (.app (.cn .nat) (.var 0)))))])))))) 6 = (.pi (.sort 2) (.pi (.sort 0) (.pi (.app (.cn .zero) (.cn .zero)) (.sort 1)))) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.pi (.sort 2) (.pi (.sort 0) (.pi (.app (.cn .zero) (.cn .zero)) (.sort 1)))), (.lam (.cn .nat) (.lam (.lam (.lam (.var 1) (.var 4)) (.app (.cn .nat) (.var 1))) (.lam (.pi (.cn .nat) (.var 2)) (.app (.cn .nat) (.var 0)))))])))))) 7 = (.lam (.cn .nat) (.lam (.lam (.lam (.var 6) (.var 9)) (.app (.cn .nat) (.var 1))) (.lam (.pi (.cn .nat) (.var 2)) (.app (.cn .nat) (.var 0))))) := by decide
-- named extension 107/2
example : (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .zero) (.pi (.pi (.sort 1) (.sort 0)) (.pi (.sort 2) (.var 2)))) (.app (.lam (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat))) (.pi (.lam (.sort 1) (.var 0)) (.pi (.cn .nat) (.cn .zero)))))]))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .zero) (.pi (.pi (.sort 1) (.sort 0)) (.pi (.sort 2) (.var 2)))) (.app (.lam (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat))) (.pi (.lam (.sort 1) (.var 0)) (.pi (.cn .nat) (.cn .zero)))))]))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .zero) (.pi (.pi (.sort 1) (.sort 0)) (.pi (.sort 2) (.var 2)))) (.app (.lam (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat))) (.pi (.lam (.sort 1) (.var 0)) (.pi (.cn .nat) (.cn .zero)))))]))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .zero) (.pi (.pi (.sort 1) (.sort 0)) (.pi (.sort 2) (.var 2)))) (.app (.lam (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat))) (.pi (.lam (.sort 1) (.var 0)) (.pi (.cn .nat) (.cn .zero)))))]))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.pi (.lam (.cn .zero) (.pi (.pi (.sort 1) (.sort 0)) (.pi (.sort 2) (.var 2)))) (.app (.lam (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat))) (.pi (.lam (.sort 1) (.var 0)) (.pi (.cn .nat) (.cn .zero)))))]))))) 4 = (.pi (.lam (.cn .zero) (.pi (.pi (.sort 1) (.sort 0)) (.pi (.sort 2) (.var 2)))) (.app (.lam (.lam (.cn .zero) (.sort 0)) (.pi (.sort 1) (.cn .nat))) (.pi (.lam (.sort 1) (.var 0)) (.pi (.cn .nat) (.cn .zero))))) := by decide
-- named extension 107/3
example : (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.lam (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.var 1))) (.pi (.lam (.var 2) (.cn .zero)) (.pi (.sort 2) (.cn .nat)))) (.app (.pi (.pi (.sort 0) (.cn .nat)) (.app (.cn .zero) (.sort 0))) (.cn .zero)))]))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.lam (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.var 1))) (.pi (.lam (.var 2) (.cn .zero)) (.pi (.sort 2) (.cn .nat)))) (.app (.pi (.pi (.sort 0) (.cn .nat)) (.app (.cn .zero) (.sort 0))) (.cn .zero)))]))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.lam (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.var 1))) (.pi (.lam (.var 2) (.cn .zero)) (.pi (.sort 2) (.cn .nat)))) (.app (.pi (.pi (.sort 0) (.cn .nat)) (.app (.cn .zero) (.sort 0))) (.cn .zero)))]))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.lam (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.var 1))) (.pi (.lam (.var 2) (.cn .zero)) (.pi (.sort 2) (.cn .nat)))) (.app (.pi (.pi (.sort 0) (.cn .nat)) (.app (.cn .zero) (.sort 0))) (.cn .zero)))]))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.lam (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.var 1))) (.pi (.lam (.var 2) (.cn .zero)) (.pi (.sort 2) (.cn .nat)))) (.app (.pi (.pi (.sort 0) (.cn .nat)) (.app (.cn .zero) (.sort 0))) (.cn .zero)))]))))) 4 = (.cn .zero) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.cn .zero), (.lam (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.var 1))) (.pi (.lam (.var 2) (.cn .zero)) (.pi (.sort 2) (.cn .nat)))) (.app (.pi (.pi (.sort 0) (.cn .nat)) (.app (.cn .zero) (.sort 0))) (.cn .zero)))]))))) 5 = (.lam (.pi (.lam (.lam (.cn .zero) (.cn .zero)) (.lam (.cn .nat) (.var 1))) (.pi (.lam (.var 6) (.cn .zero)) (.pi (.sort 2) (.cn .nat)))) (.app (.pi (.pi (.sort 0) (.cn .nat)) (.app (.cn .zero) (.sort 0))) (.cn .zero))) := by decide
-- named extension 108/0
example : (upSub (upSub (imageFn [(.pi (.app (.lam (.sort 2) (.pi (.cn .nat) (.var 1))) (.pi (.app (.sort 1) (.sort 1)) (.pi (.var 2) (.cn .nat)))) (.cn .zero)), (.app (.app (.pi (.app (.cn .zero) (.cn .zero)) (.app (.var 0) (.sort 2))) (.pi (.lam (.sort 2) (.cn .nat)) (.var 1))) (.var 1)), (.lam (.cn .zero) (.lam (.cn .zero) (.pi (.sort 1) (.app (.cn .zero) (.var 4)))))]))) 0 = (.var 0) := by decide
example : (upSub (upSub (imageFn [(.pi (.app (.lam (.sort 2) (.pi (.cn .nat) (.var 1))) (.pi (.app (.sort 1) (.sort 1)) (.pi (.var 2) (.cn .nat)))) (.cn .zero)), (.app (.app (.pi (.app (.cn .zero) (.cn .zero)) (.app (.var 0) (.sort 2))) (.pi (.lam (.sort 2) (.cn .nat)) (.var 1))) (.var 1)), (.lam (.cn .zero) (.lam (.cn .zero) (.pi (.sort 1) (.app (.cn .zero) (.var 4)))))]))) 1 = (.var 1) := by decide
example : (upSub (upSub (imageFn [(.pi (.app (.lam (.sort 2) (.pi (.cn .nat) (.var 1))) (.pi (.app (.sort 1) (.sort 1)) (.pi (.var 2) (.cn .nat)))) (.cn .zero)), (.app (.app (.pi (.app (.cn .zero) (.cn .zero)) (.app (.var 0) (.sort 2))) (.pi (.lam (.sort 2) (.cn .nat)) (.var 1))) (.var 1)), (.lam (.cn .zero) (.lam (.cn .zero) (.pi (.sort 1) (.app (.cn .zero) (.var 4)))))]))) 2 = (.pi (.app (.lam (.sort 2) (.pi (.cn .nat) (.var 1))) (.pi (.app (.sort 1) (.sort 1)) (.pi (.var 4) (.cn .nat)))) (.cn .zero)) := by decide
example : (upSub (upSub (imageFn [(.pi (.app (.lam (.sort 2) (.pi (.cn .nat) (.var 1))) (.pi (.app (.sort 1) (.sort 1)) (.pi (.var 2) (.cn .nat)))) (.cn .zero)), (.app (.app (.pi (.app (.cn .zero) (.cn .zero)) (.app (.var 0) (.sort 2))) (.pi (.lam (.sort 2) (.cn .nat)) (.var 1))) (.var 1)), (.lam (.cn .zero) (.lam (.cn .zero) (.pi (.sort 1) (.app (.cn .zero) (.var 4)))))]))) 3 = (.app (.app (.pi (.app (.cn .zero) (.cn .zero)) (.app (.var 0) (.sort 2))) (.pi (.lam (.sort 2) (.cn .nat)) (.var 3))) (.var 3)) := by decide
example : (upSub (upSub (imageFn [(.pi (.app (.lam (.sort 2) (.pi (.cn .nat) (.var 1))) (.pi (.app (.sort 1) (.sort 1)) (.pi (.var 2) (.cn .nat)))) (.cn .zero)), (.app (.app (.pi (.app (.cn .zero) (.cn .zero)) (.app (.var 0) (.sort 2))) (.pi (.lam (.sort 2) (.cn .nat)) (.var 1))) (.var 1)), (.lam (.cn .zero) (.lam (.cn .zero) (.pi (.sort 1) (.app (.cn .zero) (.var 4)))))]))) 4 = (.lam (.cn .zero) (.lam (.cn .zero) (.pi (.sort 1) (.app (.cn .zero) (.var 6))))) := by decide
-- named extension 108/1
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.lam (.lam (.lam (.sort 1) (.var 0)) (.cn .nat)) (.lam (.pi (.sort 2) (.sort 0)) (.app (.cn .zero) (.sort 0)))) (.pi (.lam (.pi (.var 0) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat))))), (.app (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.cn .nat))) (.pi (.cn .nat) (.cn .zero))) (.pi (.lam (.app (.sort 0) (.cn .zero)) (.app (.var 0) (.var 0))) (.lam (.pi (.sort 0) (.cn .nat)) (.app (.sort 1) (.sort 2))))), (.pi (.app (.sort 0) (.pi (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.sort 2)))) (.sort 1)), (.cn .nat)])))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.lam (.lam (.lam (.sort 1) (.var 0)) (.cn .nat)) (.lam (.pi (.sort 2) (.sort 0)) (.app (.cn .zero) (.sort 0)))) (.pi (.lam (.pi (.var 0) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat))))), (.app (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.cn .nat))) (.pi (.cn .nat) (.cn .zero))) (.pi (.lam (.app (.sort 0) (.cn .zero)) (.app (.var 0) (.var 0))) (.lam (.pi (.sort 0) (.cn .nat)) (.app (.sort 1) (.sort 2))))), (.pi (.app (.sort 0) (.pi (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.sort 2)))) (.sort 1)), (.cn .nat)])))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.lam (.lam (.lam (.sort 1) (.var 0)) (.cn .nat)) (.lam (.pi (.sort 2) (.sort 0)) (.app (.cn .zero) (.sort 0)))) (.pi (.lam (.pi (.var 0) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat))))), (.app (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.cn .nat))) (.pi (.cn .nat) (.cn .zero))) (.pi (.lam (.app (.sort 0) (.cn .zero)) (.app (.var 0) (.var 0))) (.lam (.pi (.sort 0) (.cn .nat)) (.app (.sort 1) (.sort 2))))), (.pi (.app (.sort 0) (.pi (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.sort 2)))) (.sort 1)), (.cn .nat)])))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.lam (.lam (.lam (.sort 1) (.var 0)) (.cn .nat)) (.lam (.pi (.sort 2) (.sort 0)) (.app (.cn .zero) (.sort 0)))) (.pi (.lam (.pi (.var 0) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat))))), (.app (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.cn .nat))) (.pi (.cn .nat) (.cn .zero))) (.pi (.lam (.app (.sort 0) (.cn .zero)) (.app (.var 0) (.var 0))) (.lam (.pi (.sort 0) (.cn .nat)) (.app (.sort 1) (.sort 2))))), (.pi (.app (.sort 0) (.pi (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.sort 2)))) (.sort 1)), (.cn .nat)])))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.lam (.lam (.lam (.sort 1) (.var 0)) (.cn .nat)) (.lam (.pi (.sort 2) (.sort 0)) (.app (.cn .zero) (.sort 0)))) (.pi (.lam (.pi (.var 0) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat))))), (.app (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.cn .nat))) (.pi (.cn .nat) (.cn .zero))) (.pi (.lam (.app (.sort 0) (.cn .zero)) (.app (.var 0) (.var 0))) (.lam (.pi (.sort 0) (.cn .nat)) (.app (.sort 1) (.sort 2))))), (.pi (.app (.sort 0) (.pi (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.sort 2)))) (.sort 1)), (.cn .nat)])))))) 4 = (.var 4) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.lam (.lam (.lam (.sort 1) (.var 0)) (.cn .nat)) (.lam (.pi (.sort 2) (.sort 0)) (.app (.cn .zero) (.sort 0)))) (.pi (.lam (.pi (.var 0) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat))))), (.app (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.cn .nat))) (.pi (.cn .nat) (.cn .zero))) (.pi (.lam (.app (.sort 0) (.cn .zero)) (.app (.var 0) (.var 0))) (.lam (.pi (.sort 0) (.cn .nat)) (.app (.sort 1) (.sort 2))))), (.pi (.app (.sort 0) (.pi (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.sort 2)))) (.sort 1)), (.cn .nat)])))))) 5 = (.lam (.lam (.lam (.lam (.sort 1) (.var 0)) (.cn .nat)) (.lam (.pi (.sort 2) (.sort 0)) (.app (.cn .zero) (.sort 0)))) (.pi (.lam (.pi (.var 0) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat))))) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.lam (.lam (.lam (.sort 1) (.var 0)) (.cn .nat)) (.lam (.pi (.sort 2) (.sort 0)) (.app (.cn .zero) (.sort 0)))) (.pi (.lam (.pi (.var 0) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat))))), (.app (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.cn .nat))) (.pi (.cn .nat) (.cn .zero))) (.pi (.lam (.app (.sort 0) (.cn .zero)) (.app (.var 0) (.var 0))) (.lam (.pi (.sort 0) (.cn .nat)) (.app (.sort 1) (.sort 2))))), (.pi (.app (.sort 0) (.pi (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.sort 2)))) (.sort 1)), (.cn .nat)])))))) 6 = (.app (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.cn .nat))) (.pi (.cn .nat) (.cn .zero))) (.pi (.lam (.app (.sort 0) (.cn .zero)) (.app (.var 0) (.var 0))) (.lam (.pi (.sort 0) (.cn .nat)) (.app (.sort 1) (.sort 2))))) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.lam (.lam (.lam (.sort 1) (.var 0)) (.cn .nat)) (.lam (.pi (.sort 2) (.sort 0)) (.app (.cn .zero) (.sort 0)))) (.pi (.lam (.pi (.var 0) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat))))), (.app (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.cn .nat))) (.pi (.cn .nat) (.cn .zero))) (.pi (.lam (.app (.sort 0) (.cn .zero)) (.app (.var 0) (.var 0))) (.lam (.pi (.sort 0) (.cn .nat)) (.app (.sort 1) (.sort 2))))), (.pi (.app (.sort 0) (.pi (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.sort 2)))) (.sort 1)), (.cn .nat)])))))) 7 = (.pi (.app (.sort 0) (.pi (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.sort 2)))) (.sort 1)) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.lam (.lam (.lam (.sort 1) (.var 0)) (.cn .nat)) (.lam (.pi (.sort 2) (.sort 0)) (.app (.cn .zero) (.sort 0)))) (.pi (.lam (.pi (.var 0) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .zero)) (.pi (.sort 0) (.cn .nat))))), (.app (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.sort 1) (.cn .nat))) (.pi (.cn .nat) (.cn .zero))) (.pi (.lam (.app (.sort 0) (.cn .zero)) (.app (.var 0) (.var 0))) (.lam (.pi (.sort 0) (.cn .nat)) (.app (.sort 1) (.sort 2))))), (.pi (.app (.sort 0) (.pi (.pi (.sort 1) (.var 0)) (.pi (.cn .nat) (.sort 2)))) (.sort 1)), (.cn .nat)])))))) 8 = (.cn .nat) := by decide
-- named extension 108/2
example : (upSub (upSub (upSub (upSub (imageFn [(.pi (.cn .zero) (.var 1))]))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.pi (.cn .zero) (.var 1))]))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.pi (.cn .zero) (.var 1))]))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.pi (.cn .zero) (.var 1))]))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (imageFn [(.pi (.cn .zero) (.var 1))]))))) 4 = (.pi (.cn .zero) (.var 5)) := by decide
-- named extension 108/3
example : (upSub (upSub (upSub (imageFn [(.sort 1), (.app (.cn .nat) (.var 1)), (.app (.var 1) (.app (.lam (.pi (.sort 1) (.cn .nat)) (.var 1)) (.lam (.var 1) (.lam (.cn .zero) (.sort 0)))))])))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (imageFn [(.sort 1), (.app (.cn .nat) (.var 1)), (.app (.var 1) (.app (.lam (.pi (.sort 1) (.cn .nat)) (.var 1)) (.lam (.var 1) (.lam (.cn .zero) (.sort 0)))))])))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (imageFn [(.sort 1), (.app (.cn .nat) (.var 1)), (.app (.var 1) (.app (.lam (.pi (.sort 1) (.cn .nat)) (.var 1)) (.lam (.var 1) (.lam (.cn .zero) (.sort 0)))))])))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (imageFn [(.sort 1), (.app (.cn .nat) (.var 1)), (.app (.var 1) (.app (.lam (.pi (.sort 1) (.cn .nat)) (.var 1)) (.lam (.var 1) (.lam (.cn .zero) (.sort 0)))))])))) 3 = (.sort 1) := by decide
example : (upSub (upSub (upSub (imageFn [(.sort 1), (.app (.cn .nat) (.var 1)), (.app (.var 1) (.app (.lam (.pi (.sort 1) (.cn .nat)) (.var 1)) (.lam (.var 1) (.lam (.cn .zero) (.sort 0)))))])))) 4 = (.app (.cn .nat) (.var 4)) := by decide
example : (upSub (upSub (upSub (imageFn [(.sort 1), (.app (.cn .nat) (.var 1)), (.app (.var 1) (.app (.lam (.pi (.sort 1) (.cn .nat)) (.var 1)) (.lam (.var 1) (.lam (.cn .zero) (.sort 0)))))])))) 5 = (.app (.var 4) (.app (.lam (.pi (.sort 1) (.cn .nat)) (.var 4)) (.lam (.var 4) (.lam (.cn .zero) (.sort 0))))) := by decide
-- named extension 109/0
example : (upSub (imageFn [])) 0 = (.var 0) := by decide
-- named extension 109/1
example : (imageFn [(.cn .zero)]) 0 = (.cn .zero) := by decide
-- named extension 109/2
example : (upSub (upSub (imageFn [(.app (.sort 0) (.app (.lam (.app (.cn .nat) (.var 1)) (.lam (.cn .nat) (.cn .nat))) (.var 0))), (.cn .zero), (.app (.pi (.lam (.pi (.sort 2) (.cn .nat)) (.lam (.var 2) (.cn .nat))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.cn .zero) (.sort 1)))) (.lam (.pi (.lam (.var 2) (.cn .nat)) (.pi (.cn .nat) (.sort 0))) (.var 2))), (.var 3)]))) 0 = (.var 0) := by decide
example : (upSub (upSub (imageFn [(.app (.sort 0) (.app (.lam (.app (.cn .nat) (.var 1)) (.lam (.cn .nat) (.cn .nat))) (.var 0))), (.cn .zero), (.app (.pi (.lam (.pi (.sort 2) (.cn .nat)) (.lam (.var 2) (.cn .nat))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.cn .zero) (.sort 1)))) (.lam (.pi (.lam (.var 2) (.cn .nat)) (.pi (.cn .nat) (.sort 0))) (.var 2))), (.var 3)]))) 1 = (.var 1) := by decide
example : (upSub (upSub (imageFn [(.app (.sort 0) (.app (.lam (.app (.cn .nat) (.var 1)) (.lam (.cn .nat) (.cn .nat))) (.var 0))), (.cn .zero), (.app (.pi (.lam (.pi (.sort 2) (.cn .nat)) (.lam (.var 2) (.cn .nat))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.cn .zero) (.sort 1)))) (.lam (.pi (.lam (.var 2) (.cn .nat)) (.pi (.cn .nat) (.sort 0))) (.var 2))), (.var 3)]))) 2 = (.app (.sort 0) (.app (.lam (.app (.cn .nat) (.var 3)) (.lam (.cn .nat) (.cn .nat))) (.var 2))) := by decide
example : (upSub (upSub (imageFn [(.app (.sort 0) (.app (.lam (.app (.cn .nat) (.var 1)) (.lam (.cn .nat) (.cn .nat))) (.var 0))), (.cn .zero), (.app (.pi (.lam (.pi (.sort 2) (.cn .nat)) (.lam (.var 2) (.cn .nat))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.cn .zero) (.sort 1)))) (.lam (.pi (.lam (.var 2) (.cn .nat)) (.pi (.cn .nat) (.sort 0))) (.var 2))), (.var 3)]))) 3 = (.cn .zero) := by decide
example : (upSub (upSub (imageFn [(.app (.sort 0) (.app (.lam (.app (.cn .nat) (.var 1)) (.lam (.cn .nat) (.cn .nat))) (.var 0))), (.cn .zero), (.app (.pi (.lam (.pi (.sort 2) (.cn .nat)) (.lam (.var 2) (.cn .nat))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.cn .zero) (.sort 1)))) (.lam (.pi (.lam (.var 2) (.cn .nat)) (.pi (.cn .nat) (.sort 0))) (.var 2))), (.var 3)]))) 4 = (.app (.pi (.lam (.pi (.sort 2) (.cn .nat)) (.lam (.var 4) (.cn .nat))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.cn .zero) (.sort 1)))) (.lam (.pi (.lam (.var 4) (.cn .nat)) (.pi (.cn .nat) (.sort 0))) (.var 4))) := by decide
example : (upSub (upSub (imageFn [(.app (.sort 0) (.app (.lam (.app (.cn .nat) (.var 1)) (.lam (.cn .nat) (.cn .nat))) (.var 0))), (.cn .zero), (.app (.pi (.lam (.pi (.sort 2) (.cn .nat)) (.lam (.var 2) (.cn .nat))) (.pi (.app (.cn .zero) (.cn .nat)) (.app (.cn .zero) (.sort 1)))) (.lam (.pi (.lam (.var 2) (.cn .nat)) (.pi (.cn .nat) (.sort 0))) (.var 2))), (.var 3)]))) 5 = (.var 5) := by decide
-- named extension 109/3
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.app (.cn .nat) (.pi (.cn .nat) (.pi (.var 0) (.cn .nat)))) (.lam (.pi (.cn .nat) (.lam (.cn .nat) (.sort 2))) (.cn .zero))), (.pi (.sort 2) (.lam (.app (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.sort 2)))), (.app (.lam (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.var 0)) (.sort 1)), (.pi (.pi (.pi (.lam (.cn .zero) (.var 0)) (.lam (.sort 0) (.sort 1))) (.lam (.lam (.var 0) (.var 1)) (.lam (.var 1) (.var 1)))) (.cn .nat))])))))) 0 = (.var 0) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.app (.cn .nat) (.pi (.cn .nat) (.pi (.var 0) (.cn .nat)))) (.lam (.pi (.cn .nat) (.lam (.cn .nat) (.sort 2))) (.cn .zero))), (.pi (.sort 2) (.lam (.app (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.sort 2)))), (.app (.lam (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.var 0)) (.sort 1)), (.pi (.pi (.pi (.lam (.cn .zero) (.var 0)) (.lam (.sort 0) (.sort 1))) (.lam (.lam (.var 0) (.var 1)) (.lam (.var 1) (.var 1)))) (.cn .nat))])))))) 1 = (.var 1) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.app (.cn .nat) (.pi (.cn .nat) (.pi (.var 0) (.cn .nat)))) (.lam (.pi (.cn .nat) (.lam (.cn .nat) (.sort 2))) (.cn .zero))), (.pi (.sort 2) (.lam (.app (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.sort 2)))), (.app (.lam (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.var 0)) (.sort 1)), (.pi (.pi (.pi (.lam (.cn .zero) (.var 0)) (.lam (.sort 0) (.sort 1))) (.lam (.lam (.var 0) (.var 1)) (.lam (.var 1) (.var 1)))) (.cn .nat))])))))) 2 = (.var 2) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.app (.cn .nat) (.pi (.cn .nat) (.pi (.var 0) (.cn .nat)))) (.lam (.pi (.cn .nat) (.lam (.cn .nat) (.sort 2))) (.cn .zero))), (.pi (.sort 2) (.lam (.app (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.sort 2)))), (.app (.lam (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.var 0)) (.sort 1)), (.pi (.pi (.pi (.lam (.cn .zero) (.var 0)) (.lam (.sort 0) (.sort 1))) (.lam (.lam (.var 0) (.var 1)) (.lam (.var 1) (.var 1)))) (.cn .nat))])))))) 3 = (.var 3) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.app (.cn .nat) (.pi (.cn .nat) (.pi (.var 0) (.cn .nat)))) (.lam (.pi (.cn .nat) (.lam (.cn .nat) (.sort 2))) (.cn .zero))), (.pi (.sort 2) (.lam (.app (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.sort 2)))), (.app (.lam (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.var 0)) (.sort 1)), (.pi (.pi (.pi (.lam (.cn .zero) (.var 0)) (.lam (.sort 0) (.sort 1))) (.lam (.lam (.var 0) (.var 1)) (.lam (.var 1) (.var 1)))) (.cn .nat))])))))) 4 = (.var 4) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.app (.cn .nat) (.pi (.cn .nat) (.pi (.var 0) (.cn .nat)))) (.lam (.pi (.cn .nat) (.lam (.cn .nat) (.sort 2))) (.cn .zero))), (.pi (.sort 2) (.lam (.app (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.sort 2)))), (.app (.lam (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.var 0)) (.sort 1)), (.pi (.pi (.pi (.lam (.cn .zero) (.var 0)) (.lam (.sort 0) (.sort 1))) (.lam (.lam (.var 0) (.var 1)) (.lam (.var 1) (.var 1)))) (.cn .nat))])))))) 5 = (.lam (.app (.cn .nat) (.pi (.cn .nat) (.pi (.var 0) (.cn .nat)))) (.lam (.pi (.cn .nat) (.lam (.cn .nat) (.sort 2))) (.cn .zero))) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.app (.cn .nat) (.pi (.cn .nat) (.pi (.var 0) (.cn .nat)))) (.lam (.pi (.cn .nat) (.lam (.cn .nat) (.sort 2))) (.cn .zero))), (.pi (.sort 2) (.lam (.app (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.sort 2)))), (.app (.lam (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.var 0)) (.sort 1)), (.pi (.pi (.pi (.lam (.cn .zero) (.var 0)) (.lam (.sort 0) (.sort 1))) (.lam (.lam (.var 0) (.var 1)) (.lam (.var 1) (.var 1)))) (.cn .nat))])))))) 6 = (.pi (.sort 2) (.lam (.app (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.sort 2)))) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.app (.cn .nat) (.pi (.cn .nat) (.pi (.var 0) (.cn .nat)))) (.lam (.pi (.cn .nat) (.lam (.cn .nat) (.sort 2))) (.cn .zero))), (.pi (.sort 2) (.lam (.app (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.sort 2)))), (.app (.lam (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.var 0)) (.sort 1)), (.pi (.pi (.pi (.lam (.cn .zero) (.var 0)) (.lam (.sort 0) (.sort 1))) (.lam (.lam (.var 0) (.var 1)) (.lam (.var 1) (.var 1)))) (.cn .nat))])))))) 7 = (.app (.lam (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.var 0)) (.sort 1)) := by decide
example : (upSub (upSub (upSub (upSub (upSub (imageFn [(.lam (.app (.cn .nat) (.pi (.cn .nat) (.pi (.var 0) (.cn .nat)))) (.lam (.pi (.cn .nat) (.lam (.cn .nat) (.sort 2))) (.cn .zero))), (.pi (.sort 2) (.lam (.app (.lam (.sort 2) (.sort 1)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.sort 2)))), (.app (.lam (.lam (.lam (.cn .zero) (.cn .nat)) (.lam (.cn .zero) (.cn .zero))) (.var 0)) (.sort 1)), (.pi (.pi (.pi (.lam (.cn .zero) (.var 0)) (.lam (.sort 0) (.sort 1))) (.lam (.lam (.var 0) (.var 1)) (.lam (.var 1) (.var 1)))) (.cn .nat))])))))) 8 = (.pi (.pi (.pi (.lam (.cn .zero) (.var 0)) (.lam (.sort 0) (.sort 1))) (.lam (.lam (.var 0) (.var 1)) (.lam (.var 1) (.var 1)))) (.cn .nat)) := by decide
end SeedLeanFormal.Binder083
#eval IO.println "SEEDLEAN083_BINDER_FIXTURES_COMPLETE"

/-! Additive proof candidates: a locally justified reduction calculus.
No unrestricted inversion, regularity, confluence or raw subject reduction claimed.
All typing uses the frozen declarative HasType relation. -/
namespace SeedLeanFormal.Reduction084
open SeedLeanFormal Dependent080 Context081 Naturality082 Binder083
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem upSub_pointwise_conv (e : Env) (s q : Nat → Term)
    (he : CheckedEnv e) (hc : ∀ i, Conv e (s i) (q i)) :
    ∀ i, Conv e (upSub s i) (upSub q i) := by
  intro i
  cases i with
  | zero => exact Conv.refl _
  | succ i => exact ren_conversion e Nat.succ _ _ (hc i) he

theorem psub_pointwise_conv (e : Env) (t : Term) (s q : Nat → Term)
    (he : CheckedEnv e) (hc : ∀ i, Conv e (s i) (q i)) :
    Conv e (psub s t) (psub q t) := by
  induction t generalizing s q with
  | sort u => exact Conv.refl _
  | cn c => exact Conv.refl _
  | var i => exact hc i
  | pi a b ia ib =>
    exact Conv.pi (ia s q hc) (ib (upSub s) (upSub q) (upSub_pointwise_conv e s q he hc))
  | lam a b ia ib =>
    exact Conv.lam (ia s q hc) (ib (upSub s) (upSub q) (upSub_pointwise_conv e s q he hc))
  | app f x ihf ihx => exact Conv.app (ihf s q hc) (ihx s q hc)

theorem subst_argument_conv (e : Env) (b x y : Term)
    (he : CheckedEnv e) (hc : Conv e x y) :
    Conv e (subst x 0 b) (subst y 0 b) := by
  rw [← psub_head x b, ← psub_head y b]
  apply psub_pointwise_conv e b _ _ he
  intro i
  cases i with
  | zero => exact hc
  | succ i => exact Conv.refl _

-- Change the newest binder through conversion, retaining every older variable.
-- The old domain must be formed; no assumption of arbitrary context conversion.
theorem head_context_image (e : Env) (g : Ctx) (a b : Term) (u : Nat)
    (he : CheckedEnv e) (ha : HasType e g a (.sort u)) (hc : Conv e a b) :
    TypedSub e (a::g) (b::g) Term.var := by
  intro i c h
  rw [psub_id]
  cases i with
  | zero =>
    change some a = some c at h
    have eq : a = c := Option.some.inj h
    subst c
    change HasType e (b::g) (.var 0) (lift 1 0 a)
    have hb : HasType e (b::g) (.var 0) (lift 1 0 b) := HasType.var (b::g) 0 b rfl
    have hconv : Conv e (lift 1 0 b) (lift 1 0 a) := by
      simpa only [ren_succ] using ren_conversion e Nat.succ b a (Conv.symm hc) he
    exact HasType.conv hb hconv (head_weakening e g a (.sort u) b he ha)
  | succ i =>
    change ctxLookup g i = some c at h
    exact HasType.var (b::g) (i+1) c h

theorem head_context_transport (e : Env) (g : Ctx) (a b t ty : Term) (u : Nat)
    (he : CheckedEnv e) (ha : HasType e g a (.sort u)) (hc : Conv e a b)
    (ht : HasType e (a::g) t ty) : HasType e (b::g) t ty := by
  simpa only [psub_id] using
    psub_typing e (a::g) t ty ht he (b::g) Term.var (head_context_image e g a b u he ha hc)

theorem head_context_equivalence (e : Env) (g : Ctx) (a b t ty : Term) (u v : Nat)
    (he : CheckedEnv e) (ha : HasType e g a (.sort u)) (hb : HasType e g b (.sort v))
    (hc : Conv e a b) : HasType e (a::g) t ty ↔ HasType e (b::g) t ty :=
  ⟨head_context_transport e g a b t ty u he ha hc,
   head_context_transport e g b a t ty v he hb (Conv.symm hc)⟩

theorem closed_typing_transport (e : Env) (g : Ctx) (t a : Term)
    (he : CheckedEnv e) (ht : HasType e [] t a) : HasType e g t a := by
  have hs : TypedSub e [] g Term.var := by
    intro i b hb
    simp [ctxLookup] at hb
  simpa only [psub_id] using psub_typing e [] t a ht he g Term.var hs

theorem checked_delta_endpoints (e : Env) (g : Ctx) (n : String) (d : Decl)
    (he : CheckedEnv e) (hl : lookup n e = some d) :
    TypedConversion e g (.cn (.user n)) d.value d.typ := by
  have hsrc : HasType e g (.cn (.user n)) d.typ := by
    apply HasType.cn
    simp [globalType, hl]
  have hbody := (checked_member_typing e he (n,d) (lookup_member e n d hl)).1
  exact ⟨hsrc, closed_typing_transport e g d.value d.typ he hbody, Conv.delta n d hl⟩

theorem argument_transport (e : Env) (g : Ctx) (f x y a b : Term) (u : Nat)
    (he : CheckedEnv e) (hf : HasType e g f (.pi a b))
    (hx : HasType e g x a) (hy : HasType e g y a) (hc : Conv e x y)
    (hb : HasType e (a::g) b (.sort u)) :
    TypedConversion e g (.app f x) (.app f y) (subst x 0 b) := by
  have ht := head_substitution e g a x b (.sort u) he hx hb
  have htarget : HasType e g (.app f y) (subst x 0 b) :=
    HasType.conv (HasType.app hf hy) (subst_argument_conv e b y x he (Conv.symm hc)) ht
  exact ⟨HasType.app hf hx, htarget, Conv.app (Conv.refl f) hc⟩

-- Explicitly locally justified, directed reduction. All six compound positions
-- are supported. The two domain rules transport the dependent body context.
-- App-argument and lambda-domain rules require local result-type formation.
-- No constructor assumes that the entire reduced term already has its type.
inductive TypedStep (e : Env) : Ctx → Term → Term → Term → Prop where
  | beta {g : Ctx} {a b x t : Term} {u : Nat} :
      HasType e g a (.sort u) → HasType e g x a → HasType e (a::g) b t →
      TypedStep e g (.app (.lam a b) x) (subst x 0 b) (subst x 0 t)
  | delta {g : Ctx} {n : String} {d : Decl} :
      lookup n e = some d → TypedStep e g (.cn (.user n)) d.value d.typ
  | appFun {g : Ctx} {f f' x a b : Term} :
      TypedStep e g f f' (.pi a b) → HasType e g x a →
      TypedStep e g (.app f x) (.app f' x) (subst x 0 b)
  | appArg {g : Ctx} {f x y a b : Term} {u : Nat} :
      HasType e g f (.pi a b) → TypedStep e g x y a → HasType e (a::g) b (.sort u) →
      TypedStep e g (.app f x) (.app f y) (subst x 0 b)
  | lamBody {g : Ctx} {a b b' t : Term} {u : Nat} :
      HasType e g a (.sort u) → TypedStep e (a::g) b b' t →
      TypedStep e g (.lam a b) (.lam a b') (.pi a t)
  | piBody {g : Ctx} {a b b' : Term} {u v : Nat} :
      HasType e g a (.sort u) → TypedStep e (a::g) b b' (.sort v) →
      TypedStep e g (.pi a b) (.pi a b') (.sort (piLevel u v))
  | lamDomain {g : Ctx} {a a' b t : Term} {u v : Nat} :
      TypedStep e g a a' (.sort u) → HasType e (a::g) b t →
      HasType e (a::g) t (.sort v) →
      TypedStep e g (.lam a b) (.lam a' b) (.pi a t)
  | piDomain {g : Ctx} {a a' b : Term} {u v : Nat} :
      TypedStep e g a a' (.sort u) → HasType e (a::g) b (.sort v) →
      TypedStep e g (.pi a b) (.pi a' b) (.sort (piLevel u v))
  | conv {g : Ctx} {x y a b : Term} {u : Nat} :
      TypedStep e g x y a → Conv e a b → HasType e g b (.sort u) →
      TypedStep e g x y b

theorem step_endpoints (e : Env) (g : Ctx) (x y a : Term)
    (he : CheckedEnv e) (hs : TypedStep e g x y a) : TypedConversion e g x y a := by
  induction hs with
  | beta ha hx hb => exact typed_root_beta e _ _ _ _ _ _ he ha hx hb
  | delta hl => exact checked_delta_endpoints e _ _ _ he hl
  | appFun hs hx ih =>
    exact ⟨HasType.app ih.1 hx, HasType.app ih.2.1 hx, Conv.app ih.2.2 (Conv.refl _)⟩
  | appArg hf hs hb ih => exact argument_transport e _ _ _ _ _ _ _ he hf ih.1 ih.2.1 ih.2.2 hb
  | lamBody ha hs ih =>
    exact ⟨HasType.lam ha ih.1, HasType.lam ha ih.2.1, Conv.lam (Conv.refl _) ih.2.2⟩
  | piBody ha hs ih =>
    exact ⟨HasType.pi ha ih.1, HasType.pi ha ih.2.1, Conv.pi (Conv.refl _) ih.2.2⟩
  | @lamDomain g a a' b t u v hs hb ht ih =>
    have hb' := head_context_transport e g a a' b t u he ih.1 ih.2.2 hb
    have htarget := HasType.lam ih.2.1 hb'
    have hconv : Conv e (.pi a' t) (.pi a t) := Conv.pi (Conv.symm ih.2.2) (Conv.refl t)
    exact ⟨HasType.lam ih.1 hb, HasType.conv htarget hconv (HasType.pi ih.1 ht),
      Conv.lam ih.2.2 (Conv.refl b)⟩
  | @piDomain g a a' b u v hs hb ih =>
    have hb' := head_context_transport e g a a' b (.sort v) u he ih.1 ih.2.2 hb
    exact ⟨HasType.pi ih.1 hb, HasType.pi ih.2.1 hb', Conv.pi ih.2.2 (Conv.refl b)⟩
  | conv hs hc hb ih => exact ⟨HasType.conv ih.1 hc hb, HasType.conv ih.2.1 hc hb, ih.2.2⟩

theorem step_subject_reduction (e : Env) (g : Ctx) (x y a : Term)
    (he : CheckedEnv e) (hs : TypedStep e g x y a) : HasType e g y a :=
  (step_endpoints e g x y a he hs).2.1

theorem step_source_typing (e : Env) (g : Ctx) (x y a : Term)
    (he : CheckedEnv e) (hs : TypedStep e g x y a) : HasType e g x a :=
  (step_endpoints e g x y a he hs).1

theorem step_conversion (e : Env) (g : Ctx) (x y a : Term)
    (he : CheckedEnv e) (hs : TypedStep e g x y a) : Conv e x y :=
  (step_endpoints e g x y a he hs).2.2

theorem step_scopes (e : Env) (g : Ctx) (x y a : Term)
    (he : CheckedEnv e) (hs : TypedStep e g x y a) : Scoped g.length x ∧ Scoped g.length y :=
  typed_conversion_scopes e g x y a (step_endpoints e g x y a he hs)

inductive TypedChain (e : Env) : Ctx → Term → Term → Term → Prop where
  | refl {g : Ctx} {t a : Term} : HasType e g t a → TypedChain e g t t a
  | step {g : Ctx} {x y a : Term} : TypedStep e g x y a → TypedChain e g x y a
  | trans {g : Ctx} {x y z a : Term} :
      TypedChain e g x y a → TypedChain e g y z a → TypedChain e g x z a

theorem chain_endpoints (e : Env) (g : Ctx) (x y a : Term)
    (he : CheckedEnv e) (hs : TypedChain e g x y a) : TypedConversion e g x y a := by
  induction hs with
  | refl ht => exact ⟨ht, ht, Conv.refl _⟩
  | step ht => exact step_endpoints e _ _ _ _ he ht
  | trans h1 h2 ih1 ih2 => exact typed_conversion_trans e _ _ _ _ _ ih1 ih2

theorem chain_subject_reduction (e : Env) (g : Ctx) (x y a : Term)
    (he : CheckedEnv e) (hs : TypedChain e g x y a) : HasType e g y a :=
  (chain_endpoints e g x y a he hs).2.1

theorem conversion_substitution (e : Env) (g h : Ctx) (x y a : Term) (s : Nat → Term)
    (he : CheckedEnv e) (hs : TypedSub e g h s)
    (hc : TypedConversion e g x y a) :
    TypedConversion e h (psub s x) (psub s y) (psub s a) :=
  ⟨psub_typing e g x a hc.1 he h s hs, psub_typing e g y a hc.2.1 he h s hs,
    psub_conversion e s x y hc.2.2 he⟩

theorem chain_substitution_endpoints (e : Env) (g h : Ctx) (x y a : Term) (s : Nat → Term)
    (he : CheckedEnv e) (hs : TypedSub e g h s) (hc : TypedChain e g x y a) :
    TypedConversion e h (psub s x) (psub s y) (psub s a) :=
  conversion_substitution e g h x y a s he hs (chain_endpoints e g x y a he hc)

-- Directional typed certificates cannot smuggle the erased open argument
-- into a closed judgment even though raw symmetric conversion allows it.
theorem erased_open_step_counterexample (a : Term) :
    ¬ TypedStep [] [] zeroT (.app (.lam natT zeroT) (.var 0)) a := by
  intro hs
  exact erased_open_not_typed a (step_endpoints [] [] _ _ a CheckedEnv.empty hs)

theorem erased_open_chain_counterexample (a : Term) :
    ¬ TypedChain [] [] zeroT (.app (.lam natT zeroT) (.var 0)) a := by
  intro hs
  exact erased_open_not_typed a (chain_endpoints [] [] _ _ a CheckedEnv.empty hs)

-- Raw beta can be scoped while its argument has the wrong type.
theorem wrong_argument_raw_beta :
    Conv [] (.app (.lam natT zeroT) natT) zeroT ∧ Scoped 0 (.app (.lam natT zeroT) natT) := by
  exact ⟨Conv.beta natT zeroT natT, by simp [Scoped, natT, zeroT]⟩

-- Raw directed computation also contains the primitive iota rules. No
-- unrestricted raw-step preservation is asserted.
inductive RawStep (e : Env) : Term → Term → Prop where
  | beta (a b x : Term) : RawStep e (.app (.lam a b) x) (subst x 0 b)
  | delta (n : String) (d : Decl) : lookup n e = some d → RawStep e (.cn (.user n)) d.value
  | iotaZero (u : Nat) (p z s : Term) : RawStep e (recApp u p z s zeroT) z
  | iotaSucc (u : Nat) (p z s n : Term) :
      RawStep e (recApp u p z s (.app succT n)) (.app (.app s n) (recApp u p z s n))
  | appFun {f f' : Term} (x : Term) : RawStep e f f' → RawStep e (.app f x) (.app f' x)
  | appArg (f : Term) {x y : Term} : RawStep e x y → RawStep e (.app f x) (.app f y)
  | lamBody (a : Term) {b b' : Term} : RawStep e b b' → RawStep e (.lam a b) (.lam a b')
  | piBody (a : Term) {b b' : Term} : RawStep e b b' → RawStep e (.pi a b) (.pi a b')
  | lamDomain {a a' : Term} (b : Term) : RawStep e a a' → RawStep e (.lam a b) (.lam a' b)
  | piDomain {a a' : Term} (b : Term) : RawStep e a a' → RawStep e (.pi a b) (.pi a' b)

theorem raw_step_conversion (e : Env) (x y : Term) (h : RawStep e x y) : Conv e x y := by
  induction h with
  | beta a b x => exact Conv.beta a b x
  | delta n d h => exact Conv.delta n d h
  | iotaZero u p z s => exact Conv.iotaZero u p z s
  | iotaSucc u p z s n => exact Conv.iotaSucc u p z s n
  | appFun x h ih => exact Conv.app ih (Conv.refl x)
  | appArg f h ih => exact Conv.app (Conv.refl f) ih
  | lamBody a h ih => exact Conv.lam (Conv.refl a) ih
  | piBody a h ih => exact Conv.pi (Conv.refl a) ih
  | lamDomain b h ih => exact Conv.lam ih (Conv.refl b)
  | piDomain b h ih => exact Conv.pi ih (Conv.refl b)

theorem typed_step_is_raw (e : Env) (g : Ctx) (x y a : Term)
    (h : TypedStep e g x y a) : RawStep e x y := by
  induction h with
  | beta ha hx hb => exact RawStep.beta _ _ _
  | delta hl => exact RawStep.delta _ _ hl
  | appFun h hx ih => exact RawStep.appFun _ ih
  | appArg hf h hb ih => exact RawStep.appArg _ ih
  | lamBody ha h ih => exact RawStep.lamBody _ ih
  | piBody ha h ih => exact RawStep.piBody _ ih
  | lamDomain h hb ht ih => exact RawStep.lamDomain _ ih
  | piDomain h hb ih => exact RawStep.piDomain _ ih
  | conv h hc hb ih => exact ih

def invalidDecl : Decl := ⟨.defn, natT, .var 0⟩
def invalidEnv : Env := [("bad", invalidDecl)]

-- An unchecked global can be syntactically typed via its declared type
-- but delta exposes a free variable. CheckedEnv is mathematically material.
theorem unchecked_delta_counterexample :
    HasType invalidEnv [] (.cn (.user "bad")) natT ∧
    RawStep invalidEnv (.cn (.user "bad")) (.var 0) ∧
    ¬ HasType invalidEnv [] (.var 0) natT := by
  have hl : lookup "bad" invalidEnv = some invalidDecl := by decide
  refine ⟨HasType.cn [] (.user "bad") natT rfl, RawStep.delta "bad" invalidDecl hl, ?_⟩
  intro ht
  have h := typing_term_scope invalidEnv [] (.var 0) natT ht
  simp [Scoped] at h

theorem invalid_env_not_checked : ¬ CheckedEnv invalidEnv := by
  intro he
  have hv := checked_env_scope invalidEnv he ("bad",invalidDecl) (by simp [invalidEnv])
  have hs := hv.2
  simp [invalidDecl, Scoped] at hs

#print axioms upSub_pointwise_conv
#print axioms psub_pointwise_conv
#print axioms subst_argument_conv
#print axioms head_context_image
#print axioms head_context_transport
#print axioms head_context_equivalence
#print axioms closed_typing_transport
#print axioms checked_delta_endpoints
#print axioms argument_transport
#print axioms step_endpoints
#print axioms step_subject_reduction
#print axioms step_source_typing
#print axioms step_conversion
#print axioms step_scopes
#print axioms chain_endpoints
#print axioms chain_subject_reduction
#print axioms conversion_substitution
#print axioms chain_substitution_endpoints
#print axioms erased_open_step_counterexample
#print axioms erased_open_chain_counterexample
#print axioms wrong_argument_raw_beta
#print axioms raw_step_conversion
#print axioms typed_step_is_raw
#print axioms unchecked_delta_counterexample
#print axioms invalid_env_not_checked
end SeedLeanFormal.Reduction084
#eval IO.println "SEEDLEAN084_REDUCTION_SPEC_COMPLETE"

namespace SeedLeanFormal.Reduction084
open SeedLeanFormal Dependent080 Context081 Naturality082 Binder083
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
-- root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- app_argument
example : TypedConversion [] [] (.app (.cn .succ) (.app (.lam (.cn .nat) (.var 0)) (.cn .zero))) (.app (.cn .succ) (.cn .zero)) (.cn .nat) :=
  chain_endpoints [] [] (.app (.cn .succ) (.app (.lam (.cn .nat) (.var 0)) (.cn .zero))) (.app (.cn .succ) (.cn .zero)) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.appArg (exactAt_sound [] 101 [] (.cn .succ) (.pi (.cn .nat) (.cn .nat)) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))) (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide))))
-- app_function
example : TypedConversion [] [] (.app (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.cn .succ)) (.cn .zero)) (.app (.cn .succ) (.cn .zero)) (.cn .nat) :=
  chain_endpoints [] [] (.app (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.cn .succ)) (.cn .zero)) (.app (.cn .succ) (.cn .zero)) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.appFun (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.cn .nat) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .succ) (.pi (.cn .nat) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (.var 0) (.pi (.cn .nat) (.cn .nat)) (by decide))) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide))))
-- lambda_body_capture
example : TypedConversion [] [(.cn .nat)] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 1)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [(.cn .nat)] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 1)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat), (.cn .nat)] (.var 1) (.cn .nat) (by decide)))))
-- lambda_domain
example : TypedConversion [] [] (.lam (.app (.lam (.sort 1) (.var 0)) (.cn .nat)) (.var 0)) (.lam (.cn .nat) (.var 0)) (.pi (.app (.lam (.sort 1) (.var 0)) (.cn .nat)) (.app (.lam (.sort 1) (.var 0)) (.cn .nat))) :=
  chain_endpoints [] [] (.lam (.app (.lam (.sort 1) (.var 0)) (.cn .nat)) (.var 0)) (.lam (.cn .nat) (.var 0)) (.pi (.app (.lam (.sort 1) (.var 0)) (.cn .nat)) (.app (.lam (.sort 1) (.var 0)) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.lamDomain (TypedStep.beta (exactAt_sound [] 101 [] (.sort 1) (.sort 2) (by decide)) (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.sort 1)] (.var 0) (.sort 1) (by decide))) (exactAt_sound [] 101 [(.app (.lam (.sort 1) (.var 0)) (.cn .nat))] (.var 0) (.app (.lam (.sort 1) (.var 0)) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.app (.lam (.sort 1) (.var 0)) (.cn .nat))] (.app (.lam (.sort 1) (.var 0)) (.cn .nat)) (.sort 1) (by decide))))
-- pi_domain
example : TypedConversion [] [] (.pi (.app (.lam (.sort 1) (.var 0)) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)) (.sort 1) :=
  chain_endpoints [] [] (.pi (.app (.lam (.sort 1) (.var 0)) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)) (.sort 1) CheckedEnv.empty (TypedChain.step (TypedStep.piDomain (TypedStep.beta (exactAt_sound [] 101 [] (.sort 1) (.sort 2) (by decide)) (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.sort 1)] (.var 0) (.sort 1) (by decide))) (exactAt_sound [] 101 [(.app (.lam (.sort 1) (.var 0)) (.cn .nat))] (.cn .nat) (.sort 1) (by decide))))
-- pi_body
example : TypedConversion [] [] (.pi (.cn .nat) (.app (.lam (.sort 1) (.var 0)) (.cn .nat))) (.pi (.cn .nat) (.cn .nat)) (.sort 1) :=
  chain_endpoints [] [] (.pi (.cn .nat) (.app (.lam (.sort 1) (.var 0)) (.cn .nat))) (.pi (.cn .nat) (.cn .nat)) (.sort 1) CheckedEnv.empty (TypedChain.step (TypedStep.piBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.sort 1) (.sort 2) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.sort 1), (.cn .nat)] (.var 0) (.sort 1) (by decide)))))
-- dependent_argument
example : TypedConversion [] [] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.app (.lam (.sort 1) (.var 0)) (.cn .nat))) (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.pi (.app (.lam (.sort 1) (.var 0)) (.cn .nat)) (.app (.lam (.sort 1) (.var 0)) (.cn .nat))) :=
  chain_endpoints [] [] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.app (.lam (.sort 1) (.var 0)) (.cn .nat))) (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.pi (.app (.lam (.sort 1) (.var 0)) (.cn .nat)) (.app (.lam (.sort 1) (.var 0)) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.appArg (exactAt_sound [] 101 [] (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.sort 1) (.pi (.var 0) (.var 1))) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [] (.sort 1) (.sort 2) (by decide)) (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.sort 1)] (.var 0) (.sort 1) (by decide))) (exactAt_sound [] 101 [(.sort 1)] (.pi (.var 0) (.var 1)) (.sort 1) (by decide))))
-- open_capture
example : TypedConversion [] [(.cn .nat)] (.app (.lam (.cn .nat) (.lam (.cn .nat) (.var 1))) (.var 0)) (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [(.cn .nat)] (.app (.lam (.cn .nat) (.lam (.cn .nat) (.var 1))) (.var 0)) (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide))))
-- dependent_instantiation
example : TypedConversion [] [] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.sort 1) (.sort 2) (by decide)) (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.sort 1)] (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) (by decide))))
-- chain
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.app (.lam (.cn .nat) (.var 0)) (.cn .zero))) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.app (.lam (.cn .nat) (.var 0)) (.cn .zero))) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.trans (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)))) (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- under_pi_and_lambda
example : TypedConversion [] [] (.pi (.cn .nat) (.pi (.cn .nat) (.app (.lam (.sort 1) (.var 0)) (.cn .nat)))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.sort 1) :=
  chain_endpoints [] [] (.pi (.cn .nat) (.pi (.cn .nat) (.app (.lam (.sort 1) (.var 0)) (.cn .nat)))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.sort 1) CheckedEnv.empty (TypedChain.step (TypedStep.piBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.piBody (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.sort 1) (.sort 2) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.sort 1), (.cn .nat), (.cn .nat)] (.var 0) (.sort 1) (by decide))))))
-- 101_0_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .succ) (.cn .zero))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .succ) (.cn .zero))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .succ) (.cn .zero))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (by decide))))
-- 101_0_body
example : TypedConversion [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (by decide)))))
-- 101_1_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.cn .zero))) (.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.cn .zero)) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.cn .zero))) (.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.cn .zero)) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.cn .zero)) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 101_1_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 101_2_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 101_2_body
example : TypedConversion [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 101_3_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 101_3_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 101_4_root
example : TypedConversion [] [] (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.var 0))))) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.var 0)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.var 0))))) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.var 0)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.var 0)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 101_4_body
example : TypedConversion [] [] (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))), (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 102_0_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 102_0_body
example : TypedConversion [] [] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 102_1_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.var 0))))))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.var 0)))))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.var 0))))))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.var 0)))))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.var 0)))))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide))))
-- 102_1_body
example : TypedConversion [] [] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)))))
-- 102_2_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 102_2_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 102_3_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 102_3_body
example : TypedConversion [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 102_4_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.var 0) (.cn .zero)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.var 0) (.cn .zero)))) (.cn .zero)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.var 0) (.cn .zero)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.var 0) (.cn .zero)))) (.cn .zero)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.app (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.var 0) (.cn .zero)))) (.cn .zero)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (by decide))))
-- 102_4_body
example : TypedConversion [] [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))] (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)), (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (by decide)))))
-- 103_0_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ)))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ)))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 103_0_body
example : TypedConversion [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 103_1_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.cn .succ))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.var 0))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.cn .succ))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.var 0)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.cn .succ))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.var 0))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.cn .succ))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.var 0)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.cn .succ))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.var 0)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 103_1_body
example : TypedConversion [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 103_2_root
example : TypedConversion [] [] (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero))))) (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero))))) (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero))))) (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero))))) (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero))))) (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 103_2_body
example : TypedConversion [] [] (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))), (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 103_3_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 103_3_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 103_4_root
example : TypedConversion [] [] (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero)))) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero)))) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.cn .nat) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero)))) (.pi (.cn .nat) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (.var 0) (.pi (.cn .nat) (.cn .nat)) (by decide))))
-- 103_4_body
example : TypedConversion [] [] (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) :=
  chain_endpoints [] [] (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.cn .nat) (.cn .nat)) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (.pi (.cn .nat) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (.var 0) (.pi (.cn .nat) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat)), (.pi (.cn .nat) (.cn .nat))] (.var 0) (.pi (.cn .nat) (.cn .nat)) (by decide)))))
-- 104_0_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide))))
-- 104_0_body
example : TypedConversion [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)))))
-- 104_1_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 104_1_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 104_2_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0))))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0))))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 104_2_body
example : TypedConversion [] [] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 104_3_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 2))) (.lam (.cn .nat) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 2))) (.lam (.cn .nat) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 2))) (.lam (.cn .nat) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 2))) (.lam (.cn .nat) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 2))) (.lam (.cn .nat) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 104_3_body
example : TypedConversion [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 104_4_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 104_4_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 105_0_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 105_0_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 105_1_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (by decide))))
-- 105_1_body
example : TypedConversion [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (by decide)))))
-- 105_2_root
example : TypedConversion [] [] (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.cn .succ)) (.cn .succ) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.cn .succ)) (.cn .succ) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.cn .nat) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .succ) (.pi (.cn .nat) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (.var 0) (.pi (.cn .nat) (.cn .nat)) (by decide))))
-- 105_2_body
example : TypedConversion [] [] (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) :=
  chain_endpoints [] [] (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.cn .nat) (.cn .nat)) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (.pi (.cn .nat) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (.var 0) (.pi (.cn .nat) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat)), (.pi (.cn .nat) (.cn .nat))] (.var 0) (.pi (.cn .nat) (.cn .nat)) (by decide)))))
-- 105_3_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 105_3_body
example : TypedConversion [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 105_4_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 105_4_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 106_0_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 2)))) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 2)))) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 2)))) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 2)))) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 2)))) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 106_0_body
example : TypedConversion [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 106_1_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .zero)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .zero)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .zero)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 106_1_body
example : TypedConversion [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 106_2_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 106_2_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 106_3_root
example : TypedConversion [] [] (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.cn .succ)) (.cn .succ) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.cn .succ)) (.cn .succ) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.cn .nat) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .succ) (.pi (.cn .nat) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (.var 0) (.pi (.cn .nat) (.cn .nat)) (by decide))))
-- 106_3_body
example : TypedConversion [] [] (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) :=
  chain_endpoints [] [] (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.cn .nat) (.cn .nat)) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (.pi (.cn .nat) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (.var 0) (.pi (.cn .nat) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat)), (.pi (.cn .nat) (.cn .nat))] (.var 0) (.pi (.cn .nat) (.cn .nat)) (by decide)))))
-- 106_4_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 106_4_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 107_0_root
example : TypedConversion [] [] (.app (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 107_0_body
example : TypedConversion [] [] (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 107_1_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide))))
-- 107_1_body
example : TypedConversion [] [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)))))
-- 107_2_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 107_2_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 107_3_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.lam (.cn .nat) (.cn .succ)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.lam (.cn .nat) (.cn .succ)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.lam (.cn .nat) (.cn .succ)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.lam (.cn .nat) (.cn .succ)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.lam (.cn .nat) (.cn .succ)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 107_3_body
example : TypedConversion [] [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 107_4_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 107_4_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 108_0_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 108_0_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 108_1_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 0)) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (by decide))))
-- 108_1_body
example : TypedConversion [] [] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)), (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.var 0) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (by decide)))))
-- 108_2_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (by decide))))
-- 108_2_body
example : TypedConversion [] [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (by decide)))))
-- 108_3_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide))))
-- 108_3_body
example : TypedConversion [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.app (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 0)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))), (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.var 0) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)))))
-- 108_4_root
example : TypedConversion [] [] (.app (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0))))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0))))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0))))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide))))
-- 108_4_body
example : TypedConversion [] [] (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) :=
  chain_endpoints [] [] (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)))))
-- 109_0_root
example : TypedConversion [] [] (.app (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.var 1)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.var 1)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.var 1)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.var 1)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.var 1)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide))))
-- 109_0_body
example : TypedConversion [] [] (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) :=
  chain_endpoints [] [] (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 0)) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))), (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.var 0) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)))))
-- 109_1_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 109_1_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 109_2_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.app (.cn .succ) (.app (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .zero))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.cn .succ) (.cn .zero)))))) (.app (.cn .succ) (.app (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .zero))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.cn .succ) (.cn .zero))))) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.app (.cn .succ) (.app (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .zero))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.cn .succ) (.cn .zero)))))) (.app (.cn .succ) (.app (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .zero))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.cn .succ) (.cn .zero))))) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.app (.cn .succ) (.app (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .zero))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.cn .succ) (.cn .zero))))) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 109_2_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 109_3_root
example : TypedConversion [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) :=
  chain_endpoints [] [] (.app (.lam (.cn .nat) (.var 0)) (.cn .zero)) (.cn .zero) (.cn .nat) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide))))
-- 109_3_body
example : TypedConversion [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) :=
  chain_endpoints [] [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.var 0)) (.var 0))) (.lam (.cn .nat) (.var 0)) (.pi (.cn .nat) (.cn .nat)) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.cn .nat)] (.cn .nat) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.cn .nat)] (.var 0) (.cn .nat) (by decide)) (exactAt_sound [] 101 [(.cn .nat), (.cn .nat)] (.var 0) (.cn .nat) (by decide)))))
-- 109_4_root
example : TypedConversion [] [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) :=
  chain_endpoints [] [] (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) CheckedEnv.empty (TypedChain.step (TypedStep.beta (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [] (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (by decide))))
-- 109_4_body
example : TypedConversion [] [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) :=
  chain_endpoints [] [] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.var 0))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) CheckedEnv.empty (TypedChain.step (TypedStep.lamBody (exactAt_sound [] 101 [] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.sort 1) (by decide)) (TypedStep.beta (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.sort 1) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (by decide)) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))), (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.var 0) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (by decide)))))
-- raw 101/0
example : RawStep [] (.app (.lam (.cn .nat) (.pi (.pi (.lam (.app (.cn .nat) (.cn .zero)) (.lam (.sort 0) (.var 0))) (.sort 1)) (.app (.app (.app (.cn .zero) (.var 1)) (.var 0)) (.cn .zero)))) (.lam (.lam (.var 1) (.app (.sort 2) (.cn .zero))) (.lam (.cn .nat) (.app (.var 2) (.var 2))))) (.pi (.pi (.lam (.app (.cn .nat) (.cn .zero)) (.lam (.sort 0) (.var 0))) (.sort 1)) (.app (.app (.app (.cn .zero) (.lam (.lam (.var 2) (.app (.sort 2) (.cn .zero))) (.lam (.cn .nat) (.app (.var 3) (.var 3))))) (.var 0)) (.cn .zero))) := (RawStep.beta (.cn .nat) (.pi (.pi (.lam (.app (.cn .nat) (.cn .zero)) (.lam (.sort 0) (.var 0))) (.sort 1)) (.app (.app (.app (.cn .zero) (.var 1)) (.var 0)) (.cn .zero))) (.lam (.lam (.var 1) (.app (.sort 2) (.cn .zero))) (.lam (.cn .nat) (.app (.var 2) (.var 2)))))
-- raw 101/1
example : RawStep [] (.app (.cn .nat) (.app (.lam (.cn .nat) (.lam (.app (.pi (.sort 2) (.cn .zero)) (.lam (.pi (.var 2) (.var 3)) (.app (.var 4) (.sort 2)))) (.pi (.lam (.lam (.var 4) (.cn .nat)) (.lam (.var 0) (.cn .zero))) (.app (.app (.sort 1) (.var 5)) (.pi (.cn .nat) (.var 4)))))) (.app (.pi (.var 2) (.cn .nat)) (.cn .nat)))) (.app (.cn .nat) (.lam (.app (.pi (.sort 2) (.cn .zero)) (.lam (.pi (.var 1) (.var 2)) (.app (.var 3) (.sort 2)))) (.pi (.lam (.lam (.var 3) (.cn .nat)) (.lam (.var 0) (.cn .zero))) (.app (.app (.sort 1) (.var 4)) (.pi (.cn .nat) (.var 3)))))) := (RawStep.appArg (.cn .nat) (RawStep.beta (.cn .nat) (.lam (.app (.pi (.sort 2) (.cn .zero)) (.lam (.pi (.var 2) (.var 3)) (.app (.var 4) (.sort 2)))) (.pi (.lam (.lam (.var 4) (.cn .nat)) (.lam (.var 0) (.cn .zero))) (.app (.app (.sort 1) (.var 5)) (.pi (.cn .nat) (.var 4))))) (.app (.pi (.var 2) (.cn .nat)) (.cn .nat))))
-- raw 101/2
example : RawStep [] (.lam (.app (.lam (.cn .nat) (.pi (.app (.pi (.pi (.sort 0) (.cn .nat)) (.pi (.cn .nat) (.var 2))) (.var 0)) (.app (.cn .nat) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.var 0)))))) (.cn .zero)) (.cn .nat)) (.lam (.pi (.app (.pi (.pi (.sort 0) (.cn .nat)) (.pi (.cn .nat) (.cn .zero))) (.cn .zero)) (.app (.cn .nat) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.var 0))))) (.cn .nat)) := (RawStep.lamDomain (.cn .nat) (RawStep.beta (.cn .nat) (.pi (.app (.pi (.pi (.sort 0) (.cn .nat)) (.pi (.cn .nat) (.var 2))) (.var 0)) (.app (.cn .nat) (.pi (.lam (.cn .nat) (.cn .nat)) (.lam (.cn .zero) (.var 0))))) (.cn .zero)))
-- raw 101/3
example : RawStep [] (.app (.cn .nat) (.pi (.cn .nat) (.app (.lam (.cn .nat) (.lam (.app (.sort 0) (.lam (.cn .zero) (.cn .zero))) (.cn .zero))) (.lam (.sort 1) (.app (.cn .nat) (.lam (.cn .nat) (.var 1))))))) (.app (.cn .nat) (.pi (.cn .nat) (.lam (.app (.sort 0) (.lam (.cn .zero) (.cn .zero))) (.cn .zero)))) := (RawStep.appArg (.cn .nat) (RawStep.piBody (.cn .nat) (RawStep.beta (.cn .nat) (.lam (.app (.sort 0) (.lam (.cn .zero) (.cn .zero))) (.cn .zero)) (.lam (.sort 1) (.app (.cn .nat) (.lam (.cn .nat) (.var 1)))))))
-- raw 101/4
example : RawStep [] (.lam (.cn .nat) (.lam (.app (.lam (.cn .nat) (.app (.lam (.pi (.lam (.sort 0) (.cn .nat)) (.cn .nat)) (.app (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.var 5)))) (.app (.sort 2) (.lam (.pi (.sort 0) (.cn .nat)) (.lam (.cn .zero) (.sort 2)))))) (.pi (.lam (.pi (.sort 2) (.cn .nat)) (.app (.sort 1) (.cn .nat))) (.lam (.var 2) (.pi (.cn .zero) (.sort 0))))) (.cn .nat))) (.lam (.cn .nat) (.lam (.app (.lam (.pi (.lam (.sort 0) (.cn .nat)) (.cn .nat)) (.app (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.var 4)))) (.app (.sort 2) (.lam (.pi (.sort 0) (.cn .nat)) (.lam (.cn .zero) (.sort 2))))) (.cn .nat))) := (RawStep.lamBody (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.beta (.cn .nat) (.app (.lam (.pi (.lam (.sort 0) (.cn .nat)) (.cn .nat)) (.app (.pi (.cn .nat) (.cn .zero)) (.pi (.cn .zero) (.var 5)))) (.app (.sort 2) (.lam (.pi (.sort 0) (.cn .nat)) (.lam (.cn .zero) (.sort 2))))) (.pi (.lam (.pi (.sort 2) (.cn .nat)) (.app (.sort 1) (.cn .nat))) (.lam (.var 2) (.pi (.cn .zero) (.sort 0)))))))
-- raw 101/5
example : RawStep [] (.app (.app (.lam (.cn .nat) (.app (.app (.lam (.pi (.cn .zero) (.sort 1)) (.lam (.var 0) (.cn .nat))) (.pi (.pi (.var 2) (.sort 0)) (.var 0))) (.app (.lam (.pi (.sort 0) (.cn .zero)) (.app (.sort 2) (.sort 2))) (.sort 1)))) (.var 1)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .zero) (.sort 1)) (.lam (.var 0) (.cn .nat))) (.pi (.pi (.var 1) (.sort 0)) (.var 0))) (.app (.lam (.pi (.sort 0) (.cn .zero)) (.app (.sort 2) (.sort 2))) (.sort 1))) (.cn .nat)) := (RawStep.appFun (.cn .nat) (RawStep.beta (.cn .nat) (.app (.app (.lam (.pi (.cn .zero) (.sort 1)) (.lam (.var 0) (.cn .nat))) (.pi (.pi (.var 2) (.sort 0)) (.var 0))) (.app (.lam (.pi (.sort 0) (.cn .zero)) (.app (.sort 2) (.sort 2))) (.sort 1))) (.var 1)))
-- raw 101/6
example : RawStep [] (.app (.cn .nat) (.pi (.app (.cn .nat) (.app (.lam (.cn .nat) (.app (.sort 1) (.pi (.lam (.app (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.lam (.var 2) (.var 4)))))) (.cn .nat))) (.cn .nat))) (.app (.cn .nat) (.pi (.app (.cn .nat) (.app (.sort 1) (.pi (.lam (.app (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 3)))))) (.cn .nat))) := (RawStep.appArg (.cn .nat) (RawStep.piDomain (.cn .nat) (RawStep.appArg (.cn .nat) (RawStep.beta (.cn .nat) (.app (.sort 1) (.pi (.lam (.app (.cn .nat) (.sort 0)) (.pi (.cn .zero) (.sort 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.lam (.var 2) (.var 4))))) (.cn .nat)))))
-- raw 101/7
example : RawStep [] (.lam (.app (.lam (.cn .nat) (.app (.lam (.cn .nat) (.sort 2)) (.app (.cn .zero) (.lam (.cn .zero) (.cn .zero))))) (.cn .nat)) (.cn .nat)) (.lam (.app (.lam (.cn .nat) (.sort 2)) (.cn .nat)) (.cn .nat)) := (RawStep.lamDomain (.cn .nat) (RawStep.appFun (.cn .nat) (RawStep.lamBody (.cn .nat) (RawStep.beta (.cn .nat) (.sort 2) (.app (.cn .zero) (.lam (.cn .zero) (.cn .zero)))))))
-- raw 102/0
example : RawStep [] (.app (.cn .nat) (.app (.lam (.cn .nat) (.lam (.pi (.app (.pi (.cn .zero) (.sort 2)) (.app (.cn .nat) (.var 2))) (.pi (.cn .nat) (.pi (.cn .zero) (.cn .nat)))) (.app (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.var 3))) (.sort 1)))) (.app (.app (.pi (.cn .nat) (.var 0)) (.pi (.var 0) (.cn .nat))) (.pi (.lam (.sort 0) (.cn .zero)) (.sort 1))))) (.app (.cn .nat) (.lam (.pi (.app (.pi (.cn .zero) (.sort 2)) (.app (.cn .nat) (.var 1))) (.pi (.cn .nat) (.pi (.cn .zero) (.cn .nat)))) (.app (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.var 2))) (.sort 1)))) := (RawStep.appArg (.cn .nat) (RawStep.beta (.cn .nat) (.lam (.pi (.app (.pi (.cn .zero) (.sort 2)) (.app (.cn .nat) (.var 2))) (.pi (.cn .nat) (.pi (.cn .zero) (.cn .nat)))) (.app (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.cn .zero) (.var 3))) (.sort 1))) (.app (.app (.pi (.cn .nat) (.var 0)) (.pi (.var 0) (.cn .nat))) (.pi (.lam (.sort 0) (.cn .zero)) (.sort 1)))))
-- raw 102/1
example : RawStep [] (.pi (.lam (.lam (.app (.lam (.cn .nat) (.sort 0)) (.lam (.lam (.cn .zero) (.app (.cn .zero) (.var 0))) (.lam (.cn .zero) (.lam (.cn .nat) (.cn .zero))))) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.pi (.lam (.lam (.sort 0) (.cn .nat)) (.cn .nat)) (.cn .nat)) := (RawStep.piDomain (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.beta (.cn .nat) (.sort 0) (.lam (.lam (.cn .zero) (.app (.cn .zero) (.var 0))) (.lam (.cn .zero) (.lam (.cn .nat) (.cn .zero))))))))
-- raw 102/2
example : RawStep [] (.lam (.cn .nat) (.pi (.app (.lam (.cn .nat) (.sort 0)) (.app (.lam (.app (.cn .zero) (.sort 0)) (.app (.var 0) (.cn .zero))) (.pi (.pi (.cn .zero) (.var 0)) (.sort 1)))) (.cn .nat))) (.lam (.cn .nat) (.pi (.sort 0) (.cn .nat))) := (RawStep.lamBody (.cn .nat) (RawStep.piDomain (.cn .nat) (RawStep.beta (.cn .nat) (.sort 0) (.app (.lam (.app (.cn .zero) (.sort 0)) (.app (.var 0) (.cn .zero))) (.pi (.pi (.cn .zero) (.var 0)) (.sort 1))))))
-- raw 102/3
example : RawStep [] (.app (.app (.lam (.cn .nat) (.app (.lam (.var 2) (.lam (.lam (.cn .nat) (.var 0)) (.app (.sort 0) (.cn .nat)))) (.lam (.app (.pi (.var 0) (.var 2)) (.app (.sort 1) (.cn .nat))) (.app (.pi (.var 2) (.cn .nat)) (.lam (.cn .nat) (.var 2)))))) (.cn .zero)) (.cn .nat)) (.app (.app (.lam (.var 1) (.lam (.lam (.cn .nat) (.var 0)) (.app (.sort 0) (.cn .nat)))) (.lam (.app (.pi (.cn .zero) (.var 1)) (.app (.sort 1) (.cn .nat))) (.app (.pi (.var 1) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .nat)) := (RawStep.appFun (.cn .nat) (RawStep.beta (.cn .nat) (.app (.lam (.var 2) (.lam (.lam (.cn .nat) (.var 0)) (.app (.sort 0) (.cn .nat)))) (.lam (.app (.pi (.var 0) (.var 2)) (.app (.sort 1) (.cn .nat))) (.app (.pi (.var 2) (.cn .nat)) (.lam (.cn .nat) (.var 2))))) (.cn .zero)))
-- raw 102/4
example : RawStep [] (.lam (.app (.lam (.cn .nat) (.lam (.app (.sort 0) (.app (.pi (.cn .nat) (.sort 1)) (.lam (.var 0) (.sort 2)))) (.lam (.var 1) (.cn .zero)))) (.app (.app (.var 0) (.app (.sort 0) (.cn .nat))) (.app (.pi (.cn .zero) (.var 1)) (.cn .zero)))) (.cn .nat)) (.lam (.lam (.app (.sort 0) (.app (.pi (.cn .nat) (.sort 1)) (.lam (.app (.app (.var 0) (.app (.sort 0) (.cn .nat))) (.app (.pi (.cn .zero) (.var 1)) (.cn .zero))) (.sort 2)))) (.lam (.app (.app (.var 1) (.app (.sort 0) (.cn .nat))) (.app (.pi (.cn .zero) (.var 2)) (.cn .zero))) (.cn .zero))) (.cn .nat)) := (RawStep.lamDomain (.cn .nat) (RawStep.beta (.cn .nat) (.lam (.app (.sort 0) (.app (.pi (.cn .nat) (.sort 1)) (.lam (.var 0) (.sort 2)))) (.lam (.var 1) (.cn .zero))) (.app (.app (.var 0) (.app (.sort 0) (.cn .nat))) (.app (.pi (.cn .zero) (.var 1)) (.cn .zero)))))
-- raw 102/5
example : RawStep [] (.app (.cn .nat) (.app (.lam (.app (.lam (.cn .nat) (.cn .zero)) (.app (.pi (.lam (.cn .zero) (.sort 1)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .nat)) (.pi (.cn .nat) (.sort 2))))) (.cn .nat)) (.cn .nat))) (.app (.cn .nat) (.app (.lam (.cn .zero) (.cn .nat)) (.cn .nat))) := (RawStep.appArg (.cn .nat) (RawStep.appFun (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.beta (.cn .nat) (.cn .zero) (.app (.pi (.lam (.cn .zero) (.sort 1)) (.lam (.cn .nat) (.cn .zero))) (.lam (.app (.cn .zero) (.cn .nat)) (.pi (.cn .nat) (.sort 2))))))))
-- raw 102/6
example : RawStep [] (.app (.cn .nat) (.app (.cn .nat) (.lam (.cn .nat) (.app (.lam (.cn .nat) (.pi (.app (.pi (.var 2) (.lam (.sort 0) (.sort 0))) (.app (.pi (.var 2) (.var 1)) (.cn .zero))) (.pi (.pi (.app (.var 0) (.sort 1)) (.sort 0)) (.pi (.cn .zero) (.lam (.sort 2) (.sort 0)))))) (.pi (.var 2) (.app (.pi (.cn .zero) (.sort 0)) (.var 2))))))) (.app (.cn .nat) (.app (.cn .nat) (.lam (.cn .nat) (.pi (.app (.pi (.var 1) (.lam (.sort 0) (.sort 0))) (.app (.pi (.var 1) (.pi (.var 3) (.app (.pi (.cn .zero) (.sort 0)) (.var 3)))) (.cn .zero))) (.pi (.pi (.app (.var 0) (.sort 1)) (.sort 0)) (.pi (.cn .zero) (.lam (.sort 2) (.sort 0)))))))) := (RawStep.appArg (.cn .nat) (RawStep.appArg (.cn .nat) (RawStep.lamBody (.cn .nat) (RawStep.beta (.cn .nat) (.pi (.app (.pi (.var 2) (.lam (.sort 0) (.sort 0))) (.app (.pi (.var 2) (.var 1)) (.cn .zero))) (.pi (.pi (.app (.var 0) (.sort 1)) (.sort 0)) (.pi (.cn .zero) (.lam (.sort 2) (.sort 0))))) (.pi (.var 2) (.app (.pi (.cn .zero) (.sort 0)) (.var 2)))))))
-- raw 102/7
example : RawStep [] (.lam (.cn .nat) (.pi (.lam (.app (.lam (.cn .nat) (.lam (.app (.pi (.lam (.var 2) (.cn .nat)) (.app (.cn .zero) (.cn .zero))) (.cn .zero)) (.pi (.lam (.cn .nat) (.app (.sort 2) (.cn .nat))) (.lam (.app (.var 1) (.cn .nat)) (.pi (.cn .nat) (.cn .zero)))))) (.cn .nat)) (.cn .nat)) (.cn .nat))) (.lam (.cn .nat) (.pi (.lam (.lam (.app (.pi (.lam (.var 1) (.cn .nat)) (.app (.cn .zero) (.cn .zero))) (.cn .zero)) (.pi (.lam (.cn .nat) (.app (.sort 2) (.cn .nat))) (.lam (.app (.var 1) (.cn .nat)) (.pi (.cn .nat) (.cn .zero))))) (.cn .nat)) (.cn .nat))) := (RawStep.lamBody (.cn .nat) (RawStep.piDomain (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.beta (.cn .nat) (.lam (.app (.pi (.lam (.var 2) (.cn .nat)) (.app (.cn .zero) (.cn .zero))) (.cn .zero)) (.pi (.lam (.cn .nat) (.app (.sort 2) (.cn .nat))) (.lam (.app (.var 1) (.cn .nat)) (.pi (.cn .nat) (.cn .zero))))) (.cn .nat)))))
-- raw 103/0
example : RawStep [] (.pi (.app (.app (.lam (.cn .nat) (.pi (.pi (.lam (.lam (.sort 0) (.var 3)) (.lam (.cn .nat) (.cn .zero))) (.cn .zero)) (.var 5))) (.cn .zero)) (.cn .nat)) (.cn .nat)) (.pi (.app (.pi (.pi (.lam (.lam (.sort 0) (.var 2)) (.lam (.cn .nat) (.cn .zero))) (.cn .zero)) (.var 4)) (.cn .nat)) (.cn .nat)) := (RawStep.piDomain (.cn .nat) (RawStep.appFun (.cn .nat) (RawStep.beta (.cn .nat) (.pi (.pi (.lam (.lam (.sort 0) (.var 3)) (.lam (.cn .nat) (.cn .zero))) (.cn .zero)) (.var 5)) (.cn .zero))))
-- raw 103/1
example : RawStep [] (.lam (.pi (.cn .nat) (.app (.app (.lam (.cn .nat) (.cn .nat)) (.pi (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.var 4) (.var 0))) (.cn .nat))) (.cn .nat))) (.cn .nat)) (.lam (.pi (.cn .nat) (.app (.cn .nat) (.cn .nat))) (.cn .nat)) := (RawStep.lamDomain (.cn .nat) (RawStep.piBody (.cn .nat) (RawStep.appFun (.cn .nat) (RawStep.beta (.cn .nat) (.cn .nat) (.pi (.app (.lam (.cn .zero) (.cn .nat)) (.lam (.var 4) (.var 0))) (.cn .nat))))))
-- raw 103/2
example : RawStep [] (.app (.lam (.cn .nat) (.pi (.pi (.lam (.lam (.cn .zero) (.var 0)) (.pi (.cn .zero) (.cn .nat))) (.pi (.var 0) (.cn .nat))) (.pi (.lam (.app (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.sort 1))) (.pi (.lam (.var 4) (.sort 1)) (.pi (.sort 1) (.cn .zero)))))) (.pi (.app (.pi (.cn .zero) (.sort 1)) (.cn .zero)) (.pi (.pi (.sort 2) (.cn .nat)) (.app (.cn .zero) (.cn .nat))))) (.pi (.pi (.lam (.lam (.cn .zero) (.var 0)) (.pi (.cn .zero) (.cn .nat))) (.pi (.var 0) (.cn .nat))) (.pi (.lam (.app (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.sort 1))) (.pi (.lam (.var 3) (.sort 1)) (.pi (.sort 1) (.cn .zero))))) := (RawStep.beta (.cn .nat) (.pi (.pi (.lam (.lam (.cn .zero) (.var 0)) (.pi (.cn .zero) (.cn .nat))) (.pi (.var 0) (.cn .nat))) (.pi (.lam (.app (.cn .nat) (.sort 1)) (.lam (.cn .zero) (.sort 1))) (.pi (.lam (.var 4) (.sort 1)) (.pi (.sort 1) (.cn .zero))))) (.pi (.app (.pi (.cn .zero) (.sort 1)) (.cn .zero)) (.pi (.pi (.sort 2) (.cn .nat)) (.app (.cn .zero) (.cn .nat)))))
-- raw 103/3
example : RawStep [] (.pi (.cn .nat) (.lam (.cn .nat) (.app (.cn .nat) (.app (.lam (.cn .nat) (.app (.sort 1) (.var 0))) (.pi (.cn .nat) (.cn .zero)))))) (.pi (.cn .nat) (.lam (.cn .nat) (.app (.cn .nat) (.app (.sort 1) (.pi (.cn .nat) (.cn .zero)))))) := (RawStep.piBody (.cn .nat) (RawStep.lamBody (.cn .nat) (RawStep.appArg (.cn .nat) (RawStep.beta (.cn .nat) (.app (.sort 1) (.var 0)) (.pi (.cn .nat) (.cn .zero))))))
-- raw 103/4
example : RawStep [] (.app (.lam (.cn .nat) (.app (.app (.app (.lam (.cn .zero) (.sort 0)) (.app (.cn .nat) (.cn .nat))) (.pi (.lam (.cn .zero) (.cn .zero)) (.lam (.sort 2) (.var 1)))) (.lam (.app (.app (.cn .nat) (.cn .zero)) (.cn .nat)) (.lam (.app (.sort 0) (.var 0)) (.lam (.sort 1) (.cn .zero)))))) (.pi (.pi (.lam (.cn .nat) (.var 0)) (.pi (.cn .zero) (.sort 1))) (.app (.app (.var 1) (.sort 1)) (.lam (.cn .nat) (.cn .nat))))) (.app (.app (.app (.lam (.cn .zero) (.sort 0)) (.app (.cn .nat) (.cn .nat))) (.pi (.lam (.cn .zero) (.cn .zero)) (.lam (.sort 2) (.var 1)))) (.lam (.app (.app (.cn .nat) (.cn .zero)) (.cn .nat)) (.lam (.app (.sort 0) (.var 0)) (.lam (.sort 1) (.cn .zero))))) := (RawStep.beta (.cn .nat) (.app (.app (.app (.lam (.cn .zero) (.sort 0)) (.app (.cn .nat) (.cn .nat))) (.pi (.lam (.cn .zero) (.cn .zero)) (.lam (.sort 2) (.var 1)))) (.lam (.app (.app (.cn .nat) (.cn .zero)) (.cn .nat)) (.lam (.app (.sort 0) (.var 0)) (.lam (.sort 1) (.cn .zero))))) (.pi (.pi (.lam (.cn .nat) (.var 0)) (.pi (.cn .zero) (.sort 1))) (.app (.app (.var 1) (.sort 1)) (.lam (.cn .nat) (.cn .nat)))))
-- raw 103/5
example : RawStep [] (.app (.cn .nat) (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero))) (.app (.cn .nat) (.cn .zero)) := (RawStep.appArg (.cn .nat) (RawStep.beta (.cn .nat) (.cn .zero) (.cn .zero)))
-- raw 103/6
example : RawStep [] (.app (.lam (.cn .nat) (.lam (.cn .zero) (.pi (.sort 1) (.pi (.var 0) (.pi (.sort 2) (.cn .nat)))))) (.app (.pi (.pi (.sort 1) (.cn .nat)) (.lam (.var 2) (.sort 2))) (.pi (.cn .zero) (.pi (.var 2) (.cn .zero))))) (.lam (.cn .zero) (.pi (.sort 1) (.pi (.var 0) (.pi (.sort 2) (.cn .nat))))) := (RawStep.beta (.cn .nat) (.lam (.cn .zero) (.pi (.sort 1) (.pi (.var 0) (.pi (.sort 2) (.cn .nat))))) (.app (.pi (.pi (.sort 1) (.cn .nat)) (.lam (.var 2) (.sort 2))) (.pi (.cn .zero) (.pi (.var 2) (.cn .zero)))))
-- raw 103/7
example : RawStep [] (.pi (.lam (.lam (.app (.lam (.cn .nat) (.app (.lam (.lam (.pi (.var 4) (.var 4)) (.app (.cn .zero) (.cn .zero))) (.lam (.lam (.cn .zero) (.sort 0)) (.pi (.var 3) (.sort 0)))) (.pi (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.sort 0))) (.var 4)))) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.pi (.lam (.lam (.app (.lam (.lam (.pi (.var 3) (.var 3)) (.app (.cn .zero) (.cn .zero))) (.lam (.lam (.cn .zero) (.sort 0)) (.pi (.var 2) (.sort 0)))) (.pi (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.sort 0))) (.var 3))) (.cn .nat)) (.cn .nat)) (.cn .nat)) := (RawStep.piDomain (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.beta (.cn .nat) (.app (.lam (.lam (.pi (.var 4) (.var 4)) (.app (.cn .zero) (.cn .zero))) (.lam (.lam (.cn .zero) (.sort 0)) (.pi (.var 3) (.sort 0)))) (.pi (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.cn .nat) (.sort 0))) (.var 4))) (.cn .nat)))))
-- raw 104/0
example : RawStep [] (.app (.cn .nat) (.pi (.app (.lam (.cn .nat) (.cn .zero)) (.sort 1)) (.cn .nat))) (.app (.cn .nat) (.pi (.cn .zero) (.cn .nat))) := (RawStep.appArg (.cn .nat) (RawStep.piDomain (.cn .nat) (RawStep.beta (.cn .nat) (.cn .zero) (.sort 1))))
-- raw 104/1
example : RawStep [] (.app (.cn .nat) (.app (.lam (.cn .nat) (.app (.app (.app (.lam (.var 0) (.sort 2)) (.app (.var 0) (.var 0))) (.pi (.app (.var 0) (.cn .zero)) (.cn .nat))) (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.sort 2))) (.lam (.cn .zero) (.pi (.cn .nat) (.sort 1)))))) (.lam (.app (.app (.cn .zero) (.sort 1)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.var 1) (.cn .zero)))))) (.app (.cn .nat) (.app (.app (.app (.lam (.lam (.app (.app (.cn .zero) (.sort 1)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.var 1) (.cn .zero)))) (.sort 2)) (.app (.lam (.app (.app (.cn .zero) (.sort 1)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.var 1) (.cn .zero)))) (.lam (.app (.app (.cn .zero) (.sort 1)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.var 1) (.cn .zero)))))) (.pi (.app (.lam (.app (.app (.cn .zero) (.sort 1)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.var 1) (.cn .zero)))) (.cn .zero)) (.cn .nat))) (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.sort 2))) (.lam (.cn .zero) (.pi (.cn .nat) (.sort 1)))))) := (RawStep.appArg (.cn .nat) (RawStep.beta (.cn .nat) (.app (.app (.app (.lam (.var 0) (.sort 2)) (.app (.var 0) (.var 0))) (.pi (.app (.var 0) (.cn .zero)) (.cn .nat))) (.pi (.pi (.app (.cn .nat) (.cn .zero)) (.lam (.cn .nat) (.sort 2))) (.lam (.cn .zero) (.pi (.cn .nat) (.sort 1))))) (.lam (.app (.app (.cn .zero) (.sort 1)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .zero)) (.lam (.var 1) (.cn .zero))))))
-- raw 104/2
example : RawStep [] (.app (.lam (.cn .nat) (.app (.lam (.cn .nat) (.pi (.pi (.lam (.app (.cn .zero) (.var 0)) (.lam (.var 0) (.cn .nat))) (.pi (.var 5) (.sort 1))) (.pi (.app (.app (.var 0) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.cn .nat)))) (.pi (.pi (.app (.sort 0) (.var 1)) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.var 5) (.sort 1)) (.app (.cn .zero) (.cn .zero)))))) (.cn .nat)) (.app (.lam (.cn .nat) (.pi (.pi (.lam (.app (.cn .zero) (.pi (.pi (.app (.sort 0) (.var 1)) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.var 5) (.sort 1)) (.app (.cn .zero) (.cn .zero))))) (.lam (.var 0) (.cn .nat))) (.pi (.var 4) (.sort 1))) (.pi (.app (.app (.var 0) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.cn .nat)))) (.cn .nat)) := (RawStep.appFun (.cn .nat) (RawStep.lamBody (.cn .nat) (RawStep.beta (.cn .nat) (.pi (.pi (.lam (.app (.cn .zero) (.var 0)) (.lam (.var 0) (.cn .nat))) (.pi (.var 5) (.sort 1))) (.pi (.app (.app (.var 0) (.cn .zero)) (.lam (.cn .nat) (.cn .zero))) (.cn .nat))) (.pi (.pi (.app (.sort 0) (.var 1)) (.lam (.cn .zero) (.cn .zero))) (.app (.app (.var 5) (.sort 1)) (.app (.cn .zero) (.cn .zero)))))))
-- raw 104/3
example : RawStep [] (.app (.cn .nat) (.lam (.app (.cn .nat) (.app (.lam (.cn .nat) (.var 1)) (.sort 1))) (.cn .nat))) (.app (.cn .nat) (.lam (.app (.cn .nat) (.var 0)) (.cn .nat))) := (RawStep.appArg (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.appArg (.cn .nat) (RawStep.beta (.cn .nat) (.var 1) (.sort 1)))))
-- raw 104/4
example : RawStep [] (.pi (.cn .nat) (.pi (.cn .nat) (.app (.lam (.cn .nat) (.pi (.lam (.app (.app (.cn .zero) (.var 0)) (.sort 1)) (.pi (.app (.sort 2) (.cn .zero)) (.sort 1))) (.lam (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.sort 2) (.cn .zero))) (.var 1)))) (.pi (.cn .nat) (.pi (.pi (.var 3) (.var 4)) (.pi (.cn .zero) (.cn .nat))))))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.lam (.app (.app (.cn .zero) (.pi (.cn .nat) (.pi (.pi (.var 3) (.var 4)) (.pi (.cn .zero) (.cn .nat))))) (.sort 1)) (.pi (.app (.sort 2) (.cn .zero)) (.sort 1))) (.lam (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.sort 2) (.cn .zero))) (.var 1))))) := (RawStep.piBody (.cn .nat) (RawStep.piBody (.cn .nat) (RawStep.beta (.cn .nat) (.pi (.lam (.app (.app (.cn .zero) (.var 0)) (.sort 1)) (.pi (.app (.sort 2) (.cn .zero)) (.sort 1))) (.lam (.lam (.app (.cn .nat) (.cn .nat)) (.pi (.sort 2) (.cn .zero))) (.var 1))) (.pi (.cn .nat) (.pi (.pi (.var 3) (.var 4)) (.pi (.cn .zero) (.cn .nat)))))))
-- raw 104/5
example : RawStep [] (.app (.cn .nat) (.app (.cn .nat) (.app (.app (.lam (.cn .nat) (.cn .nat)) (.lam (.pi (.lam (.cn .zero) (.sort 2)) (.pi (.sort 0) (.var 0))) (.pi (.app (.cn .zero) (.sort 2)) (.cn .zero)))) (.cn .nat)))) (.app (.cn .nat) (.app (.cn .nat) (.app (.cn .nat) (.cn .nat)))) := (RawStep.appArg (.cn .nat) (RawStep.appArg (.cn .nat) (RawStep.appFun (.cn .nat) (RawStep.beta (.cn .nat) (.cn .nat) (.lam (.pi (.lam (.cn .zero) (.sort 2)) (.pi (.sort 0) (.var 0))) (.pi (.app (.cn .zero) (.sort 2)) (.cn .zero)))))))
-- raw 104/6
example : RawStep [] (.app (.cn .nat) (.app (.lam (.cn .nat) (.app (.lam (.cn .nat) (.pi (.lam (.app (.var 5) (.sort 2)) (.sort 1)) (.cn .zero))) (.lam (.var 2) (.app (.pi (.cn .zero) (.sort 2)) (.lam (.sort 1) (.sort 2)))))) (.cn .nat))) (.app (.cn .nat) (.app (.lam (.cn .nat) (.pi (.lam (.app (.var 4) (.sort 2)) (.sort 1)) (.cn .zero))) (.cn .nat))) := (RawStep.appArg (.cn .nat) (RawStep.appFun (.cn .nat) (RawStep.lamBody (.cn .nat) (RawStep.beta (.cn .nat) (.pi (.lam (.app (.var 5) (.sort 2)) (.sort 1)) (.cn .zero)) (.lam (.var 2) (.app (.pi (.cn .zero) (.sort 2)) (.lam (.sort 1) (.sort 2))))))))
-- raw 104/7
example : RawStep [] (.lam (.cn .nat) (.pi (.cn .nat) (.app (.lam (.cn .nat) (.app (.pi (.cn .zero) (.lam (.pi (.sort 2) (.cn .zero)) (.sort 2))) (.lam (.cn .nat) (.pi (.lam (.cn .zero) (.var 5)) (.pi (.sort 0) (.cn .nat)))))) (.pi (.pi (.sort 0) (.sort 0)) (.cn .zero))))) (.lam (.cn .nat) (.pi (.cn .nat) (.app (.pi (.cn .zero) (.lam (.pi (.sort 2) (.cn .zero)) (.sort 2))) (.lam (.cn .nat) (.pi (.lam (.cn .zero) (.var 4)) (.pi (.sort 0) (.cn .nat))))))) := (RawStep.lamBody (.cn .nat) (RawStep.piBody (.cn .nat) (RawStep.beta (.cn .nat) (.app (.pi (.cn .zero) (.lam (.pi (.sort 2) (.cn .zero)) (.sort 2))) (.lam (.cn .nat) (.pi (.lam (.cn .zero) (.var 5)) (.pi (.sort 0) (.cn .nat))))) (.pi (.pi (.sort 0) (.sort 0)) (.cn .zero)))))
-- raw 105/0
example : RawStep [] (.app (.lam (.app (.lam (.cn .nat) (.app (.pi (.var 2) (.lam (.pi (.sort 2) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))) (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.cn .zero))) (.cn .nat)))) (.lam (.pi (.lam (.cn .nat) (.cn .nat)) (.var 0)) (.pi (.pi (.var 3) (.sort 1)) (.var 0)))) (.cn .nat)) (.cn .nat)) (.app (.lam (.app (.pi (.var 1) (.lam (.pi (.sort 2) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))) (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.cn .zero))) (.cn .nat))) (.cn .nat)) (.cn .nat)) := (RawStep.appFun (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.beta (.cn .nat) (.app (.pi (.var 2) (.lam (.pi (.sort 2) (.cn .zero)) (.app (.cn .nat) (.cn .nat)))) (.lam (.app (.app (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.cn .zero))) (.cn .nat))) (.lam (.pi (.lam (.cn .nat) (.cn .nat)) (.var 0)) (.pi (.pi (.var 3) (.sort 1)) (.var 0))))))
-- raw 105/1
example : RawStep [] (.app (.lam (.cn .nat) (.pi (.cn .nat) (.pi (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.sort 0))) (.pi (.lam (.cn .nat) (.cn .nat)) (.pi (.var 4) (.sort 1)))))) (.cn .nat)) (.pi (.cn .nat) (.pi (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.sort 0))) (.pi (.lam (.cn .nat) (.cn .nat)) (.pi (.var 3) (.sort 1))))) := (RawStep.beta (.cn .nat) (.pi (.cn .nat) (.pi (.lam (.pi (.cn .zero) (.cn .zero)) (.pi (.sort 1) (.sort 0))) (.pi (.lam (.cn .nat) (.cn .nat)) (.pi (.var 4) (.sort 1))))) (.cn .nat))
-- raw 105/2
example : RawStep [] (.app (.lam (.cn .nat) (.app (.var 0) (.cn .zero))) (.pi (.lam (.pi (.sort 2) (.cn .zero)) (.sort 2)) (.sort 2))) (.app (.pi (.lam (.pi (.sort 2) (.cn .zero)) (.sort 2)) (.sort 2)) (.cn .zero)) := (RawStep.beta (.cn .nat) (.app (.var 0) (.cn .zero)) (.pi (.lam (.pi (.sort 2) (.cn .zero)) (.sort 2)) (.sort 2)))
-- raw 105/3
example : RawStep [] (.lam (.cn .nat) (.pi (.cn .nat) (.app (.lam (.cn .nat) (.var 5)) (.sort 0)))) (.lam (.cn .nat) (.pi (.cn .nat) (.var 4))) := (RawStep.lamBody (.cn .nat) (RawStep.piBody (.cn .nat) (RawStep.beta (.cn .nat) (.var 5) (.sort 0))))
-- raw 105/4
example : RawStep [] (.app (.app (.lam (.app (.lam (.cn .nat) (.lam (.sort 0) (.lam (.app (.pi (.var 4) (.sort 1)) (.pi (.cn .zero) (.var 0))) (.cn .nat)))) (.pi (.cn .zero) (.lam (.var 4) (.cn .zero)))) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.app (.app (.lam (.lam (.sort 0) (.lam (.app (.pi (.var 3) (.sort 1)) (.pi (.cn .zero) (.var 0))) (.cn .nat))) (.cn .nat)) (.cn .nat)) (.cn .nat)) := (RawStep.appFun (.cn .nat) (RawStep.appFun (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.beta (.cn .nat) (.lam (.sort 0) (.lam (.app (.pi (.var 4) (.sort 1)) (.pi (.cn .zero) (.var 0))) (.cn .nat))) (.pi (.cn .zero) (.lam (.var 4) (.cn .zero)))))))
-- raw 105/5
example : RawStep [] (.app (.lam (.cn .nat) (.lam (.cn .nat) (.pi (.pi (.pi (.sort 2) (.cn .nat)) (.lam (.cn .nat) (.sort 0))) (.app (.lam (.cn .nat) (.var 2)) (.pi (.cn .nat) (.sort 0)))))) (.pi (.app (.pi (.var 1) (.sort 0)) (.app (.var 2) (.var 3))) (.app (.app (.sort 0) (.cn .zero)) (.lam (.cn .zero) (.sort 0))))) (.lam (.cn .nat) (.pi (.pi (.pi (.sort 2) (.cn .nat)) (.lam (.cn .nat) (.sort 0))) (.app (.lam (.cn .nat) (.var 2)) (.pi (.cn .nat) (.sort 0))))) := (RawStep.beta (.cn .nat) (.lam (.cn .nat) (.pi (.pi (.pi (.sort 2) (.cn .nat)) (.lam (.cn .nat) (.sort 0))) (.app (.lam (.cn .nat) (.var 2)) (.pi (.cn .nat) (.sort 0))))) (.pi (.app (.pi (.var 1) (.sort 0)) (.app (.var 2) (.var 3))) (.app (.app (.sort 0) (.cn .zero)) (.lam (.cn .zero) (.sort 0)))))
-- raw 105/6
example : RawStep [] (.app (.cn .nat) (.app (.app (.lam (.cn .nat) (.pi (.app (.sort 2) (.pi (.cn .zero) (.lam (.cn .zero) (.var 5)))) (.sort 1))) (.lam (.app (.lam (.var 1) (.var 0)) (.sort 0)) (.pi (.lam (.cn .nat) (.cn .zero)) (.cn .nat)))) (.cn .nat))) (.app (.cn .nat) (.app (.pi (.app (.sort 2) (.pi (.cn .zero) (.lam (.cn .zero) (.var 4)))) (.sort 1)) (.cn .nat))) := (RawStep.appArg (.cn .nat) (RawStep.appFun (.cn .nat) (RawStep.beta (.cn .nat) (.pi (.app (.sort 2) (.pi (.cn .zero) (.lam (.cn .zero) (.var 5)))) (.sort 1)) (.lam (.app (.lam (.var 1) (.var 0)) (.sort 0)) (.pi (.lam (.cn .nat) (.cn .zero)) (.cn .nat))))))
-- raw 105/7
example : RawStep [] (.pi (.cn .nat) (.pi (.cn .nat) (.lam (.app (.lam (.cn .nat) (.pi (.var 5) (.app (.lam (.lam (.cn .zero) (.var 0)) (.lam (.cn .zero) (.var 9))) (.lam (.cn .nat) (.app (.cn .nat) (.cn .zero)))))) (.cn .nat)) (.cn .nat)))) (.pi (.cn .nat) (.pi (.cn .nat) (.lam (.pi (.var 4) (.app (.lam (.lam (.cn .zero) (.var 0)) (.lam (.cn .zero) (.var 8))) (.lam (.cn .nat) (.app (.cn .nat) (.cn .zero))))) (.cn .nat)))) := (RawStep.piBody (.cn .nat) (RawStep.piBody (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.beta (.cn .nat) (.pi (.var 5) (.app (.lam (.lam (.cn .zero) (.var 0)) (.lam (.cn .zero) (.var 9))) (.lam (.cn .nat) (.app (.cn .nat) (.cn .zero))))) (.cn .nat)))))
-- raw 106/0
example : RawStep [] (.app (.lam (.cn .nat) (.lam (.cn .nat) (.pi (.app (.sort 0) (.lam (.cn .zero) (.sort 1))) (.pi (.sort 0) (.app (.sort 1) (.cn .zero)))))) (.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.cn .nat)) (.lam (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.sort 0))))) (.lam (.cn .nat) (.pi (.app (.sort 0) (.lam (.cn .zero) (.sort 1))) (.pi (.sort 0) (.app (.sort 1) (.cn .zero))))) := (RawStep.beta (.cn .nat) (.lam (.cn .nat) (.pi (.app (.sort 0) (.lam (.cn .zero) (.sort 1))) (.pi (.sort 0) (.app (.sort 1) (.cn .zero))))) (.lam (.lam (.lam (.cn .nat) (.cn .zero)) (.cn .nat)) (.lam (.pi (.var 0) (.cn .nat)) (.pi (.cn .zero) (.sort 0)))))
-- raw 106/1
example : RawStep [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.app (.app (.pi (.cn .zero) (.app (.cn .nat) (.var 6))) (.app (.app (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.sort 2)))) (.lam (.var 0) (.lam (.app (.cn .nat) (.cn .zero)) (.sort 0))))) (.lam (.lam (.pi (.sort 2) (.sort 1)) (.pi (.sort 1) (.sort 1))) (.app (.pi (.var 2) (.sort 2)) (.pi (.cn .zero) (.cn .zero)))))) (.lam (.cn .nat) (.app (.app (.pi (.cn .zero) (.app (.cn .nat) (.var 5))) (.app (.app (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.sort 2)))) (.lam (.lam (.lam (.pi (.sort 2) (.sort 1)) (.pi (.sort 1) (.sort 1))) (.app (.pi (.var 2) (.sort 2)) (.pi (.cn .zero) (.cn .zero)))) (.lam (.app (.cn .nat) (.cn .zero)) (.sort 0))))) := (RawStep.lamBody (.cn .nat) (RawStep.beta (.cn .nat) (.app (.app (.pi (.cn .zero) (.app (.cn .nat) (.var 6))) (.app (.app (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.sort 2)))) (.lam (.var 0) (.lam (.app (.cn .nat) (.cn .zero)) (.sort 0)))) (.lam (.lam (.pi (.sort 2) (.sort 1)) (.pi (.sort 1) (.sort 1))) (.app (.pi (.var 2) (.sort 2)) (.pi (.cn .zero) (.cn .zero))))))
-- raw 106/2
example : RawStep [] (.app (.lam (.cn .nat) (.pi (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .zero) (.app (.cn .nat) (.cn .nat)))) (.pi (.pi (.app (.sort 1) (.cn .zero)) (.app (.sort 2) (.cn .zero))) (.pi (.app (.var 1) (.var 1)) (.cn .nat))))) (.lam (.cn .nat) (.lam (.sort 1) (.pi (.cn .zero) (.sort 2))))) (.pi (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .zero) (.app (.cn .nat) (.cn .nat)))) (.pi (.pi (.app (.sort 1) (.cn .zero)) (.app (.sort 2) (.cn .zero))) (.pi (.app (.var 1) (.var 1)) (.cn .nat)))) := (RawStep.beta (.cn .nat) (.pi (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .zero) (.app (.cn .nat) (.cn .nat)))) (.pi (.pi (.app (.sort 1) (.cn .zero)) (.app (.sort 2) (.cn .zero))) (.pi (.app (.var 1) (.var 1)) (.cn .nat)))) (.lam (.cn .nat) (.lam (.sort 1) (.pi (.cn .zero) (.sort 2)))))
-- raw 106/3
example : RawStep [] (.app (.cn .nat) (.lam (.cn .nat) (.pi (.cn .nat) (.app (.lam (.cn .nat) (.app (.app (.var 3) (.cn .nat)) (.app (.lam (.cn .zero) (.lam (.var 5) (.var 1))) (.pi (.lam (.sort 1) (.cn .zero)) (.sort 2))))) (.pi (.lam (.lam (.cn .nat) (.sort 1)) (.pi (.var 0) (.cn .zero))) (.pi (.lam (.cn .nat) (.cn .zero)) (.app (.sort 0) (.var 4)))))))) (.app (.cn .nat) (.lam (.cn .nat) (.pi (.cn .nat) (.app (.app (.var 2) (.cn .nat)) (.app (.lam (.cn .zero) (.lam (.var 4) (.var 1))) (.pi (.lam (.sort 1) (.cn .zero)) (.sort 2))))))) := (RawStep.appArg (.cn .nat) (RawStep.lamBody (.cn .nat) (RawStep.piBody (.cn .nat) (RawStep.beta (.cn .nat) (.app (.app (.var 3) (.cn .nat)) (.app (.lam (.cn .zero) (.lam (.var 5) (.var 1))) (.pi (.lam (.sort 1) (.cn .zero)) (.sort 2)))) (.pi (.lam (.lam (.cn .nat) (.sort 1)) (.pi (.var 0) (.cn .zero))) (.pi (.lam (.cn .nat) (.cn .zero)) (.app (.sort 0) (.var 4))))))))
-- raw 106/4
example : RawStep [] (.app (.app (.cn .nat) (.app (.lam (.cn .nat) (.cn .nat)) (.app (.lam (.app (.var 0) (.cn .nat)) (.app (.sort 2) (.cn .zero))) (.pi (.app (.sort 2) (.cn .nat)) (.var 0))))) (.cn .nat)) (.app (.app (.cn .nat) (.cn .nat)) (.cn .nat)) := (RawStep.appFun (.cn .nat) (RawStep.appArg (.cn .nat) (RawStep.beta (.cn .nat) (.cn .nat) (.app (.lam (.app (.var 0) (.cn .nat)) (.app (.sort 2) (.cn .zero))) (.pi (.app (.sort 2) (.cn .nat)) (.var 0))))))
-- raw 106/5
example : RawStep [] (.app (.lam (.cn .nat) (.lam (.app (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.var 3) (.var 2))) (.cn .zero)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .zero)) (.var 1))))) (.app (.lam (.pi (.sort 0) (.cn .nat)) (.lam (.var 1) (.var 2))) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat))))) (.lam (.app (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.var 2) (.var 1))) (.cn .zero)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .zero)) (.var 1)))) := (RawStep.beta (.cn .nat) (.lam (.app (.lam (.pi (.cn .zero) (.cn .zero)) (.app (.var 3) (.var 2))) (.cn .zero)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .zero)) (.var 1)))) (.app (.lam (.pi (.sort 0) (.cn .nat)) (.lam (.var 1) (.var 2))) (.lam (.app (.cn .nat) (.cn .nat)) (.lam (.var 1) (.cn .nat)))))
-- raw 106/6
example : RawStep [] (.pi (.cn .nat) (.app (.lam (.cn .nat) (.pi (.app (.lam (.cn .nat) (.app (.cn .nat) (.sort 1))) (.app (.pi (.sort 0) (.var 6)) (.app (.cn .zero) (.var 2)))) (.pi (.app (.app (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.cn .nat))))) (.lam (.app (.sort 1) (.app (.var 4) (.var 3))) (.pi (.lam (.sort 1) (.var 5)) (.cn .nat))))) (.pi (.cn .nat) (.pi (.app (.lam (.cn .nat) (.app (.cn .nat) (.sort 1))) (.app (.pi (.sort 0) (.var 5)) (.app (.cn .zero) (.var 1)))) (.pi (.app (.app (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.cn .nat))))) := (RawStep.piBody (.cn .nat) (RawStep.beta (.cn .nat) (.pi (.app (.lam (.cn .nat) (.app (.cn .nat) (.sort 1))) (.app (.pi (.sort 0) (.var 6)) (.app (.cn .zero) (.var 2)))) (.pi (.app (.app (.cn .zero) (.cn .zero)) (.app (.cn .nat) (.cn .nat))) (.app (.cn .nat) (.cn .nat)))) (.lam (.app (.sort 1) (.app (.var 4) (.var 3))) (.pi (.lam (.sort 1) (.var 5)) (.cn .nat)))))
-- raw 106/7
example : RawStep [] (.pi (.cn .nat) (.lam (.app (.lam (.cn .nat) (.cn .nat)) (.app (.lam (.var 1) (.sort 1)) (.app (.lam (.cn .zero) (.var 0)) (.lam (.cn .nat) (.cn .nat))))) (.cn .nat))) (.pi (.cn .nat) (.lam (.cn .nat) (.cn .nat))) := (RawStep.piBody (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.beta (.cn .nat) (.cn .nat) (.app (.lam (.var 1) (.sort 1)) (.app (.lam (.cn .zero) (.var 0)) (.lam (.cn .nat) (.cn .nat)))))))
-- raw 107/0
example : RawStep [] (.pi (.cn .nat) (.app (.lam (.cn .nat) (.pi (.pi (.lam (.app (.cn .nat) (.sort 1)) (.app (.cn .zero) (.cn .zero))) (.pi (.pi (.cn .zero) (.var 2)) (.app (.cn .zero) (.cn .nat)))) (.app (.app (.lam (.sort 2) (.sort 2)) (.sort 1)) (.lam (.cn .zero) (.lam (.var 0) (.sort 1)))))) (.lam (.cn .zero) (.var 2)))) (.pi (.cn .nat) (.pi (.pi (.lam (.app (.cn .nat) (.sort 1)) (.app (.cn .zero) (.cn .zero))) (.pi (.pi (.cn .zero) (.lam (.cn .zero) (.var 4))) (.app (.cn .zero) (.cn .nat)))) (.app (.app (.lam (.sort 2) (.sort 2)) (.sort 1)) (.lam (.cn .zero) (.lam (.var 0) (.sort 1)))))) := (RawStep.piBody (.cn .nat) (RawStep.beta (.cn .nat) (.pi (.pi (.lam (.app (.cn .nat) (.sort 1)) (.app (.cn .zero) (.cn .zero))) (.pi (.pi (.cn .zero) (.var 2)) (.app (.cn .zero) (.cn .nat)))) (.app (.app (.lam (.sort 2) (.sort 2)) (.sort 1)) (.lam (.cn .zero) (.lam (.var 0) (.sort 1))))) (.lam (.cn .zero) (.var 2))))
-- raw 107/1
example : RawStep [] (.pi (.lam (.cn .nat) (.app (.cn .nat) (.app (.lam (.cn .nat) (.lam (.lam (.lam (.pi (.sort 1) (.sort 0)) (.lam (.cn .zero) (.var 1))) (.lam (.pi (.sort 0) (.cn .nat)) (.var 4))) (.lam (.sort 1) (.pi (.app (.sort 0) (.cn .zero)) (.pi (.sort 0) (.cn .zero)))))) (.pi (.sort 1) (.pi (.pi (.sort 2) (.cn .nat)) (.pi (.cn .zero) (.cn .zero))))))) (.cn .nat)) (.pi (.lam (.cn .nat) (.app (.cn .nat) (.lam (.lam (.lam (.pi (.sort 1) (.sort 0)) (.lam (.cn .zero) (.var 1))) (.lam (.pi (.sort 0) (.cn .nat)) (.var 3))) (.lam (.sort 1) (.pi (.app (.sort 0) (.cn .zero)) (.pi (.sort 0) (.cn .zero))))))) (.cn .nat)) := (RawStep.piDomain (.cn .nat) (RawStep.lamBody (.cn .nat) (RawStep.appArg (.cn .nat) (RawStep.beta (.cn .nat) (.lam (.lam (.lam (.pi (.sort 1) (.sort 0)) (.lam (.cn .zero) (.var 1))) (.lam (.pi (.sort 0) (.cn .nat)) (.var 4))) (.lam (.sort 1) (.pi (.app (.sort 0) (.cn .zero)) (.pi (.sort 0) (.cn .zero))))) (.pi (.sort 1) (.pi (.pi (.sort 2) (.cn .nat)) (.pi (.cn .zero) (.cn .zero))))))))
-- raw 107/2
example : RawStep [] (.lam (.cn .nat) (.app (.lam (.cn .nat) (.cn .nat)) (.pi (.pi (.app (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)))) (.lam (.cn .nat) (.cn .nat)) := (RawStep.lamBody (.cn .nat) (RawStep.beta (.cn .nat) (.cn .nat) (.pi (.pi (.app (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))))
-- raw 107/3
example : RawStep [] (.pi (.cn .nat) (.app (.lam (.cn .nat) (.app (.app (.pi (.lam (.var 2) (.cn .nat)) (.lam (.sort 0) (.cn .zero))) (.app (.lam (.sort 2) (.cn .nat)) (.app (.cn .zero) (.var 2)))) (.lam (.lam (.pi (.var 0) (.cn .zero)) (.pi (.cn .nat) (.var 4))) (.app (.sort 0) (.app (.cn .zero) (.sort 0)))))) (.sort 0))) (.pi (.cn .nat) (.app (.app (.pi (.lam (.var 1) (.cn .nat)) (.lam (.sort 0) (.cn .zero))) (.app (.lam (.sort 2) (.cn .nat)) (.app (.cn .zero) (.var 1)))) (.lam (.lam (.pi (.sort 0) (.cn .zero)) (.pi (.cn .nat) (.var 3))) (.app (.sort 0) (.app (.cn .zero) (.sort 0)))))) := (RawStep.piBody (.cn .nat) (RawStep.beta (.cn .nat) (.app (.app (.pi (.lam (.var 2) (.cn .nat)) (.lam (.sort 0) (.cn .zero))) (.app (.lam (.sort 2) (.cn .nat)) (.app (.cn .zero) (.var 2)))) (.lam (.lam (.pi (.var 0) (.cn .zero)) (.pi (.cn .nat) (.var 4))) (.app (.sort 0) (.app (.cn .zero) (.sort 0))))) (.sort 0)))
-- raw 107/4
example : RawStep [] (.lam (.app (.cn .nat) (.app (.lam (.cn .nat) (.app (.lam (.lam (.pi (.var 3) (.var 0)) (.cn .zero)) (.cn .zero)) (.lam (.pi (.lam (.cn .zero) (.sort 2)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)))) (.lam (.lam (.sort 1) (.lam (.cn .zero) (.cn .zero))) (.cn .nat)))) (.cn .nat)) (.lam (.app (.cn .nat) (.app (.lam (.lam (.pi (.var 2) (.var 0)) (.cn .zero)) (.cn .zero)) (.lam (.pi (.lam (.cn .zero) (.sort 2)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)))) (.cn .nat)) := (RawStep.lamDomain (.cn .nat) (RawStep.appArg (.cn .nat) (RawStep.beta (.cn .nat) (.app (.lam (.lam (.pi (.var 3) (.var 0)) (.cn .zero)) (.cn .zero)) (.lam (.pi (.lam (.cn .zero) (.sort 2)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (.lam (.lam (.sort 1) (.lam (.cn .zero) (.cn .zero))) (.cn .nat)))))
-- raw 107/5
example : RawStep [] (.app (.lam (.cn .nat) (.var 0)) (.sort 1)) (.sort 1) := (RawStep.beta (.cn .nat) (.var 0) (.sort 1))
-- raw 107/6
example : RawStep [] (.app (.cn .nat) (.app (.lam (.cn .nat) (.app (.lam (.lam (.sort 0) (.var 1)) (.lam (.lam (.cn .nat) (.cn .zero)) (.pi (.var 2) (.cn .nat)))) (.cn .nat))) (.lam (.lam (.sort 0) (.var 0)) (.app (.app (.cn .nat) (.cn .nat)) (.sort 2))))) (.app (.cn .nat) (.app (.lam (.lam (.sort 0) (.lam (.lam (.sort 0) (.var 0)) (.app (.app (.cn .nat) (.cn .nat)) (.sort 2)))) (.lam (.lam (.cn .nat) (.cn .zero)) (.pi (.lam (.lam (.sort 0) (.var 0)) (.app (.app (.cn .nat) (.cn .nat)) (.sort 2))) (.cn .nat)))) (.cn .nat))) := (RawStep.appArg (.cn .nat) (RawStep.beta (.cn .nat) (.app (.lam (.lam (.sort 0) (.var 1)) (.lam (.lam (.cn .nat) (.cn .zero)) (.pi (.var 2) (.cn .nat)))) (.cn .nat)) (.lam (.lam (.sort 0) (.var 0)) (.app (.app (.cn .nat) (.cn .nat)) (.sort 2)))))
-- raw 107/7
example : RawStep [] (.pi (.cn .nat) (.pi (.lam (.cn .nat) (.app (.lam (.cn .nat) (.sort 1)) (.lam (.app (.pi (.sort 1) (.var 0)) (.cn .zero)) (.pi (.sort 1) (.app (.sort 0) (.var 5)))))) (.cn .nat))) (.pi (.cn .nat) (.pi (.lam (.cn .nat) (.sort 1)) (.cn .nat))) := (RawStep.piBody (.cn .nat) (RawStep.piDomain (.cn .nat) (RawStep.lamBody (.cn .nat) (RawStep.beta (.cn .nat) (.sort 1) (.lam (.app (.pi (.sort 1) (.var 0)) (.cn .zero)) (.pi (.sort 1) (.app (.sort 0) (.var 5))))))))
-- raw 108/0
example : RawStep [] (.app (.app (.lam (.cn .nat) (.sort 1)) (.pi (.lam (.cn .zero) (.lam (.sort 2) (.cn .nat))) (.app (.lam (.cn .nat) (.cn .zero)) (.app (.var 4) (.cn .nat))))) (.cn .nat)) (.app (.sort 1) (.cn .nat)) := (RawStep.appFun (.cn .nat) (RawStep.beta (.cn .nat) (.sort 1) (.pi (.lam (.cn .zero) (.lam (.sort 2) (.cn .nat))) (.app (.lam (.cn .nat) (.cn .zero)) (.app (.var 4) (.cn .nat))))))
-- raw 108/1
example : RawStep [] (.lam (.cn .nat) (.lam (.cn .nat) (.app (.lam (.cn .nat) (.pi (.app (.cn .zero) (.lam (.pi (.sort 2) (.var 0)) (.cn .nat))) (.cn .nat))) (.app (.app (.sort 2) (.app (.var 2) (.cn .zero))) (.lam (.app (.sort 1) (.cn .nat)) (.pi (.var 3) (.cn .zero))))))) (.lam (.cn .nat) (.lam (.cn .nat) (.pi (.app (.cn .zero) (.lam (.pi (.sort 2) (.var 0)) (.cn .nat))) (.cn .nat)))) := (RawStep.lamBody (.cn .nat) (RawStep.lamBody (.cn .nat) (RawStep.beta (.cn .nat) (.pi (.app (.cn .zero) (.lam (.pi (.sort 2) (.var 0)) (.cn .nat))) (.cn .nat)) (.app (.app (.sort 2) (.app (.var 2) (.cn .zero))) (.lam (.app (.sort 1) (.cn .nat)) (.pi (.var 3) (.cn .zero)))))))
-- raw 108/2
example : RawStep [] (.app (.pi (.cn .nat) (.lam (.app (.lam (.cn .nat) (.var 4)) (.lam (.sort 0) (.lam (.cn .zero) (.lam (.cn .zero) (.var 4))))) (.cn .nat))) (.cn .nat)) (.app (.pi (.cn .nat) (.lam (.var 3) (.cn .nat))) (.cn .nat)) := (RawStep.appFun (.cn .nat) (RawStep.piBody (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.beta (.cn .nat) (.var 4) (.lam (.sort 0) (.lam (.cn .zero) (.lam (.cn .zero) (.var 4))))))))
-- raw 108/3
example : RawStep [] (.lam (.app (.lam (.cn .nat) (.pi (.pi (.app (.cn .zero) (.lam (.cn .nat) (.sort 2))) (.cn .zero)) (.var 1))) (.app (.lam (.lam (.sort 1) (.var 0)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .zero)) (.pi (.sort 1) (.sort 1))))) (.cn .nat)) (.lam (.pi (.pi (.app (.cn .zero) (.lam (.cn .nat) (.sort 2))) (.cn .zero)) (.app (.lam (.lam (.sort 1) (.var 0)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .zero)) (.pi (.sort 1) (.sort 1))))) (.cn .nat)) := (RawStep.lamDomain (.cn .nat) (RawStep.beta (.cn .nat) (.pi (.pi (.app (.cn .zero) (.lam (.cn .nat) (.sort 2))) (.cn .zero)) (.var 1)) (.app (.lam (.lam (.sort 1) (.var 0)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .zero)) (.pi (.sort 1) (.sort 1))))))
-- raw 108/4
example : RawStep [] (.app (.app (.app (.lam (.cn .nat) (.pi (.pi (.app (.pi (.var 1) (.cn .nat)) (.lam (.sort 1) (.cn .zero))) (.pi (.cn .zero) (.app (.cn .zero) (.cn .zero)))) (.var 2))) (.pi (.pi (.lam (.var 0) (.cn .nat)) (.cn .zero)) (.pi (.cn .nat) (.pi (.var 0) (.var 0))))) (.cn .nat)) (.cn .nat)) (.app (.app (.pi (.pi (.app (.pi (.var 0) (.cn .nat)) (.lam (.sort 1) (.cn .zero))) (.pi (.cn .zero) (.app (.cn .zero) (.cn .zero)))) (.var 1)) (.cn .nat)) (.cn .nat)) := (RawStep.appFun (.cn .nat) (RawStep.appFun (.cn .nat) (RawStep.beta (.cn .nat) (.pi (.pi (.app (.pi (.var 1) (.cn .nat)) (.lam (.sort 1) (.cn .zero))) (.pi (.cn .zero) (.app (.cn .zero) (.cn .zero)))) (.var 2)) (.pi (.pi (.lam (.var 0) (.cn .nat)) (.cn .zero)) (.pi (.cn .nat) (.pi (.var 0) (.var 0)))))))
-- raw 108/5
example : RawStep [] (.app (.lam (.cn .nat) (.app (.cn .zero) (.app (.lam (.pi (.cn .zero) (.var 0)) (.cn .zero)) (.cn .nat)))) (.pi (.app (.app (.var 0) (.var 2)) (.lam (.var 0) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.cn .zero))))) (.app (.cn .zero) (.app (.lam (.pi (.cn .zero) (.var 0)) (.cn .zero)) (.cn .nat))) := (RawStep.beta (.cn .nat) (.app (.cn .zero) (.app (.lam (.pi (.cn .zero) (.var 0)) (.cn .zero)) (.cn .nat))) (.pi (.app (.app (.var 0) (.var 2)) (.lam (.var 0) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .zero) (.cn .zero)))))
-- raw 108/6
example : RawStep [] (.pi (.cn .nat) (.pi (.app (.cn .nat) (.app (.lam (.cn .nat) (.app (.cn .zero) (.pi (.pi (.app (.var 5) (.cn .zero)) (.pi (.cn .nat) (.sort 2))) (.lam (.lam (.sort 0) (.cn .nat)) (.app (.sort 2) (.var 1)))))) (.lam (.pi (.pi (.cn .nat) (.var 3)) (.pi (.var 5) (.cn .zero))) (.app (.app (.sort 1) (.sort 1)) (.lam (.sort 2) (.cn .zero)))))) (.cn .nat))) (.pi (.cn .nat) (.pi (.app (.cn .nat) (.app (.cn .zero) (.pi (.pi (.app (.var 4) (.cn .zero)) (.pi (.cn .nat) (.sort 2))) (.lam (.lam (.sort 0) (.cn .nat)) (.app (.sort 2) (.var 1)))))) (.cn .nat))) := (RawStep.piBody (.cn .nat) (RawStep.piDomain (.cn .nat) (RawStep.appArg (.cn .nat) (RawStep.beta (.cn .nat) (.app (.cn .zero) (.pi (.pi (.app (.var 5) (.cn .zero)) (.pi (.cn .nat) (.sort 2))) (.lam (.lam (.sort 0) (.cn .nat)) (.app (.sort 2) (.var 1))))) (.lam (.pi (.pi (.cn .nat) (.var 3)) (.pi (.var 5) (.cn .zero))) (.app (.app (.sort 1) (.sort 1)) (.lam (.sort 2) (.cn .zero))))))))
-- raw 108/7
example : RawStep [] (.app (.lam (.cn .nat) (.pi (.pi (.lam (.lam (.sort 1) (.cn .zero)) (.pi (.cn .zero) (.var 2))) (.lam (.sort 2) (.app (.sort 2) (.var 1)))) (.app (.pi (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.app (.lam (.cn .zero) (.cn .zero)) (.cn .zero))))) (.lam (.cn .nat) (.cn .nat))) (.pi (.pi (.lam (.lam (.sort 1) (.cn .zero)) (.pi (.cn .zero) (.lam (.cn .nat) (.cn .nat)))) (.lam (.sort 2) (.app (.sort 2) (.var 1)))) (.app (.pi (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.app (.lam (.cn .zero) (.cn .zero)) (.cn .zero)))) := (RawStep.beta (.cn .nat) (.pi (.pi (.lam (.lam (.sort 1) (.cn .zero)) (.pi (.cn .zero) (.var 2))) (.lam (.sort 2) (.app (.sort 2) (.var 1)))) (.app (.pi (.app (.cn .zero) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))) (.app (.lam (.cn .zero) (.cn .zero)) (.cn .zero)))) (.lam (.cn .nat) (.cn .nat)))
-- raw 109/0
example : RawStep [] (.pi (.cn .nat) (.pi (.cn .nat) (.app (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.app (.lam (.sort 1) (.cn .zero)) (.var 5))) (.lam (.app (.sort 2) (.lam (.sort 0) (.cn .nat))) (.pi (.lam (.sort 1) (.var 2)) (.pi (.cn .zero) (.cn .nat)))))) (.app (.sort 1) (.cn .zero))))) (.pi (.cn .nat) (.pi (.cn .nat) (.lam (.pi (.cn .nat) (.app (.lam (.sort 1) (.cn .zero)) (.var 4))) (.lam (.app (.sort 2) (.lam (.sort 0) (.cn .nat))) (.pi (.lam (.sort 1) (.var 2)) (.pi (.cn .zero) (.cn .nat))))))) := (RawStep.piBody (.cn .nat) (RawStep.piBody (.cn .nat) (RawStep.beta (.cn .nat) (.lam (.pi (.cn .nat) (.app (.lam (.sort 1) (.cn .zero)) (.var 5))) (.lam (.app (.sort 2) (.lam (.sort 0) (.cn .nat))) (.pi (.lam (.sort 1) (.var 2)) (.pi (.cn .zero) (.cn .nat))))) (.app (.sort 1) (.cn .zero)))))
-- raw 109/1
example : RawStep [] (.pi (.cn .nat) (.lam (.app (.app (.lam (.cn .nat) (.lam (.pi (.lam (.pi (.sort 1) (.sort 2)) (.pi (.cn .zero) (.sort 2))) (.var 0)) (.sort 0))) (.pi (.var 3) (.cn .zero))) (.cn .nat)) (.cn .nat))) (.pi (.cn .nat) (.lam (.app (.lam (.pi (.lam (.pi (.sort 1) (.sort 2)) (.pi (.cn .zero) (.sort 2))) (.var 0)) (.sort 0)) (.cn .nat)) (.cn .nat))) := (RawStep.piBody (.cn .nat) (RawStep.lamDomain (.cn .nat) (RawStep.appFun (.cn .nat) (RawStep.beta (.cn .nat) (.lam (.pi (.lam (.pi (.sort 1) (.sort 2)) (.pi (.cn .zero) (.sort 2))) (.var 0)) (.sort 0)) (.pi (.var 3) (.cn .zero))))))
-- raw 109/2
example : RawStep [] (.lam (.pi (.app (.lam (.cn .nat) (.sort 2)) (.app (.lam (.app (.cn .zero) (.cn .nat)) (.sort 1)) (.var 1))) (.cn .nat)) (.cn .nat)) (.lam (.pi (.sort 2) (.cn .nat)) (.cn .nat)) := (RawStep.lamDomain (.cn .nat) (RawStep.piDomain (.cn .nat) (RawStep.beta (.cn .nat) (.sort 2) (.app (.lam (.app (.cn .zero) (.cn .nat)) (.sort 1)) (.var 1)))))
-- raw 109/3
example : RawStep [] (.app (.app (.lam (.cn .nat) (.app (.pi (.pi (.app (.sort 2) (.cn .zero)) (.sort 0)) (.cn .nat)) (.pi (.lam (.pi (.var 0) (.sort 1)) (.app (.cn .nat) (.var 0))) (.pi (.lam (.cn .zero) (.sort 2)) (.app (.sort 0) (.sort 0)))))) (.lam (.lam (.app (.var 0) (.var 0)) (.cn .zero)) (.pi (.pi (.sort 1) (.cn .nat)) (.var 2)))) (.cn .nat)) (.app (.app (.pi (.pi (.app (.sort 2) (.cn .zero)) (.sort 0)) (.cn .nat)) (.pi (.lam (.pi (.lam (.lam (.app (.var 0) (.var 0)) (.cn .zero)) (.pi (.pi (.sort 1) (.cn .nat)) (.var 2))) (.sort 1)) (.app (.cn .nat) (.var 0))) (.pi (.lam (.cn .zero) (.sort 2)) (.app (.sort 0) (.sort 0))))) (.cn .nat)) := (RawStep.appFun (.cn .nat) (RawStep.beta (.cn .nat) (.app (.pi (.pi (.app (.sort 2) (.cn .zero)) (.sort 0)) (.cn .nat)) (.pi (.lam (.pi (.var 0) (.sort 1)) (.app (.cn .nat) (.var 0))) (.pi (.lam (.cn .zero) (.sort 2)) (.app (.sort 0) (.sort 0))))) (.lam (.lam (.app (.var 0) (.var 0)) (.cn .zero)) (.pi (.pi (.sort 1) (.cn .nat)) (.var 2)))))
-- raw 109/4
example : RawStep [] (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.var 6) (.cn .nat)) (.sort 1)) (.lam (.app (.cn .nat) (.var 6)) (.sort 2))) (.app (.var 5) (.lam (.cn .nat) (.cn .nat))))) (.lam (.cn .zero) (.app (.app (.cn .nat) (.var 4)) (.cn .nat))))))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.app (.lam (.pi (.pi (.var 5) (.cn .nat)) (.sort 1)) (.lam (.app (.cn .nat) (.var 5)) (.sort 2))) (.app (.var 4) (.lam (.cn .nat) (.cn .nat))))))) := (RawStep.piBody (.cn .nat) (RawStep.piBody (.cn .nat) (RawStep.piBody (.cn .nat) (RawStep.beta (.cn .nat) (.app (.lam (.pi (.pi (.var 6) (.cn .nat)) (.sort 1)) (.lam (.app (.cn .nat) (.var 6)) (.sort 2))) (.app (.var 5) (.lam (.cn .nat) (.cn .nat)))) (.lam (.cn .zero) (.app (.app (.cn .nat) (.var 4)) (.cn .nat)))))))
-- raw 109/5
example : RawStep [] (.app (.lam (.cn .nat) (.lam (.pi (.lam (.app (.var 1) (.sort 0)) (.pi (.var 0) (.cn .nat))) (.app (.lam (.cn .zero) (.sort 2)) (.pi (.sort 0) (.cn .zero)))) (.pi (.app (.lam (.cn .nat) (.cn .zero)) (.var 0)) (.pi (.lam (.cn .zero) (.sort 2)) (.app (.var 4) (.sort 1)))))) (.pi (.pi (.pi (.var 0) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.pi (.cn .nat) (.app (.var 1) (.var 1))))) (.lam (.pi (.lam (.app (.var 0) (.sort 0)) (.pi (.var 0) (.cn .nat))) (.app (.lam (.cn .zero) (.sort 2)) (.pi (.sort 0) (.cn .zero)))) (.pi (.app (.lam (.cn .nat) (.cn .zero)) (.var 0)) (.pi (.lam (.cn .zero) (.sort 2)) (.app (.var 3) (.sort 1))))) := (RawStep.beta (.cn .nat) (.lam (.pi (.lam (.app (.var 1) (.sort 0)) (.pi (.var 0) (.cn .nat))) (.app (.lam (.cn .zero) (.sort 2)) (.pi (.sort 0) (.cn .zero)))) (.pi (.app (.lam (.cn .nat) (.cn .zero)) (.var 0)) (.pi (.lam (.cn .zero) (.sort 2)) (.app (.var 4) (.sort 1))))) (.pi (.pi (.pi (.var 0) (.var 0)) (.lam (.cn .nat) (.cn .zero))) (.pi (.cn .nat) (.app (.var 1) (.var 1)))))
-- raw 109/6
example : RawStep [] (.app (.lam (.cn .nat) (.pi (.app (.var 2) (.lam (.pi (.var 3) (.sort 1)) (.cn .nat))) (.cn .nat))) (.lam (.pi (.cn .nat) (.app (.sort 2) (.cn .nat))) (.lam (.lam (.sort 0) (.cn .nat)) (.sort 1)))) (.pi (.app (.var 1) (.lam (.pi (.var 2) (.sort 1)) (.cn .nat))) (.cn .nat)) := (RawStep.beta (.cn .nat) (.pi (.app (.var 2) (.lam (.pi (.var 3) (.sort 1)) (.cn .nat))) (.cn .nat)) (.lam (.pi (.cn .nat) (.app (.sort 2) (.cn .nat))) (.lam (.lam (.sort 0) (.cn .nat)) (.sort 1))))
-- raw 109/7
example : RawStep [] (.lam (.lam (.cn .nat) (.app (.lam (.cn .nat) (.lam (.lam (.lam (.cn .nat) (.app (.cn .nat) (.sort 0))) (.lam (.pi (.cn .nat) (.sort 2)) (.app (.var 1) (.sort 0)))) (.pi (.app (.lam (.sort 1) (.var 4)) (.lam (.cn .nat) (.cn .nat))) (.lam (.pi (.var 4) (.cn .zero)) (.cn .nat))))) (.app (.sort 1) (.app (.pi (.cn .nat) (.var 4)) (.sort 1))))) (.cn .nat)) (.lam (.lam (.cn .nat) (.lam (.lam (.lam (.cn .nat) (.app (.cn .nat) (.sort 0))) (.lam (.pi (.cn .nat) (.sort 2)) (.app (.var 1) (.sort 0)))) (.pi (.app (.lam (.sort 1) (.var 3)) (.lam (.cn .nat) (.cn .nat))) (.lam (.pi (.var 3) (.cn .zero)) (.cn .nat))))) (.cn .nat)) := (RawStep.lamDomain (.cn .nat) (RawStep.lamBody (.cn .nat) (RawStep.beta (.cn .nat) (.lam (.lam (.lam (.cn .nat) (.app (.cn .nat) (.sort 0))) (.lam (.pi (.cn .nat) (.sort 2)) (.app (.var 1) (.sort 0)))) (.pi (.app (.lam (.sort 1) (.var 4)) (.lam (.cn .nat) (.cn .nat))) (.lam (.pi (.var 4) (.cn .zero)) (.cn .nat)))) (.app (.sort 1) (.app (.pi (.cn .nat) (.var 4)) (.sort 1))))))
-- checked global delta
example : TypedConversion [("identity", ⟨.thm, identityType, identityValue⟩)] [] (.cn (.user "identity")) identityValue identityType := by
  exact checked_delta_endpoints [("identity", ⟨.thm, identityType, identityValue⟩)] [] "identity" ⟨.thm, identityType, identityValue⟩ (CheckedEnv.push CheckedEnv.empty identity_admissible) (by decide)
end SeedLeanFormal.Reduction084
#eval IO.println "SEEDLEAN084_REDUCTION_FIXTURES_COMPLETE"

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

namespace SeedLeanFormal.Inversion085
open SeedLeanFormal Dependent080 Context081 Naturality082 Binder083 Reduction084
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
-- sort
example : ∃ u, HasType [] [] (.sort 1) (.sort u) :=
  typing_regularity [] [] (.sort 0) (.sort 1) (exactAt_sound [] 101 [] (.sort 0) (.sort 1) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- nat
example : ∃ u, HasType [] [] (.sort 1) (.sort u) :=
  typing_regularity [] [] (.cn .nat) (.sort 1) (exactAt_sound [] 101 [] (.cn .nat) (.sort 1) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- zero
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.cn .zero) (.cn .nat) (exactAt_sound [] 101 [] (.cn .zero) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- succ
example : ∃ u, HasType [] [] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [] (.cn .succ) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [] (.cn .succ) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- var
example : ∃ u, HasType [] [(.var 0), (.sort 1)] (.var 1) (.sort u) :=
  typing_regularity [] [(.var 0), (.sort 1)] (.var 0) (.var 1) (exactAt_sound [] 101 [(.var 0), (.sort 1)] (.var 0) (.var 1) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.var 0), (.sort 1)] (by decide))
-- outer
example : ∃ u, HasType [] [(.var 0), (.sort 1)] (.sort 1) (.sort u) :=
  typing_regularity [] [(.var 0), (.sort 1)] (.var 1) (.sort 1) (exactAt_sound [] 101 [(.var 0), (.sort 1)] (.var 1) (.sort 1) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.var 0), (.sort 1)] (by decide))
-- deep_var
example : ∃ u, HasType [] [(.cn .nat), (.var 0), (.sort 1)] (.var 2) (.sort u) :=
  typing_regularity [] [(.cn .nat), (.var 0), (.sort 1)] (.var 1) (.var 2) (exactAt_sound [] 101 [(.cn .nat), (.var 0), (.sort 1)] (.var 1) (.var 2) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat), (.var 0), (.sort 1)] (by decide))
-- pi
example : ∃ u, HasType [] [] (.sort 0) (.sort u) :=
  typing_regularity [] [] (.pi (.sort 0) (.pi (.var 0) (.var 1))) (.sort 0) (exactAt_sound [] 101 [] (.pi (.sort 0) (.pi (.var 0) (.var 1))) (.sort 0) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- lam
example : ∃ u, HasType [] [] (.pi (.sort 0) (.pi (.var 0) (.var 1))) (.sort u) :=
  typing_regularity [] [] (.lam (.sort 0) (.lam (.var 0) (.var 0))) (.pi (.sort 0) (.pi (.var 0) (.var 1))) (exactAt_sound [] 101 [] (.lam (.sort 0) (.lam (.var 0) (.var 0))) (.pi (.sort 0) (.pi (.var 0) (.var 1))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- app
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.cn .succ) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.cn .succ) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- dependent_app
example : ∃ u, HasType [] [] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- dependent_open
example : ∃ u, HasType [] [(.sort 1)] (.pi (.var 0) (.var 1)) (.sort u) :=
  typing_regularity [] [(.sort 1)] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.var 0)) (.pi (.var 0) (.var 1)) (exactAt_sound [] 101 [(.sort 1)] (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.var 0)) (.pi (.var 0) (.var 1)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.sort 1)] (by decide))
-- Conversion is not literal inversion
example : ∃ u, HasType [] [] natAlias (.sort u) :=
  typing_regularity [] [] zeroT natAlias literal_inversion_counterexample.1 CheckedEnv.empty WellFormedCtx.empty
-- rec_0
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.sort 0)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (.sort u) :=
  typing_regularity [] [] (.cn (.natRec 0)) (.pi (.pi (.cn .nat) (.sort 0)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (exactAt_sound [] 101 [] (.cn (.natRec 0)) (.pi (.pi (.cn .nat) (.sort 0)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- rec_1
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.sort 1)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (.sort u) :=
  typing_regularity [] [] (.cn (.natRec 1)) (.pi (.pi (.cn .nat) (.sort 1)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (exactAt_sound [] 101 [] (.cn (.natRec 1)) (.pi (.pi (.cn .nat) (.sort 1)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- rec_2
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (.sort u) :=
  typing_regularity [] [] (.cn (.natRec 2)) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (exactAt_sound [] 101 [] (.cn (.natRec 2)) (.pi (.pi (.cn .nat) (.sort 2)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- rec_5
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.sort 5)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (.sort u) :=
  typing_regularity [] [] (.cn (.natRec 5)) (.pi (.pi (.cn .nat) (.sort 5)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (exactAt_sound [] 101 [] (.cn (.natRec 5)) (.pi (.pi (.cn .nat) (.sort 5)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- rec_17
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.sort 17)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (.sort u) :=
  typing_regularity [] [] (.cn (.natRec 17)) (.pi (.pi (.cn .nat) (.sort 17)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (exactAt_sound [] 101 [] (.cn (.natRec 17)) (.pi (.pi (.cn .nat) (.sort 17)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- rec_99
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.sort 99)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (.sort u) :=
  typing_regularity [] [] (.cn (.natRec 99)) (.pi (.pi (.cn .nat) (.sort 99)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (exactAt_sound [] 101 [] (.cn (.natRec 99)) (.pi (.pi (.cn .nat) (.sort 99)) (.pi (.app (.var 0) (.cn .zero)) (.pi (.pi (.cn .nat) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.cn .succ) (.var 1))))) (.pi (.cn .nat) (.app (.var 3) (.var 0)))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 101_0_closed
example : ∃ u, HasType [] [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .succ) (.cn .zero)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.cn .succ) (.cn .zero)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 101_0_open
example : ∃ u, HasType [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .nat))] (by decide))
-- 101_1_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.cn .zero))) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.app (.lam (.cn .nat) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.cn .zero))) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 101_1_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 101_2_closed
example : ∃ u, HasType [] [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.lam (.cn .nat) (.var 1))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 101_2_open
example : ∃ u, HasType [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 101_3_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 101_3_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 101_4_closed
example : ∃ u, HasType [] [] (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.var 0))))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.var 0))))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 101_4_open
example : ∃ u, HasType [] [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 102_0_closed
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 102_0_open
example : ∃ u, HasType [] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 102_1_closed
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.var 0))))))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 0)) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))) (.lam (.cn .nat) (.var 0))))))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 102_1_open
example : ∃ u, HasType [] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (by decide))
-- 102_2_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 102_2_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 102_3_closed
example : ∃ u, HasType [] [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 102_3_open
example : ∃ u, HasType [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 102_4_closed
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.var 0) (.cn .zero)))) (.cn .zero))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.var 0) (.cn .zero)))) (.cn .zero))) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 102_4_open
example : ∃ u, HasType [] [(.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))] (by decide))
-- 103_0_closed
example : ∃ u, HasType [] [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.cn .nat) (.cn .succ)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 103_0_open
example : ∃ u, HasType [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 103_1_closed
example : ∃ u, HasType [] [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.cn .succ))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.var 0))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.cn .succ))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.var 0))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 103_1_open
example : ∃ u, HasType [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 103_2_closed
example : ∃ u, HasType [] [] (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero))))) (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero))))) (.app (.lam (.cn .nat) (.cn .zero)) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 103_2_open
example : ∃ u, HasType [] [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.cn .nat) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 103_3_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 103_3_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 103_4_closed
example : ∃ u, HasType [] [] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))))) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))))) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 103_4_open
example : ∃ u, HasType [] [(.pi (.cn .nat) (.cn .nat))] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.sort u) :=
  typing_regularity [] [(.pi (.cn .nat) (.cn .nat))] (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (by decide))
-- 104_0_closed
example : ∃ u, HasType [] [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 104_0_open
example : ∃ u, HasType [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (by decide))
-- 104_1_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))))) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.var 1)) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))))) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 104_1_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 104_2_closed
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0))))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0))))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 104_2_open
example : ∃ u, HasType [] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 104_3_closed
example : ∃ u, HasType [] [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 2))) (.lam (.cn .nat) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 2))) (.lam (.cn .nat) (.var 0)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 0)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero)))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 104_3_open
example : ∃ u, HasType [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 104_4_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 104_4_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 105_0_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 105_0_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 105_1_closed
example : ∃ u, HasType [] [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 105_1_open
example : ∃ u, HasType [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (by decide))
-- 105_2_closed
example : ∃ u, HasType [] [] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 105_2_open
example : ∃ u, HasType [] [(.pi (.cn .nat) (.cn .nat))] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.sort u) :=
  typing_regularity [] [(.pi (.cn .nat) (.cn .nat))] (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (by decide))
-- 105_3_closed
example : ∃ u, HasType [] [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 105_3_open
example : ∃ u, HasType [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 105_4_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 105_4_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 106_0_closed
example : ∃ u, HasType [] [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 2)))) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.var 2)))) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.lam (.cn .nat) (.cn .zero))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 106_0_open
example : ∃ u, HasType [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 106_1_closed
example : ∃ u, HasType [] [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .zero))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.cn .zero))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 106_1_open
example : ∃ u, HasType [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 106_2_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 106_2_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 106_3_closed
example : ∃ u, HasType [] [] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.cn .nat))) (.cn .succ)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 106_3_open
example : ∃ u, HasType [] [(.pi (.cn .nat) (.cn .nat))] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.sort u) :=
  typing_regularity [] [(.pi (.cn .nat) (.cn .nat))] (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (exactAt_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.cn .nat) (.cn .nat))] (by decide))
-- 106_4_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 106_4_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 107_0_closed
example : ∃ u, HasType [] [] (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 107_0_open
example : ∃ u, HasType [] [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 107_1_closed
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 107_1_open
example : ∃ u, HasType [] [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (by decide))
-- 107_2_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 107_2_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 107_3_closed
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.lam (.cn .nat) (.cn .succ)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))) (.lam (.cn .nat) (.cn .succ)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 107_3_open
example : ∃ u, HasType [] [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 107_4_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 107_4_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 108_0_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 108_0_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 108_1_closed
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .zero))) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 108_1_open
example : ∃ u, HasType [] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (.lam (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat)) (.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.cn .nat))] (by decide))
-- 108_2_closed
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0)))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.var 0)))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 108_2_open
example : ∃ u, HasType [] [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (by decide))
-- 108_3_closed
example : ∃ u, HasType [] [] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.pi (.cn .nat) (.cn .nat)) (.lam (.cn .nat) (.cn .zero))))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 108_3_open
example : ∃ u, HasType [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (exactAt_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (.lam (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.var 1)) (.pi (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))))] (by decide))
-- 108_4_closed
example : ∃ u, HasType [] [] (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 1)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.var 0)))))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 108_4_open
example : ∃ u, HasType [] [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (by decide))
-- 109_0_closed
example : ∃ u, HasType [] [] (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.var 1)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.app (.app (.lam (.pi (.cn .nat) (.pi (.cn .nat) (.cn .nat))) (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.lam (.cn .nat) (.var 1)))) (.cn .zero))) (.app (.lam (.cn .nat) (.lam (.cn .nat) (.lam (.cn .nat) (.cn .zero)))) (.app (.cn .succ) (.cn .zero)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .zero)))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 109_0_open
example : ∃ u, HasType [] [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (exactAt_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (.lam (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.var 1)) (.pi (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat))) (.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.cn .nat) (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)))] (by decide))
-- 109_1_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 109_1_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 109_2_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.app (.cn .succ) (.app (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .zero))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.cn .succ) (.cn .zero)))))) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.app (.cn .succ) (.app (.app (.lam (.cn .nat) (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.cn .nat)) (.cn .zero))) (.cn .zero)) (.lam (.pi (.cn .nat) (.cn .nat)) (.app (.cn .succ) (.cn .zero)))))) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 109_2_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 109_3_closed
example : ∃ u, HasType [] [] (.cn .nat) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.cn .nat)) (.cn .zero)) (.cn .nat) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 109_3_open
example : ∃ u, HasType [] [(.cn .nat)] (.pi (.cn .nat) (.cn .nat)) (.sort u) :=
  typing_regularity [] [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (exactAt_sound [] 101 [(.cn .nat)] (.lam (.cn .nat) (.var 1)) (.pi (.cn .nat) (.cn .nat)) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.cn .nat)] (by decide))
-- 109_4_closed
example : ∃ u, HasType [] [] (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.sort u) :=
  typing_regularity [] [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (exactAt_sound [] 101 [] (.app (.app (.lam (.sort 1) (.lam (.var 0) (.var 0))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.lam (.pi (.cn .nat) (.cn .nat)) (.cn .succ))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [] (by decide))
-- 109_4_open
example : ∃ u, HasType [] [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (.sort u) :=
  typing_regularity [] [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (exactAt_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (.lam (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.var 1)) (.pi (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat))) (.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))) (by decide)) CheckedEnv.empty (exactWF_sound [] 101 [(.pi (.pi (.cn .nat) (.cn .nat)) (.pi (.cn .nat) (.cn .nat)))] (by decide))
example : Conv [] (.sort 1) (.sort 1) :=
  invert_sort [] [] 0 (.sort 1) (HasType.sort [] 0)
example : ∃ a, ctxLookup [natT] 0 = some a ∧ Conv [] (lift (0+1) 0 a) natT :=
  invert_var [] [natT] 0 natT (HasType.var [natT] 0 natT rfl)
example : ∃ a, globalType [] .zero = some a ∧ Conv [] a natAlias :=
  invert_cn [] [] .zero natAlias literal_inversion_counterexample.1
example : ∃ u v, HasType [] [] natT (.sort u) ∧ HasType [] [natT] natT (.sort v) ∧ Conv [] (.sort (piLevel u v)) (.sort 1) :=
  invert_pi [] [] natT natT (.sort 1) (HasType.pi (nat_type [] []) (nat_type [] [natT]))
example : ∃ u v, HasType [] [] natT (.sort u) ∧ HasType [] [natT] (.var 0) v ∧ Conv [] (.pi natT v) (.pi natT natT) :=
  invert_lam [] [] natT (.var 0) (.pi natT natT) (HasType.lam (nat_type [] []) (HasType.var [natT] 0 natT rfl))
example : ∃ a b, HasType [] [] succT (.pi a b) ∧ HasType [] [] zeroT a ∧ Conv [] (subst zeroT 0 b) natT :=
  invert_app [] [] succT zeroT natT (HasType.app (succ_type [] []) (zero_type [] []))
example : HasType [] [.var 0] (.var 0) (.var 1) ∧ ¬ (∃ u, HasType [] [.var 0] (.var 1) (.sort u)) := unchecked_context_counterexample
example : HasType badEnv [] (.cn (.user "badType")) (.var 0) ∧ ¬ (∃ u, HasType badEnv [] (.var 0) (.sort u)) := unchecked_global_counterexample
example : HasType [] [] zeroT natAlias ∧ natAlias ≠ natT := literal_inversion_counterexample
example : PiInjective [] → HasType [] [] (subst zeroT 0 (.var 0)) natT := by
  intro hi
  have ht : HasType [] [] (.app (.lam natT (.var 0)) zeroT) natT :=
    HasType.app (HasType.lam (nat_type [] []) (HasType.var [natT] 0 natT rfl)) (zero_type [] [])
  exact beta_subject_reduction_if_pi_injective [] [] natT (.var 0) zeroT natT CheckedEnv.empty WellFormedCtx.empty hi ht
example : HasType [("identity",⟨.thm,identityType,identityValue⟩)] [] identityValue identityType := by
  have he : CheckedEnv [("identity",⟨.thm,identityType,identityValue⟩)] :=
    CheckedEnv.push CheckedEnv.empty identity_admissible
  have hg : WellFormedCtx [("identity",⟨.thm,identityType,identityValue⟩)] [] :=
    WellFormedCtx.empty
  have hl : lookup "identity" [("identity",⟨.thm,identityType,identityValue⟩)] = some ⟨.thm,identityType,identityValue⟩ := by decide
  have ht : HasType [("identity",⟨.thm,identityType,identityValue⟩)] [] (.cn (.user "identity")) identityType :=
    HasType.cn (e := [("identity",⟨.thm,identityType,identityValue⟩)]) [] (.user "identity") identityType (by decide)
  exact delta_subject_reduction [("identity",⟨.thm,identityType,identityValue⟩)] [] "identity" ⟨.thm,identityType,identityValue⟩ identityType he hg hl ht
end SeedLeanFormal.Inversion085
#eval IO.println "SEEDLEAN085_INVERSION_FIXTURES_COMPLETE"
