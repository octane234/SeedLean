import SubjectCore
/-! Conditional uniqueness and constructive weak normalization for a closed
    arithmetic sublanguage of the unchanged SeedLean calculus. -/
namespace SeedLeanFormal.Canonical090
open SeedLeanFormal Dependent080 Context081 Naturality082 Binder083 Reduction084 Inversion085 Rigidity086 Subject089
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

def NormalReduct (e : Env) (t n : Term) : Prop :=
  Reduces e t n ∧ RawNormal e n

def Normalizes (e : Env) (t : Term) : Prop :=
  ∃ n, NormalReduct e t n

theorem normal_reduct_unique (e : Env) (t a b : Term) (he : CheckedEnv e)
    (ha : NormalReduct e t a) (hb : NormalReduct e t b) : a = b :=
  join_normal_eq e a b ha.2 hb.2
    (SeedLeanFormal.Iota088.checked_raw_confluent e he t a b ha.1 hb.1)

theorem normal_conv_iff (e : Env) (x y a b : Term) (he : CheckedEnv e)
    (ha : NormalReduct e x a) (hb : NormalReduct e y b) :
    Conv e x y ↔ a = b := by
  constructor
  · intro hc
    have hn : Conv e a b := Conv.trans (Conv.symm (reduces_conv e x a ha.1))
      (Conv.trans hc (reduces_conv e y b hb.1))
    exact join_normal_eq e a b ha.2 hb.2
      (conversion_join_if_confluent e a b (SeedLeanFormal.Iota088.checked_raw_confluent e he) hn)
  · intro h
    exact Conv.trans (reduces_conv e x a ha.1)
      (Conv.symm (reduces_conv e y a (h.symm ▸ hb.1)))

theorem normal_typed (e : Env) (g : Ctx) (t n a : Term)
    (he : CheckedEnv e) (hg : WellFormedCtx e g)
    (hn : NormalReduct e t n) (ht : HasType e g t a) : HasType e g n a :=
  reduces_subject_reduction e g t n a he hg hn.1 ht

theorem normal_not_beta (e : Env) (a b x : Term) :
    ¬ RawNormal e (.app (.lam a b) x) := by
  intro h
  exact h _ (RawStep.beta a b x)

theorem normal_not_iota_zero (e : Env) (u : Nat) (p z s : Term) :
    ¬ RawNormal e (recApp u p z s zeroT) := by
  intro h
  exact h _ (RawStep.iotaZero u p z s)

theorem normal_not_iota_succ (e : Env) (u : Nat) (p z s n : Term) :
    ¬ RawNormal e (recApp u p z s (.app succT n)) := by
  intro h
  exact h _ (RawStep.iotaSucc u p z s n)

theorem closed_not_var (e : Env) (i : Nat) (a : Term) :
    ¬ HasType e [] (.var i) a := by
  intro h
  have hs := typing_term_scope e [] (.var i) a h
  simp [Scoped] at hs

theorem zero_normal (e : Env) : RawNormal e zeroT := by
  have aux : ∀ x y, RawStep e x y → x ≠ zeroT := by
    intro x y h
    cases h <;> simp [zeroT,recApp]
  intro y h
  exact aux _ _ h rfl

theorem succ_normal (e : Env) : RawNormal e succT := by
  have aux : ∀ x y, RawStep e x y → x ≠ succT := by
    intro x y h
    cases h <;> simp [succT,recApp]
  intro y h
  exact aux _ _ h rfl

theorem succ_app_normal (e : Env) (t : Term) (ht : RawNormal e t) :
    RawNormal e (.app succT t) := by
  have aux : ∀ x y, RawStep e x y → x ≠ .app succT t := by
    intro x y h
    cases h with
    | appFun k h =>
      intro eq
      have hi := Term.app.inj eq
      exact succ_normal e _ (hi.1 ▸ h)
    | appArg f h =>
      intro eq
      have hi := Term.app.inj eq
      exact ht _ (hi.2 ▸ h)
    | beta a b x => simp [succT]
    | delta n d h => simp [succT]
    | iotaZero u p z s => simp [recApp,succT]
    | iotaSucc u p z s n => simp [recApp,succT]
    | lamBody a h => simp
    | piBody a h => simp
    | lamDomain b h => simp
    | piDomain b h => simp
  intro y h
  exact aux _ _ h rfl

def numeral : Nat → Term
  | 0 => zeroT
  | n+1 => .app succT (numeral n)

theorem numeral_normal (e : Env) (n : Nat) : RawNormal e (numeral n) := by
  induction n with
  | zero => exact zero_normal e
  | succ n ih => exact succ_app_normal e _ ih

theorem numeral_typed (e : Env) (g : Ctx) (n : Nat) :
    HasType e g (numeral n) natT := by
  induction n with
  | zero => exact zero_type e g
  | succ n ih => exact HasType.app (succ_type e g) ih

theorem numeral_inj (n m : Nat) (h : numeral n = numeral m) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => simp [numeral,zeroT] at h
  | succ n ih =>
    cases m with
    | zero => simp [numeral,zeroT] at h
    | succ m =>
      have h' : Term.app succT (numeral n) = Term.app succT (numeral m) := h
      exact congrArg Nat.succ (ih m (Term.app.inj h').2)

def addM : Term := .lam natT natT
def addS : Term := .lam natT (.lam natT (.app succT (.var 0)))
def addTerm (a b : Term) : Term := recApp 1 addM a addS b

theorem var0_nat (e : Env) (g : Ctx) : HasType e (natT::g) (.var 0) natT :=
  HasType.var (natT::g) 0 natT rfl

theorem add_motive_typed (e : Env) (g : Ctx) : HasType e g addM (recM 1) :=
  HasType.lam (nat_type e g) (nat_type e (natT::g))

theorem add_step_typed (e : Env) (g : Ctx) : HasType e g addS (stepTy addM) := by
  have hs : HasType e (natT::natT::g) (.app succT (.var 0)) natT :=
    HasType.app (succ_type e (natT::natT::g)) (var0_nat e (natT::g))
  have hs' : HasType e g addS (.pi natT (.pi natT natT)) :=
    HasType.lam (nat_type e g) (HasType.lam (nat_type e (natT::g)) hs)
  let a : Term := .app addM (.var 0)
  have ha : HasType e (natT::g) a (.sort 1) :=
    HasType.app (add_motive_typed e (natT::g)) (var0_nat e g)
  have hv : HasType e (a::natT::g) (.var 1) natT :=
    HasType.var (a::natT::g) 1 natT rfl
  have hn : HasType e (a::natT::g) (.app succT (.var 1)) natT :=
    HasType.app (succ_type e (a::natT::g)) hv
  have hb : HasType e (a::natT::g) (.app addM (.app succT (.var 1))) (.sort 1) :=
    HasType.app (add_motive_typed e (a::natT::g)) hn
  have hf : HasType e g (stepTy addM) (.sort 1) :=
    HasType.pi (nat_type e g) (HasType.pi ha hb)
  have hc : Conv e (.pi natT (.pi natT natT)) (stepTy addM) :=
    Conv.pi (Conv.refl natT) (Conv.pi
      (Conv.symm (Conv.beta natT natT (.var 0)))
      (Conv.symm (Conv.beta natT natT (.app succT (.var 1)))))
  exact HasType.conv hs' hc hf

theorem add_typed (e : Env) (g : Ctx) (a b : Term)
    (ha : HasType e g a natT) (hb : HasType e g b natT) :
    HasType e g (addTerm a b) natT := by
  have hp := add_motive_typed e g
  have hz : HasType e g (.app addM zeroT) (.sort 1) :=
    HasType.app hp (zero_type e g)
  have hz' : HasType e g a (.app addM zeroT) :=
    HasType.conv ha (Conv.symm (Conv.beta natT natT zeroT)) hz
  have hr := rec_apply_n e g 1 addM a addS b hp hz' (add_step_typed e g) hb
  exact HasType.conv hr (Conv.beta natT natT b) (nat_type e g)

theorem add_arg_left (e : Env) (a b k : Term) (h : Reduces e a b) :
    Reduces e (addTerm a k) (addTerm b k) :=
  reduces_app_fun e _ _ k
    (reduces_app_fun e _ _ addS (reduces_app_arg e a b (.app (recT 1) addM) h))

theorem add_arg_right (e : Env) (a b k : Term) (h : Reduces e a b) :
    Reduces e (addTerm k a) (addTerm k b) :=
  reduces_app_arg e a b (.app (.app (.app (recT 1) addM) k) addS) h

theorem add_num_reduces (e : Env) (a b : Nat) :
    Reduces e (addTerm (numeral a) (numeral b)) (numeral (a+b)) := by
  induction b with
  | zero => exact Reduces.single (RawStep.iotaZero 1 addM (numeral a) addS)
  | succ b ih =>
    let q := addTerm (numeral a) (numeral b)
    have h1 : RawStep e (addTerm (numeral a) (numeral (b+1)))
        (.app (.app addS (numeral b)) q) :=
      RawStep.iotaSucc 1 addM (numeral a) addS (numeral b)
    have h2 : RawStep e (.app (.app addS (numeral b)) q)
        (.app (.lam natT (.app succT (.var 0))) q) :=
      RawStep.appFun q (RawStep.beta natT (.lam natT (.app succT (.var 0))) (numeral b))
    have h3 : RawStep e (.app (.lam natT (.app succT (.var 0))) q) (.app succT q) := by
      simpa [subst, succT, lift_zero] using
        (RawStep.beta (e := e) natT (.app succT (.var 0)) q)
    exact Reduces.trans (Reduces.single h1)
      (Reduces.trans (Reduces.single h2)
        (Reduces.trans (Reduces.single h3) (reduces_app_arg e _ _ succT ih)))

inductive Arith where
  | zero : Arith
  | succ : Arith → Arith
  | add : Arith → Arith → Arith
  deriving DecidableEq, Repr

def embed : Arith → Term
  | .zero => zeroT
  | .succ x => .app succT (embed x)
  | .add x y => addTerm (embed x) (embed y)

def evalArith : Arith → Nat
  | .zero => 0
  | .succ x => evalArith x + 1
  | .add x y => evalArith x + evalArith y

theorem embed_typed (e : Env) (g : Ctx) (x : Arith) :
    HasType e g (embed x) natT := by
  induction x with
  | zero => exact zero_type e g
  | succ x ih => exact HasType.app (succ_type e g) ih
  | add x y ihx ihy => exact add_typed e g _ _ ihx ihy

theorem embed_reduces (e : Env) (x : Arith) :
    Reduces e (embed x) (numeral (evalArith x)) := by
  induction x with
  | zero => exact Reduces.refl _
  | succ x ih => exact reduces_app_arg e _ _ succT ih
  | add x y ihx ihy =>
    exact Reduces.trans (add_arg_left e _ _ (embed y) ihx)
      (Reduces.trans (add_arg_right e _ _ (numeral (evalArith x)) ihy)
        (add_num_reduces e (evalArith x) (evalArith y)))

theorem embed_normalizes (e : Env) (x : Arith) :
    NormalReduct e (embed x) (numeral (evalArith x)) :=
  ⟨embed_reduces e x, numeral_normal e _⟩

theorem arith_weak_normalization (e : Env) (x : Arith) : Normalizes e (embed x) :=
  ⟨numeral (evalArith x), embed_normalizes e x⟩

theorem arith_canonical (e : Env) (x : Arith) (n : Term)
    (he : CheckedEnv e) (hn : NormalReduct e (embed x) n) :
    n = numeral (evalArith x) :=
  normal_reduct_unique e _ _ _ he hn (embed_normalizes e x)

theorem arith_conv_iff (e : Env) (x y : Arith) (he : CheckedEnv e) :
    Conv e (embed x) (embed y) ↔ evalArith x = evalArith y := by
  have h := normal_conv_iff e _ _ _ _ he (embed_normalizes e x) (embed_normalizes e y)
  constructor
  · intro hc
    exact numeral_inj _ _ (h.mp hc)
  · intro heq
    exact h.mpr (congrArg numeral heq)

theorem arith_normal_iff (e : Env) (x : Arith) (he : CheckedEnv e) :
    RawNormal e (embed x) ↔ embed x = numeral (evalArith x) := by
  constructor
  · intro hn
    exact arith_canonical e x _ he ⟨Reduces.refl _,hn⟩
  · intro h
    rw [h]
    exact numeral_normal e _

theorem arith_decision_correct (e : Env) (x y : Arith) (he : CheckedEnv e) :
    decide (evalArith x = evalArith y) = true ↔ Conv e (embed x) (embed y) := by
  constructor
  · intro h
    exact (arith_conv_iff e x y he).mpr (of_decide_eq_true h)
  · intro h
    have heq := (arith_conv_iff e x y he).mp h
    simp [heq]

-- The evaluator is structurally recursive on Arith, not on arbitrary Term.
-- No claim of strong normalization or full-calculus canonicity.

#print axioms normal_reduct_unique
#print axioms normal_conv_iff
#print axioms normal_typed
#print axioms normal_not_beta
#print axioms normal_not_iota_zero
#print axioms normal_not_iota_succ
#print axioms closed_not_var
#print axioms zero_normal
#print axioms succ_normal
#print axioms succ_app_normal
#print axioms numeral_normal
#print axioms numeral_typed
#print axioms numeral_inj
#print axioms var0_nat
#print axioms add_motive_typed
#print axioms add_step_typed
#print axioms add_typed
#print axioms add_arg_left
#print axioms add_arg_right
#print axioms add_num_reduces
#print axioms embed_typed
#print axioms embed_reduces
#print axioms embed_normalizes
#print axioms arith_weak_normalization
#print axioms arith_canonical
#print axioms arith_conv_iff
#print axioms arith_normal_iff
#print axioms arith_decision_correct
end SeedLeanFormal.Canonical090
#eval IO.println "SEEDLEAN090_CANONICAL_SPEC_COMPLETE"
