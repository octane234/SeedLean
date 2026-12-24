import BinderCore
/-! Candidate v0.8.9: raw subject reduction in the unchanged frozen calculus.
Only checked environments and well-formed contexts; no termination claim. -/
namespace SeedLeanFormal.Subject089
open SeedLeanFormal Dependent080 Context081 Naturality082 Binder083 Reduction084 Inversion085 Rigidity086
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

-- Identity images between declaration-by-declaration convertible contexts.
inductive CtxConvertible (e : Env) : Ctx → Ctx → Prop where
  | empty : CtxConvertible e [] []
  | push {g h : Ctx} {a b : Term} {u v : Nat} :
      CtxConvertible e g h → HasType e g a (.sort u) →
      HasType e h b (.sort v) → Conv e a b → CtxConvertible e (a::g) (b::h)

theorem context_wellformed (e : Env) (g h : Ctx) (hc : CtxConvertible e g h) :
    WellFormedCtx e g ∧ WellFormedCtx e h := by
  induction hc with
  | empty => exact ⟨WellFormedCtx.empty, WellFormedCtx.empty⟩
  | push hc ha hb hc' ih => exact ⟨WellFormedCtx.push ih.1 ha, WellFormedCtx.push ih.2 hb⟩

theorem context_symm (e : Env) (g h : Ctx) (hc : CtxConvertible e g h) :
    CtxConvertible e h g := by
  induction hc with
  | empty => exact CtxConvertible.empty
  | push hc ha hb hc' ih => exact CtxConvertible.push ih hb ha (Conv.symm hc')

theorem context_identity (e : Env) (g h : Ctx) (he : CheckedEnv e)
    (hc : CtxConvertible e g h) : TypedSub e g h Term.var := by
  induction hc with
  | empty => exact typedSub_id e []
  | @push g h a b u v hc ha hb hc' ih =>
    have h1 : TypedSub e (a::g) (a::h) Term.var := by
      simpa only [psub_id, upSub_id] using typedSub_up e g h Term.var a he ih
    have h2 : HasType e h a (.sort u) := by
      simpa only [psub_id] using psub_typing e g a (.sort u) ha he h Term.var ih
    have h3 := head_context_image e h a b u he h2 hc'
    simpa only [psub_id] using typedSub_comp e (a::g) (a::h) (b::h) Term.var Term.var he h1 h3

theorem context_transport (e : Env) (g h : Ctx) (t a : Term)
    (he : CheckedEnv e) (hc : CtxConvertible e g h) (ht : HasType e g t a) : HasType e h t a := by
  simpa only [psub_id] using psub_typing e g t a ht he h Term.var (context_identity e g h he hc)

theorem context_equivalence (e : Env) (g h : Ctx) (t a : Term)
    (he : CheckedEnv e) (hc : CtxConvertible e g h) : HasType e g t a ↔ HasType e h t a :=
  ⟨context_transport e g h t a he hc, context_transport e h g t a he (context_symm e g h hc)⟩

theorem restore_type (e : Env) (g : Ctx) (x y a b : Term)
    (he : CheckedEnv e) (hg : WellFormedCtx e g)
    (hx : HasType e g x a) (hy : HasType e g y b) (hc : Conv e b a) :
    HasType e g y a := by
  obtain ⟨u,hu⟩ := typing_regularity e g x a hx he hg
  exact HasType.conv hy hc hu

-- Given the canonical function type, inversion determines the argument type
-- and result up to conversion, even when the original typing used conversion.
theorem canonical_app (e : Env) (g : Ctx) (f x a b t : Term)
    (he : CheckedEnv e) (hg : WellFormedCtx e g)
    (hf : HasType e g f (.pi a b)) (ht : HasType e g (.app f x) t) :
    HasType e g x a ∧ Conv e (subst x 0 b) t := by
  obtain ⟨c,d,hf',hx,hc⟩ := invert_app e g f x t ht
  have hp := _root_.SeedLeanFormal.Iota088.checked_typing_unique e g f (.pi a b) (.pi c d) he hf hf'
  obtain ⟨hdom,hcod⟩ := _root_.SeedLeanFormal.Iota088.checked_pi_injective e he a b c d hp
  obtain ⟨u,hu⟩ := typing_regularity e g f (.pi a b) hf he hg
  obtain ⟨v,w,ha,hb,hcv⟩ := invert_pi e g a b (.sort u) hu
  have hsub : Conv e (subst x 0 b) (subst x 0 d) := by
    simpa only [psub_head] using psub_conversion e (headImage x) b d hcod he
  exact ⟨HasType.conv hx (Conv.symm hdom) ha, Conv.trans hsub hc⟩

-- Inserting an extra shift anywhere in the gap created by a uniform lift.
theorem lift_gap (t : Term) (d c : Nat) :
    lift 1 (d+c) (lift d c t) = lift (d+1) c t := by
  induction t generalizing c with
  | sort u => rfl
  | var i =>
    by_cases h : c ≤ i
    · have h' : d+c ≤ i+d := by omega
      simp [lift,h,h',Nat.add_assoc]
    · have h' : ¬ d+c ≤ i := by omega
      simp [lift,h,h']
  | cn k => rfl
  | pi a b ia ib =>
    simp only [lift]
    rw [ia c, Nat.add_assoc d c 1, ib (c + 1)]
  | lam a b ia ib =>
    simp only [lift]
    rw [ia c, Nat.add_assoc d c 1, ib (c + 1)]
  | app f x ihf ihx => simp only [lift, ihf, ihx]

theorem subst_gap (x p : Term) (d : Nat) :
    subst x d (lift (d+1) 0 p) = lift d 0 p := by
  rw [← lift_gap p d 0]
  exact subst_lift_cancel x (lift d 0 p) d

-- Recursor telescope made explicit after each argument. All p may be open.
def stepTy (p : Term) : Term :=
  .pi natT (.pi (.app (lift 1 0 p) (.var 0))
                   (.app (lift 2 0 p) (.app succT (.var 1))))
def resultTy (p : Term) : Term := .pi natT (.app (lift 1 0 p) (.var 0))
def afterP (p : Term) : Term :=
  .pi (.app p zeroT)
    (.pi (.pi natT (.pi (.app (lift 2 0 p) (.var 0))
                        (.app (lift 3 0 p) (.app succT (.var 1)))))
      (.pi natT (.app (lift 3 0 p) (.var 0))))
def afterZ (p : Term) : Term :=
  .pi (stepTy p) (.pi natT (.app (lift 2 0 p) (.var 0)))
def stepAfterN (p n : Term) : Term :=
  .pi (.app p n) (.app (lift 1 0 p) (.app succT (lift 1 0 n)))

theorem rec_subst_p (u : Nat) (p : Term) :
    recType u = .pi (recM u) (.pi recB (.pi recD recR)) ∧
    subst p 0 (.pi recB (.pi recD recR)) = afterP p := by
  constructor
  · rfl
  · simp [recB,recD,recP,recQ,recR,afterP,subst,lift_zero,natT,zeroT,succT]

theorem rec_subst_z (p z : Term) :
    afterP p = .pi (.app p zeroT)
      (.pi (.pi natT (.pi (.app (lift 2 0 p) (.var 0))
                          (.app (lift 3 0 p) (.app succT (.var 1)))))
        (.pi natT (.app (lift 3 0 p) (.var 0)))) ∧
    subst z 0 (.pi (.pi natT (.pi (.app (lift 2 0 p) (.var 0))
                                  (.app (lift 3 0 p) (.app succT (.var 1)))))
      (.pi natT (.app (lift 3 0 p) (.var 0)))) = afterZ p := by
  constructor
  · rfl
  · simp [afterZ,stepTy,subst,subst_gap,natT,succT]

theorem rec_subst_s (p s : Term) :
    subst s 0 (.pi natT (.app (lift 2 0 p) (.var 0))) = resultTy p := by
  simp [resultTy,subst,subst_gap,natT]

theorem rec_subst_n (p n : Term) :
    subst n 0 (.app (lift 1 0 p) (.var 0)) = .app p n := by
  simp [subst,subst_lift_cancel,lift_zero]

theorem step_subst_n (p n : Term) :
    subst n 0 (.pi (.app (lift 1 0 p) (.var 0))
                        (.app (lift 2 0 p) (.app succT (.var 1)))) = stepAfterN p n := by
  simp [stepAfterN,subst,subst_gap,subst_lift_cancel,lift_zero,succT]

theorem step_subst_ih (p n x : Term) :
    subst x 0 (.app (lift 1 0 p) (.app succT (lift 1 0 n))) =
    .app p (.app succT n) := by
  simp [subst,subst_lift_cancel,succT]

-- Canonical types of the partial applications, with no conversion oracle.
theorem rec_apply_p (e : Env) (g : Ctx) (u : Nat) (p : Term)
    (hp : HasType e g p (recM u)) : HasType e g (.app (recT u) p) (afterP p) := by
  have hf : HasType e g (recT u) (.pi (recM u) (.pi recB (.pi recD recR))) :=
    HasType.cn g (.natRec u) _ rfl
  simpa only [(rec_subst_p u p).2] using HasType.app hf hp

theorem rec_apply_z (e : Env) (g : Ctx) (u : Nat) (p z : Term)
    (hp : HasType e g p (recM u)) (hz : HasType e g z (.app p zeroT)) :
    HasType e g (.app (.app (recT u) p) z) (afterZ p) := by
  have hf : HasType e g (.app (recT u) p) (.pi (.app p zeroT)
      (.pi (.pi natT (.pi (.app (lift 2 0 p) (.var 0))
                          (.app (lift 3 0 p) (.app succT (.var 1)))))
        (.pi natT (.app (lift 3 0 p) (.var 0))))) := rec_apply_p e g u p hp
  simpa only [(rec_subst_z p z).2] using HasType.app hf hz

theorem rec_apply_s (e : Env) (g : Ctx) (u : Nat) (p z s : Term)
    (hp : HasType e g p (recM u)) (hz : HasType e g z (.app p zeroT))
    (hs : HasType e g s (stepTy p)) :
    HasType e g (.app (.app (.app (recT u) p) z) s) (resultTy p) := by
  have hf : HasType e g (.app (.app (recT u) p) z)
      (.pi (stepTy p) (.pi natT (.app (lift 2 0 p) (.var 0)))) := rec_apply_z e g u p z hp hz
  simpa only [rec_subst_s] using HasType.app hf hs

theorem rec_apply_n (e : Env) (g : Ctx) (u : Nat) (p z s n : Term)
    (hp : HasType e g p (recM u)) (hz : HasType e g z (.app p zeroT))
    (hs : HasType e g s (stepTy p)) (hn : HasType e g n natT) :
    HasType e g (recApp u p z s n) (.app p n) := by
  have hf : HasType e g (.app (.app (.app (recT u) p) z) s)
      (.pi natT (.app (lift 1 0 p) (.var 0))) := rec_apply_s e g u p z s hp hz hs
  simpa only [recApp, rec_subst_n] using HasType.app hf hn

theorem rec_inversion (e : Env) (g : Ctx) (u : Nat) (p z s n t : Term)
    (he : CheckedEnv e) (hg : WellFormedCtx e g)
    (ht : HasType e g (recApp u p z s n) t) :
    HasType e g p (recM u) ∧ HasType e g z (.app p zeroT) ∧
    HasType e g s (stepTy p) ∧ HasType e g n natT ∧ Conv e (.app p n) t := by
  obtain ⟨a,b,h3,hn',hc3⟩ := invert_app e g (.app (.app (.app (recT u) p) z) s) n t ht
  obtain ⟨c,d,h2,hs',hc2⟩ := invert_app e g (.app (.app (recT u) p) z) s (.pi a b) h3
  obtain ⟨j,k,h1,hz',hc1⟩ := invert_app e g (.app (recT u) p) z (.pi c d) h2
  have h0 : HasType e g (recT u) (.pi (recM u) (.pi recB (.pi recD recR))) :=
    HasType.cn g (.natRec u) _ rfl
  have hp := (canonical_app e g (recT u) p (recM u) (.pi recB (.pi recD recR)) (.pi j k) he hg h0 h1).1
  have h1c := rec_apply_p e g u p hp
  have hz := (canonical_app e g (.app (recT u) p) z (.app p zeroT)
    (.pi (.pi natT (.pi (.app (lift 2 0 p) (.var 0))
                        (.app (lift 3 0 p) (.app succT (.var 1)))))
      (.pi natT (.app (lift 3 0 p) (.var 0)))) (.pi c d) he hg h1c h2).1
  have h2c := rec_apply_z e g u p z hp hz
  have hs := (canonical_app e g (.app (.app (recT u) p) z) s (stepTy p)
    (.pi natT (.app (lift 2 0 p) (.var 0))) (.pi a b) he hg h2c h3).1
  have h3c := rec_apply_s e g u p z s hp hz hs
  obtain ⟨hn,hconv⟩ := canonical_app e g (.app (.app (.app (recT u) p) z) s) n natT (.app (lift 1 0 p) (.var 0)) t he hg h3c ht
  exact ⟨hp,hz,hs,hn,by simpa only [rec_subst_n] using hconv⟩

theorem iota_zero_preservation (e : Env) (g : Ctx) (u : Nat) (p z s t : Term)
    (he : CheckedEnv e) (hg : WellFormedCtx e g)
    (ht : HasType e g (recApp u p z s zeroT) t) : HasType e g z t := by
  obtain ⟨hp,hz,hs,hn,hc⟩ := rec_inversion e g u p z s zeroT t he hg ht
  exact restore_type e g _ z t _ he hg ht hz hc

theorem iota_succ_preservation (e : Env) (g : Ctx) (u : Nat) (p z s n t : Term)
    (he : CheckedEnv e) (hg : WellFormedCtx e g)
    (ht : HasType e g (recApp u p z s (.app succT n)) t) :
    HasType e g (.app (.app s n) (recApp u p z s n)) t := by
  obtain ⟨hp,hz,hs,hn',hc⟩ := rec_inversion e g u p z s (.app succT n) t he hg ht
  have hn := (canonical_app e g succT n natT natT natT he hg (succ_type e g) hn').1
  have hrec := rec_apply_n e g u p z s n hp hz hs hn
  have hstep : HasType e g (.app s n) (stepAfterN p n) := by
    have hf : HasType e g s (.pi natT (.pi (.app (lift 1 0 p) (.var 0))
                       (.app (lift 2 0 p) (.app succT (.var 1))))) := hs
    simpa only [step_subst_n] using HasType.app hf hn
  have hf : HasType e g (.app s n) (.pi (.app p n) (.app (lift 1 0 p) (.app succT (lift 1 0 n)))) := hstep
  have hy : HasType e g (.app (.app s n) (recApp u p z s n)) (.app p (.app succT n)) := by
    simpa only [step_subst_ih] using HasType.app hf hrec
  exact restore_type e g _ _ t _ he hg ht hy hc

-- All ten constructors of the frozen RawStep, including domain changes.
theorem raw_subject_reduction (e : Env) (x y : Term)
    (hs : RawStep e x y) (he : CheckedEnv e) :
    ∀ (g : Ctx) (t : Term), WellFormedCtx e g → HasType e g x t → HasType e g y t := by
  induction hs with
  | beta a b x =>
    intro g t hg ht
    exact _root_.SeedLeanFormal.Iota088.checked_root_beta_preservation e g a b x t he hg ht
  | delta n d hl =>
    intro g t hg ht
    exact delta_subject_reduction e g n d t he hg hl ht
  | iotaZero u p z s =>
    intro g t hg ht
    exact iota_zero_preservation e g u p z s t he hg ht
  | iotaSucc u p z s n =>
    intro g t hg ht
    exact iota_succ_preservation e g u p z s n t he hg ht
  | @appFun f f' x hs ih =>
    intro g t hg ht
    obtain ⟨a,b,hf,hx,hc⟩ := invert_app e g f x t ht
    exact restore_type e g _ _ t _ he hg ht (HasType.app (ih g (.pi a b) hg hf) hx) hc
  | @appArg f x y hs ih =>
    intro g t hg ht
    obtain ⟨a,b,hf,hx,hc⟩ := invert_app e g f x t ht
    have hy := ih g a hg hx
    have hconv := subst_argument_conv e b y x he (Conv.symm (raw_step_conversion e x y hs))
    exact restore_type e g _ _ t _ he hg ht (HasType.app hf hy) (Conv.trans hconv hc)
  | @lamBody a b b' hs ih =>
    intro g t hg ht
    obtain ⟨u,v,ha,hb,hc⟩ := invert_lam e g a b t ht
    have hy := HasType.lam ha (ih (a::g) v (WellFormedCtx.push hg ha) hb)
    exact restore_type e g _ _ t _ he hg ht hy hc
  | @piBody a b b' hs ih =>
    intro g t hg ht
    obtain ⟨u,v,ha,hb,hc⟩ := invert_pi e g a b t ht
    have hy := HasType.pi ha (ih (a::g) (.sort v) (WellFormedCtx.push hg ha) hb)
    exact restore_type e g _ _ t _ he hg ht hy hc
  | @lamDomain a a' b hs ih =>
    intro g t hg ht
    obtain ⟨u,v,ha,hb,hc⟩ := invert_lam e g a b t ht
    have ha' := ih g (.sort u) hg ha
    have hd := raw_step_conversion e a a' hs
    have hb' := head_context_transport e g a a' b v u he ha hd hb
    exact restore_type e g _ _ t _ he hg ht (HasType.lam ha' hb')
      (Conv.trans (Conv.pi (Conv.symm hd) (Conv.refl v)) hc)
  | @piDomain a a' b hs ih =>
    intro g t hg ht
    obtain ⟨u,v,ha,hb,hc⟩ := invert_pi e g a b t ht
    have ha' := ih g (.sort u) hg ha
    have hb' := head_context_transport e g a a' b (.sort v) u he ha (raw_step_conversion e a a' hs) hb
    exact restore_type e g _ _ t _ he hg ht (HasType.pi ha' hb') hc

theorem reduces_subject_reduction (e : Env) (g : Ctx) (x y t : Term)
    (he : CheckedEnv e) (hg : WellFormedCtx e g)
    (hs : Reduces e x y) (ht : HasType e g x t) : HasType e g y t := by
  revert ht
  induction hs with
  | refl x => intro ht; exact ht
  | single hs => intro ht; exact raw_subject_reduction e _ _ hs he g t hg ht
  | trans h1 h2 ih1 ih2 => intro ht; exact ih2 (ih1 ht)

theorem raw_type_formation_preserved (e : Env) (g : Ctx) (a b : Term) (u : Nat)
    (he : CheckedEnv e) (hg : WellFormedCtx e g) (hs : RawStep e a b)
    (ha : HasType e g a (.sort u)) : HasType e g b (.sort u) :=
  raw_subject_reduction e a b hs he g (.sort u) hg ha

theorem raw_step_typed_conversion (e : Env) (g : Ctx) (x y t : Term)
    (he : CheckedEnv e) (hg : WellFormedCtx e g) (hs : RawStep e x y)
    (ht : HasType e g x t) : TypedConversion e g x y t :=
  ⟨ht,raw_subject_reduction e x y hs he g t hg ht,raw_step_conversion e x y hs⟩

-- Conversion still is not a typed symmetric rewriting relation.
theorem reverse_beta_not_preservation :
    HasType [] [] zeroT natT ∧ Conv [] zeroT (.app (.lam natT zeroT) (.var 0)) ∧
    ¬ HasType [] [] (.app (.lam natT zeroT) (.var 0)) natT := by
  refine ⟨zero_type [] [], Conv.symm (Conv.beta natT zeroT (.var 0)), ?_⟩
  intro h
  have hs := typing_term_scope [] [] _ _ h
  simp [Scoped,natT,zeroT] at hs

def openDelta : Decl := ⟨.defn,natT,.var 0⟩
def openDeltaEnv : Env := [("open",openDelta)]
theorem unchecked_delta_not_preservation :
    HasType openDeltaEnv [] (.cn (.user "open")) natT ∧
    RawStep openDeltaEnv (.cn (.user "open")) (.var 0) ∧
    ¬ HasType openDeltaEnv [] (.var 0) natT := by
  refine ⟨HasType.cn [] (.user "open") natT rfl, RawStep.delta "open" openDelta rfl, ?_⟩
  intro h
  have hs := typing_term_scope openDeltaEnv [] _ _ h
  simp [Scoped] at hs

set_option pp.width 240
#print axioms context_wellformed
#print axioms context_symm
#print axioms context_identity
#print axioms context_transport
#print axioms context_equivalence
#print axioms restore_type
#print axioms canonical_app
#print axioms lift_gap
#print axioms subst_gap
#print axioms rec_subst_p
#print axioms rec_subst_z
#print axioms rec_subst_s
#print axioms rec_subst_n
#print axioms step_subst_n
#print axioms step_subst_ih
#print axioms rec_apply_p
#print axioms rec_apply_z
#print axioms rec_apply_s
#print axioms rec_apply_n
#print axioms rec_inversion
#print axioms iota_zero_preservation
#print axioms iota_succ_preservation
#print axioms raw_subject_reduction
#print axioms reduces_subject_reduction
#print axioms raw_type_formation_preserved
#print axioms raw_step_typed_conversion
#print axioms reverse_beta_not_preservation
#print axioms unchecked_delta_not_preservation
end SeedLeanFormal.Subject089
#eval IO.println "SEEDLEAN089_SUBJECT_SPEC_COMPLETE"
