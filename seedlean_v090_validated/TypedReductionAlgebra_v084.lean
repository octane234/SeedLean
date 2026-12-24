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
