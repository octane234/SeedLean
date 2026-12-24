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
