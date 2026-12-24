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
