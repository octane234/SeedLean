namespace SeedLeanFormal.Rigidity086
open SeedLeanFormal Dependent080 Context081 Naturality082 Binder083 Reduction084 Inversion085
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

-- Reflexive transitive closure. No new reduction or conversion rules.
inductive Reduces (e : Env) : Term → Term → Prop where
  | refl (t : Term) : Reduces e t t
  | single {x y : Term} : RawStep e x y → Reduces e x y
  | trans {x y z : Term} : Reduces e x y → Reduces e y z → Reduces e x z

def Join (e : Env) (x y : Term) : Prop :=
  ∃ z, Reduces e x z ∧ Reduces e y z

def Confluent (e : Env) : Prop :=
  ∀ x y z, Reduces e x y → Reduces e x z → Join e y z

def SortRigid (e : Env) : Prop :=
  ∀ u v, Conv e (.sort u) (.sort v) → u = v

def RawNormal (e : Env) (x : Term) : Prop :=
  ∀ y, ¬ RawStep e x y

theorem reduces_conv (e : Env) (x y : Term) (h : Reduces e x y) : Conv e x y := by
  induction h with
  | refl t => exact Conv.refl t
  | single hs => exact raw_step_conversion e _ _ hs
  | trans h1 h2 ih1 ih2 => exact Conv.trans ih1 ih2

theorem reduces_app_fun (e : Env) (x y k : Term) (h : Reduces e x y) :
    Reduces e (.app x k) (.app y k) := by
  induction h with
  | refl t => exact Reduces.refl _
  | single hs => exact Reduces.single (RawStep.appFun k hs)
  | trans h1 h2 ih1 ih2 => exact Reduces.trans ih1 ih2

theorem reduces_app_arg (e : Env) (x y k : Term) (h : Reduces e x y) :
    Reduces e (.app k x) (.app k y) := by
  induction h with
  | refl t => exact Reduces.refl _
  | single hs => exact Reduces.single (RawStep.appArg k hs)
  | trans h1 h2 ih1 ih2 => exact Reduces.trans ih1 ih2

theorem reduces_pi_domain (e : Env) (x y k : Term) (h : Reduces e x y) :
    Reduces e (.pi x k) (.pi y k) := by
  induction h with
  | refl t => exact Reduces.refl _
  | single hs => exact Reduces.single (RawStep.piDomain k hs)
  | trans h1 h2 ih1 ih2 => exact Reduces.trans ih1 ih2

theorem reduces_pi_body (e : Env) (x y k : Term) (h : Reduces e x y) :
    Reduces e (.pi k x) (.pi k y) := by
  induction h with
  | refl t => exact Reduces.refl _
  | single hs => exact Reduces.single (RawStep.piBody k hs)
  | trans h1 h2 ih1 ih2 => exact Reduces.trans ih1 ih2

theorem reduces_lam_domain (e : Env) (x y k : Term) (h : Reduces e x y) :
    Reduces e (.lam x k) (.lam y k) := by
  induction h with
  | refl t => exact Reduces.refl _
  | single hs => exact Reduces.single (RawStep.lamDomain k hs)
  | trans h1 h2 ih1 ih2 => exact Reduces.trans ih1 ih2

theorem reduces_lam_body (e : Env) (x y k : Term) (h : Reduces e x y) :
    Reduces e (.lam k x) (.lam k y) := by
  induction h with
  | refl t => exact Reduces.refl _
  | single hs => exact Reduces.single (RawStep.lamBody k hs)
  | trans h1 h2 ih1 ih2 => exact Reduces.trans ih1 ih2

theorem join_refl (e : Env) (x : Term) : Join e x x :=
  ⟨x, Reduces.refl x, Reduces.refl x⟩

theorem join_symm (e : Env) (x y : Term) (h : Join e x y) : Join e y x := by
  obtain ⟨z,hx,hy⟩ := h
  exact ⟨z,hy,hx⟩

theorem reduces_join (e : Env) (x y : Term) (h : Reduces e x y) : Join e x y :=
  ⟨y,h,Reduces.refl y⟩

theorem join_conv (e : Env) (x y : Term) (h : Join e x y) : Conv e x y := by
  obtain ⟨z,hx,hy⟩ := h
  exact Conv.trans (reduces_conv e _ _ hx) (Conv.symm (reduces_conv e _ _ hy))

theorem join_trans_if_confluent (e : Env) (x y z : Term) (hc : Confluent e)
    (h1 : Join e x y) (h2 : Join e y z) : Join e x z := by
  obtain ⟨p,hxp,hyp⟩ := h1
  obtain ⟨q,hyq,hzq⟩ := h2
  obtain ⟨r,hpr,hqr⟩ := hc y p q hyp hyq
  exact ⟨r,Reduces.trans hxp hpr,Reduces.trans hzq hqr⟩

theorem join_app (e : Env) (a b c d : Term) (h1 : Join e a c) (h2 : Join e b d) :
    Join e (.app a b) (.app c d) := by
  obtain ⟨p,hap,hcp⟩ := h1
  obtain ⟨q,hbq,hdq⟩ := h2
  exact ⟨.app p q,
    Reduces.trans (reduces_app_fun e a p b hap) (reduces_app_arg e b q p hbq),
    Reduces.trans (reduces_app_fun e c p d hcp) (reduces_app_arg e d q p hdq)⟩

theorem join_pi (e : Env) (a b c d : Term) (h1 : Join e a c) (h2 : Join e b d) :
    Join e (.pi a b) (.pi c d) := by
  obtain ⟨p,hap,hcp⟩ := h1
  obtain ⟨q,hbq,hdq⟩ := h2
  exact ⟨.pi p q,
    Reduces.trans (reduces_pi_domain e a p b hap) (reduces_pi_body e b q p hbq),
    Reduces.trans (reduces_pi_domain e c p d hcp) (reduces_pi_body e d q p hdq)⟩

theorem join_lam (e : Env) (a b c d : Term) (h1 : Join e a c) (h2 : Join e b d) :
    Join e (.lam a b) (.lam c d) := by
  obtain ⟨p,hap,hcp⟩ := h1
  obtain ⟨q,hbq,hdq⟩ := h2
  exact ⟨.lam p q,
    Reduces.trans (reduces_lam_domain e a p b hap) (reduces_lam_body e b q p hbq),
    Reduces.trans (reduces_lam_domain e c p d hcp) (reduces_lam_body e d q p hdq)⟩

theorem raw_step_join (e : Env) (x y : Term) (h : RawStep e x y) : Join e x y :=
  reduces_join e x y (Reduces.single h)

theorem conversion_join_if_confluent (e : Env) (x y : Term) (hc : Confluent e)
    (h : Conv e x y) : Join e x y := by
  induction h with
  | refl t => exact join_refl e t
  | symm h ih => exact join_symm e _ _ ih
  | trans h1 h2 ih1 ih2 => exact join_trans_if_confluent e _ _ _ hc ih1 ih2
  | beta a b x => exact raw_step_join e _ _ (RawStep.beta a b x)
  | delta n d h => exact raw_step_join e _ _ (RawStep.delta n d h)
  | iotaZero u p z s => exact raw_step_join e _ _ (RawStep.iotaZero u p z s)
  | iotaSucc u p z s n => exact raw_step_join e _ _ (RawStep.iotaSucc u p z s n)
  | app h1 h2 ih1 ih2 => exact join_app e _ _ _ _ ih1 ih2
  | pi h1 h2 ih1 ih2 => exact join_pi e _ _ _ _ ih1 ih2
  | lam h1 h2 ih1 ih2 => exact join_lam e _ _ _ _ ih1 ih2

theorem conversion_iff_join_if_confluent (e : Env) (x y : Term) (hc : Confluent e) :
    Conv e x y ↔ Join e x y :=
  ⟨conversion_join_if_confluent e x y hc, join_conv e x y⟩

-- Pi cannot disappear along any forward raw reduction, even for unchecked e.
theorem raw_pi_projection (e : Env) (x y : Term) (h : RawStep e x y) :
    ∀ a b, x = .pi a b → ∃ c d, y = .pi c d ∧ Reduces e a c ∧ Reduces e b d := by
  cases h with
  | beta => intro a b hx; cases hx
  | delta => intro a b hx; cases hx
  | iotaZero => intro a b hx; simp [recApp] at hx
  | iotaSucc => intro a b hx; simp [recApp] at hx
  | appFun => intro a b hx; cases hx
  | appArg => intro a b hx; cases hx
  | lamBody => intro a b hx; cases hx
  | lamDomain => intro a b hx; cases hx
  | piBody =>
    intro a b hx
    cases hx
    exact ⟨_,_,rfl,Reduces.refl _,Reduces.single (by assumption)⟩
  | piDomain =>
    intro a b hx
    cases hx
    exact ⟨_,_,rfl,Reduces.single (by assumption),Reduces.refl _⟩

theorem reduces_pi_projection (e : Env) (x y : Term) (h : Reduces e x y) :
    ∀ a b, x = .pi a b → ∃ c d, y = .pi c d ∧ Reduces e a c ∧ Reduces e b d := by
  induction h with
  | refl t =>
    intro a b hx
    exact ⟨a,b,hx,Reduces.refl a,Reduces.refl b⟩
  | single hs => exact raw_pi_projection e _ _ hs
  | trans h1 h2 ih1 ih2 =>
    intro a b hx
    obtain ⟨c,d,hy,ha,hb⟩ := ih1 a b hx
    obtain ⟨f,g,hz,hc,hd⟩ := ih2 c d hy
    exact ⟨f,g,hz,Reduces.trans ha hc,Reduces.trans hb hd⟩

theorem join_pi_injective (e : Env) (a b c d : Term)
    (h : Join e (.pi a b) (.pi c d)) : Join e a c ∧ Join e b d := by
  obtain ⟨z,h1,h2⟩ := h
  obtain ⟨p,q,hp,ha,hb⟩ := reduces_pi_projection e _ _ h1 a b rfl
  obtain ⟨r,s,hr,hc,hd⟩ := reduces_pi_projection e _ _ h2 c d rfl
  have eq : Term.pi p q = Term.pi r s := hp.symm.trans hr
  injection eq with hpr hqs
  subst r
  subst s
  exact ⟨⟨p,ha,hc⟩,⟨q,hb,hd⟩⟩

theorem join_pi_iff (e : Env) (a b c d : Term) :
    Join e (.pi a b) (.pi c d) ↔ Join e a c ∧ Join e b d :=
  ⟨join_pi_injective e a b c d, fun h => join_pi e a b c d h.1 h.2⟩

theorem join_pi_conversion (e : Env) (a b c d : Term)
    (h : Join e (.pi a b) (.pi c d)) : Conv e a c ∧ Conv e b d := by
  obtain ⟨h1,h2⟩ := join_pi_injective e a b c d h
  exact ⟨join_conv e a c h1,join_conv e b d h2⟩

theorem sort_normal (e : Env) (u : Nat) : RawNormal e (.sort u) := by
  have aux : ∀ x y, RawStep e x y → x ≠ .sort u := by
    intro x y h
    cases h <;> simp [recApp]
  intro y h
  exact aux _ _ h rfl

theorem reduces_normal_identity (e : Env) (x y : Term) (h : Reduces e x y) :
    RawNormal e x → x = y := by
  induction h with
  | refl t => intro hn; rfl
  | single hs => intro hn; exact False.elim (hn _ hs)
  | trans h1 h2 ih1 ih2 =>
    intro hn
    have eq := ih1 hn
    exact eq.trans (ih2 (eq ▸ hn))

theorem join_normal_eq (e : Env) (x y : Term) (hx : RawNormal e x) (hy : RawNormal e y)
    (h : Join e x y) : x = y := by
  obtain ⟨z,h1,h2⟩ := h
  exact (reduces_normal_identity e x z h1 hx).trans (reduces_normal_identity e y z h2 hy).symm

theorem join_sort_rigid (e : Env) (u v : Nat) (h : Join e (.sort u) (.sort v)) : u = v := by
  have eq := join_normal_eq e _ _ (sort_normal e u) (sort_normal e v) h
  injection eq

theorem join_pi_sort_disjoint (e : Env) (a b : Term) (u : Nat) :
    ¬ Join e (.pi a b) (.sort u) := by
  intro h
  obtain ⟨z,h1,h2⟩ := h
  obtain ⟨p,q,hp,_,_⟩ := reduces_pi_projection e _ _ h1 a b rfl
  have hs := reduces_normal_identity e _ _ h2 (sort_normal e u)
  have eq : Term.sort u = Term.pi p q := hs.trans hp
  cases eq

theorem pi_injective_if_confluent (e : Env) (hc : Confluent e) : PiInjective e := by
  intro a b c d h
  exact join_pi_conversion e a b c d (conversion_join_if_confluent e _ _ hc h)

theorem sort_rigid_if_confluent (e : Env) (hc : Confluent e) : SortRigid e := by
  intro u v h
  exact join_sort_rigid e u v (conversion_join_if_confluent e _ _ hc h)

theorem pi_sort_disjoint_if_confluent (e : Env) (hc : Confluent e) (a b : Term) (u : Nat) :
    ¬ Conv e (.pi a b) (.sort u) := by
  intro h
  exact join_pi_sort_disjoint e a b u (conversion_join_if_confluent e _ _ hc h)

-- Unrestricted global delta may capture a free variable under beta.
theorem unchecked_global_conversion_collapse (t : Term) :
    Conv invalidEnv (.cn (.user "bad")) t := by
  have hl : lookup "bad" invalidEnv = some invalidDecl := by decide
  have hd : Conv invalidEnv (.cn (.user "bad")) (.var 0) :=
    Conv.delta "bad" invalidDecl hl
  have h1 : Conv invalidEnv (.app (.lam natT (.cn (.user "bad"))) t) (.cn (.user "bad")) :=
    Conv.beta natT (.cn (.user "bad")) t
  have h2 : Conv invalidEnv (.app (.lam natT (.cn (.user "bad"))) t) (.app (.lam natT (.var 0)) t) :=
    Conv.app (Conv.lam (Conv.refl natT) hd) (Conv.refl t)
  have h3 : Conv invalidEnv (.app (.lam natT (.var 0)) t) t := by
    simpa [subst, lift_zero] using (Conv.beta (e := invalidEnv) natT (.var 0) t)
  exact Conv.trans (Conv.symm h1) (Conv.trans h2 h3)

theorem unchecked_sort_collision : Conv invalidEnv (.sort 0) (.sort 1) :=
  Conv.trans (Conv.symm (unchecked_global_conversion_collapse (.sort 0)))
    (unchecked_global_conversion_collapse (.sort 1))

theorem unchecked_not_confluent : ¬ Confluent invalidEnv := by
  intro h
  have eq := sort_rigid_if_confluent invalidEnv h 0 1 unchecked_sort_collision
  cases eq

theorem beta_preservation_if_confluent (e : Env) (g : Ctx) (a b x t : Term)
    (he : CheckedEnv e) (hg : WellFormedCtx e g) (hc : Confluent e)
    (ht : HasType e g (.app (.lam a b) x) t) : HasType e g (subst x 0 b) t :=
  beta_subject_reduction_if_pi_injective e g a b x t he hg (pi_injective_if_confluent e hc) ht

-- Uniqueness up to conversion, not unique literal type expressions.
theorem typing_unique_if_rigid (e : Env) (g : Ctx) (t a b : Term)
    (he : CheckedEnv e) (hi : PiInjective e) (hs : SortRigid e)
    (h : HasType e g t a) (ht : HasType e g t b) : Conv e a b := by
  revert b
  induction h with
  | sort g u =>
    intro ty ht
    exact invert_sort e g u ty ht
  | var g i a hl =>
    intro ty ht
    obtain ⟨c,hc,hcv⟩ := invert_var e g i ty ht
    have eq := Option.some.inj (hl.symm.trans hc)
    subst c
    exact hcv
  | cn g c a hl =>
    intro ty ht
    obtain ⟨d,hd,hcv⟩ := invert_cn e g c ty ht
    have eq := Option.some.inj (hl.symm.trans hd)
    subst d
    exact hcv
  | @pi g a b u v ha hb ia ib =>
    intro ty ht
    obtain ⟨u',v',ha',hb',hc⟩ := invert_pi e g a b ty ht
    have eu := hs u u' (ia _ ha')
    have ev := hs v v' (ib _ hb')
    subst u'
    subst v'
    exact hc
  | @lam g a b t u ha hb ia ib =>
    intro ty ht
    obtain ⟨v,w,ha',hb',hc⟩ := invert_lam e g a b ty ht
    exact Conv.trans (Conv.pi (Conv.refl a) (ib _ hb')) hc
  | @app g f x a b hf hx ihf ihx =>
    intro ty ht
    obtain ⟨c,d,hf',hx',hc⟩ := invert_app e g f x ty ht
    obtain ⟨_,hbd⟩ := hi a b c d (ihf _ hf')
    have hcv : Conv e (subst x 0 b) (subst x 0 d) := by
      simpa only [psub_head] using psub_conversion e (headImage x) b d hbd he
    exact Conv.trans hcv hc
  | @conv g t a b u ht hc hb it ib =>
    intro ty ht'
    exact Conv.trans (Conv.symm hc) (it _ ht')

theorem typing_unique_if_confluent (e : Env) (g : Ctx) (t a b : Term)
    (he : CheckedEnv e) (hc : Confluent e) (h : HasType e g t a) (ht : HasType e g t b) :
    Conv e a b :=
  typing_unique_if_rigid e g t a b he (pi_injective_if_confluent e hc) (sort_rigid_if_confluent e hc) h ht

#print axioms reduces_conv
#print axioms reduces_app_fun
#print axioms reduces_app_arg
#print axioms reduces_pi_domain
#print axioms reduces_pi_body
#print axioms reduces_lam_domain
#print axioms reduces_lam_body
#print axioms join_refl
#print axioms join_symm
#print axioms reduces_join
#print axioms join_conv
#print axioms join_trans_if_confluent
#print axioms join_app
#print axioms join_pi
#print axioms join_lam
#print axioms raw_step_join
#print axioms conversion_join_if_confluent
#print axioms conversion_iff_join_if_confluent
#print axioms raw_pi_projection
#print axioms reduces_pi_projection
#print axioms join_pi_injective
#print axioms join_pi_iff
#print axioms join_pi_conversion
#print axioms sort_normal
#print axioms reduces_normal_identity
#print axioms join_normal_eq
#print axioms join_sort_rigid
#print axioms join_pi_sort_disjoint
#print axioms pi_injective_if_confluent
#print axioms sort_rigid_if_confluent
#print axioms pi_sort_disjoint_if_confluent
#print axioms unchecked_global_conversion_collapse
#print axioms unchecked_sort_collision
#print axioms unchecked_not_confluent
#print axioms beta_preservation_if_confluent
#print axioms typing_unique_if_rigid
#print axioms typing_unique_if_confluent
end SeedLeanFormal.Rigidity086
#eval IO.println "SEEDLEAN086_RIGIDITY_SPEC_COMPLETE"
