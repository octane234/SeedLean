/-! Confluence for beta + closed global delta. Iota deliberately excluded.
No new rules in the frozen kernel. Unrestricted terms, no normalization claim. -/
namespace SeedLeanFormal.Parallel087
open SeedLeanFormal Dependent080 Context081 Naturality082 Binder083 Reduction084 Inversion085 Rigidity086
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def ClosedValues (e : Env) : Prop :=
  ∀ n d, lookup n e = some d → Scoped 0 d.value

theorem checked_closed_values (e : Env) (he : CheckedEnv e) : ClosedValues e := by
  intro n d hl
  have ht := (checked_member_typing e he (n,d) (lookup_member e n d hl)).1
  exact typing_term_scope e [] d.value d.typ ht

-- Parallel beta and global delta; constants otherwise inert, including Nat.rec.
inductive Par (e : Env) : Term → Term → Prop where
  | sort (u : Nat) : Par e (.sort u) (.sort u)
  | var (i : Nat) : Par e (.var i) (.var i)
  | cn (c : Constant) : Par e (.cn c) (.cn c)
  | pi {a b c d : Term} : Par e a c → Par e b d → Par e (.pi a b) (.pi c d)
  | lam {a b c d : Term} : Par e a c → Par e b d → Par e (.lam a b) (.lam c d)
  | app {f x g y : Term} : Par e f g → Par e x y → Par e (.app f x) (.app g y)
  | beta {a b x a' b' x' : Term} : Par e a a' → Par e b b' → Par e x x' →
      Par e (.app (.lam a b) x) (subst x' 0 b')
  | delta (n : String) (d : Decl) : lookup n e = some d → Par e (.cn (.user n)) d.value

theorem par_refl (e : Env) (t : Term) : Par e t t := by
  induction t with
  | sort u => exact Par.sort u
  | var i => exact Par.var i
  | cn c => exact Par.cn c
  | pi a b ia ib => exact Par.pi ia ib
  | lam a b ia ib => exact Par.lam ia ib
  | app f x hf hx => exact Par.app hf hx

theorem par_ren (e : Env) (a b : Term) (hc : ClosedValues e) (h : Par e a b) :
    ∀ r, Par e (ren r a) (ren r b) := by
  induction h with
  | sort u => intro r; exact Par.sort u
  | var i => intro r; exact Par.var (r i)
  | cn c => intro r; exact Par.cn c
  | pi h1 h2 ih1 ih2 => intro r; exact Par.pi (ih1 r) (ih2 (upRen r))
  | lam h1 h2 ih1 ih2 => intro r; exact Par.lam (ih1 r) (ih2 (upRen r))
  | app h1 h2 ih1 ih2 => intro r; exact Par.app (ih1 r) (ih2 r)
  | beta h1 h2 h3 ih1 ih2 ih3 =>
    intro r
    simp only [ren, ren_subst0]
    exact Par.beta (ih1 r) (ih2 (upRen r)) (ih3 r)
  | delta n d hl =>
    intro r
    change Par e (.cn (.user n)) (ren r d.value)
    rw [ren_closed d.value r (hc n d hl)]
    exact Par.delta n d hl

theorem par_up_sub (e : Env) (hc : ClosedValues e) (s q : Nat → Term)
    (h : ∀ i, Par e (s i) (q i)) : ∀ i, Par e (upSub s i) (upSub q i) := by
  intro i
  cases i with
  | zero => exact Par.var 0
  | succ i => exact par_ren e _ _ hc (h i) Nat.succ

theorem par_psub (e : Env) (a b : Term) (hc : ClosedValues e) (h : Par e a b) :
    ∀ s q, (∀ i, Par e (s i) (q i)) → Par e (psub s a) (psub q b) := by
  induction h with
  | sort u => intro s q hs; exact Par.sort u
  | var i => intro s q hs; exact hs i
  | cn c => intro s q hs; exact Par.cn c
  | pi h1 h2 ih1 ih2 =>
    intro s q hs
    exact Par.pi (ih1 s q hs) (ih2 (upSub s) (upSub q) (par_up_sub e hc s q hs))
  | lam h1 h2 ih1 ih2 =>
    intro s q hs
    exact Par.lam (ih1 s q hs) (ih2 (upSub s) (upSub q) (par_up_sub e hc s q hs))
  | app h1 h2 ih1 ih2 =>
    intro s q hs
    exact Par.app (ih1 s q hs) (ih2 s q hs)
  | beta h1 h2 h3 ih1 ih2 ih3 =>
    intro s q hs
    simp only [psub, psub_subst0]
    exact Par.beta (ih1 s q hs) (ih2 (upSub s) (upSub q) (par_up_sub e hc s q hs)) (ih3 s q hs)
  | delta n d hl =>
    intro s q hs
    change Par e (.cn (.user n)) (psub q d.value)
    rw [psub_closed d.value q (hc n d hl)]
    exact Par.delta n d hl

theorem par_subst0 (e : Env) (hc : ClosedValues e) (b c x y : Term)
    (hb : Par e b c) (hx : Par e x y) : Par e (subst x 0 b) (subst y 0 c) := by
  have hs : ∀ i, Par e (headImage x i) (headImage y i) := by
    intro i
    cases i with
    | zero => exact hx
    | succ i => exact Par.var i
  simpa only [psub_head] using par_psub e b c hc hb (headImage x) (headImage y) hs

-- Complete development contracts only redexes present in the source.
-- In particular, it does not immediately contract a newly exposed lambda.
def devApp (f df dx : Term) : Term :=
  match f with
  | .lam _ _ =>
    match df with
    | .lam _ b => subst dx 0 b
    | _ => .app df dx
  | _ => .app df dx

def develop (e : Env) : Term → Term
  | .sort u => .sort u
  | .var i => .var i
  | .cn (.user n) =>
    match lookup n e with
    | some d => d.value
    | none => .cn (.user n)
  | .cn c => .cn c
  | .pi a b => .pi (develop e a) (develop e b)
  | .lam a b => .lam (develop e a) (develop e b)
  | .app f x => devApp f (develop e f) (develop e x)

theorem par_cn_develop (e : Env) (c : Constant) : Par e (.cn c) (develop e (.cn c)) := by
  cases c with
  | nat => exact Par.cn .nat
  | zero => exact Par.cn .zero
  | succ => exact Par.cn .succ
  | natRec u => exact Par.cn (.natRec u)
  | user n =>
    cases hl : lookup n e with
    | none => simpa only [develop,hl] using (Par.cn (e := e) (.user n))
    | some d => simpa only [develop,hl] using (Par.delta (e := e) n d hl)

theorem par_lam_inv (e : Env) (a b t : Term) (h : Par e (.lam a b) t) :
    ∃ c d, t = .lam c d ∧ Par e a c ∧ Par e b d := by
  cases h with
  | lam h1 h2 => exact ⟨_,_,rfl,h1,h2⟩

theorem par_lam_parts (e : Env) (a b c d : Term) (h : Par e (.lam a b) (.lam c d)) :
    Par e a c ∧ Par e b d := by
  cases h with
  | lam h1 h2 => exact ⟨h1,h2⟩

theorem par_app_develop (e : Env) (f x g y : Term) (hf : Par e f g)
    (hf' : Par e g (develop e f)) (hx' : Par e y (develop e x)) :
    Par e (.app g y) (develop e (.app f x)) := by
  cases f with
  | sort u => exact Par.app hf' hx'
  | var i => exact Par.app hf' hx'
  | cn c => exact Par.app hf' hx'
  | pi a b => exact Par.app hf' hx'
  | app a b => exact Par.app hf' hx'
  | lam a b =>
    obtain ⟨c,d,eq,_,_⟩ := par_lam_inv e a b g hf
    subst g
    have hh : Par e (.lam c d) (.lam (develop e a) (develop e b)) := hf'
    obtain ⟨ha,hb⟩ := par_lam_parts e c d (develop e a) (develop e b) hh
    simpa only [develop,devApp] using Par.beta ha hb hx'

theorem par_triangle (e : Env) (a b : Term) (hc : ClosedValues e) (h : Par e a b) :
    Par e b (develop e a) := by
  induction h with
  | sort u => exact Par.sort u
  | var i => exact Par.var i
  | cn c => exact par_cn_develop e c
  | pi h1 h2 ih1 ih2 => exact Par.pi ih1 ih2
  | lam h1 h2 ih1 ih2 => exact Par.lam ih1 ih2
  | app h1 h2 ih1 ih2 => exact par_app_develop e _ _ _ _ h1 ih1 ih2
  | beta h1 h2 h3 ih1 ih2 ih3 =>
    simpa only [develop,devApp] using par_subst0 e hc _ _ _ _ ih2 ih3
  | delta n d hl =>
    simpa only [develop,hl] using par_refl e d.value

theorem par_complete (e : Env) (hc : ClosedValues e) (a : Term) : Par e a (develop e a) :=
  par_triangle e a a hc (par_refl e a)

def Diamond (R : Term → Term → Prop) : Prop :=
  ∀ x y z, R x y → R x z → ∃ w, R y w ∧ R z w

theorem par_diamond (e : Env) (hc : ClosedValues e) : Diamond (Par e) := by
  intro x y z hy hz
  exact ⟨develop e x,par_triangle e x y hc hy,par_triangle e x z hc hz⟩

-- Generic reflexive-transitive closure; append is deliberately directional.
inductive Steps (R : Term → Term → Prop) : Term → Term → Prop where
  | refl (t : Term) : Steps R t t
  | tail {x y z : Term} : Steps R x y → R y z → Steps R x z

theorem steps_single (R : Term → Term → Prop) (x y : Term) (h : R x y) : Steps R x y :=
  Steps.tail (Steps.refl x) h

theorem steps_trans (R : Term → Term → Prop) (x y z : Term)
    (h : Steps R x y) (k : Steps R y z) : Steps R x z := by
  revert h
  induction k with
  | refl t => intro hh; exact hh
  | tail k1 k2 ih => intro hh; exact Steps.tail (ih hh) k2

theorem steps_map (R S : Term → Term → Prop) (f : Term → Term)
    (hmap : ∀ a b, R a b → Steps S (f a) (f b)) (x y : Term) (h : Steps R x y) :
    Steps S (f x) (f y) := by
  induction h with
  | refl t => exact Steps.refl _
  | tail h1 h2 ih => exact steps_trans S _ _ _ ih (hmap _ _ h2)

theorem strip (R : Term → Term → Prop) (hd : Diamond R) (x y : Term) (h : Steps R x y) :
    ∀ z, R x z → ∃ w, R y w ∧ Steps R z w := by
  induction h with
  | refl t =>
    intro z hz
    exact ⟨z,hz,Steps.refl z⟩
  | tail h1 h2 ih =>
    intro z hz
    obtain ⟨p,hyp,hzp⟩ := ih z hz
    obtain ⟨w,hqw,hpw⟩ := hd _ _ _ h2 hyp
    exact ⟨w,hqw,Steps.tail hzp hpw⟩

theorem steps_diamond (R : Term → Term → Prop) (hd : Diamond R) (x z : Term)
    (h : Steps R x z) : ∀ y, Steps R x y → ∃ w, Steps R y w ∧ Steps R z w := by
  induction h with
  | refl t =>
    intro y hy
    exact ⟨y,Steps.refl y,hy⟩
  | tail h1 h2 ih =>
    intro y hy
    obtain ⟨p,hyp,hzp⟩ := ih y hy
    obtain ⟨w,hpw,hzw⟩ := strip R hd _ _ hzp _ h2
    exact ⟨w,Steps.tail hyp hpw,hzw⟩

-- Exact compatible sequential beta-delta reduction. No iota constructor.
inductive BDStep (e : Env) : Term → Term → Prop where
  | beta (a b x : Term) : BDStep e (.app (.lam a b) x) (subst x 0 b)
  | delta (n : String) (d : Decl) : lookup n e = some d → BDStep e (.cn (.user n)) d.value
  | appFun {f g : Term} (x : Term) : BDStep e f g → BDStep e (.app f x) (.app g x)
  | appArg (f : Term) {x y : Term} : BDStep e x y → BDStep e (.app f x) (.app f y)
  | piDomain {a c : Term} (b : Term) : BDStep e a c → BDStep e (.pi a b) (.pi c b)
  | piBody (a : Term) {b d : Term} : BDStep e b d → BDStep e (.pi a b) (.pi a d)
  | lamDomain {a c : Term} (b : Term) : BDStep e a c → BDStep e (.lam a b) (.lam c b)
  | lamBody (a : Term) {b d : Term} : BDStep e b d → BDStep e (.lam a b) (.lam a d)

abbrev BDReduces (e : Env) := Steps (BDStep e)

def BDJoin (e : Env) (a b : Term) : Prop :=
  ∃ c, BDReduces e a c ∧ BDReduces e b c

theorem bd_step_par (e : Env) (a b : Term) (h : BDStep e a b) : Par e a b := by
  induction h with
  | beta a b x => exact Par.beta (par_refl e a) (par_refl e b) (par_refl e x)
  | delta n d hl => exact Par.delta n d hl
  | appFun x h ih => exact Par.app ih (par_refl e x)
  | appArg f h ih => exact Par.app (par_refl e f) ih
  | piDomain b h ih => exact Par.pi ih (par_refl e b)
  | piBody a h ih => exact Par.pi (par_refl e a) ih
  | lamDomain b h ih => exact Par.lam ih (par_refl e b)
  | lamBody a h ih => exact Par.lam (par_refl e a) ih

theorem bd_app_fun (e : Env) (x y k : Term) (h : BDReduces e x y) :
    BDReduces e (.app x k) (.app y k) :=
  steps_map (BDStep e) (BDStep e) (fun t => Term.app t k)
    (fun a b hs => steps_single (BDStep e) _ _ (BDStep.appFun k hs)) x y h

theorem bd_app_arg (e : Env) (x y k : Term) (h : BDReduces e x y) :
    BDReduces e (.app k x) (.app k y) :=
  steps_map (BDStep e) (BDStep e) (fun t => Term.app k t)
    (fun a b hs => steps_single (BDStep e) _ _ (BDStep.appArg k hs)) x y h

theorem bd_pi_domain (e : Env) (x y k : Term) (h : BDReduces e x y) :
    BDReduces e (.pi x k) (.pi y k) :=
  steps_map (BDStep e) (BDStep e) (fun t => Term.pi t k)
    (fun a b hs => steps_single (BDStep e) _ _ (BDStep.piDomain k hs)) x y h

theorem bd_pi_body (e : Env) (x y k : Term) (h : BDReduces e x y) :
    BDReduces e (.pi k x) (.pi k y) :=
  steps_map (BDStep e) (BDStep e) (fun t => Term.pi k t)
    (fun a b hs => steps_single (BDStep e) _ _ (BDStep.piBody k hs)) x y h

theorem bd_lam_domain (e : Env) (x y k : Term) (h : BDReduces e x y) :
    BDReduces e (.lam x k) (.lam y k) :=
  steps_map (BDStep e) (BDStep e) (fun t => Term.lam t k)
    (fun a b hs => steps_single (BDStep e) _ _ (BDStep.lamDomain k hs)) x y h

theorem bd_lam_body (e : Env) (x y k : Term) (h : BDReduces e x y) :
    BDReduces e (.lam k x) (.lam k y) :=
  steps_map (BDStep e) (BDStep e) (fun t => Term.lam k t)
    (fun a b hs => steps_single (BDStep e) _ _ (BDStep.lamBody k hs)) x y h

theorem par_bd_reduces (e : Env) (a b : Term) (h : Par e a b) : BDReduces e a b := by
  induction h with
  | sort u => exact Steps.refl _
  | var i => exact Steps.refl _
  | cn c => exact Steps.refl _
  | @pi a b c d h1 h2 ih1 ih2 =>
    exact steps_trans (BDStep e) _ _ _ (bd_pi_domain e a c b ih1) (bd_pi_body e b d c ih2)
  | @lam a b c d h1 h2 ih1 ih2 =>
    exact steps_trans (BDStep e) _ _ _ (bd_lam_domain e a c b ih1) (bd_lam_body e b d c ih2)
  | @app f x g y h1 h2 ih1 ih2 =>
    exact steps_trans (BDStep e) _ _ _ (bd_app_fun e f g x ih1) (bd_app_arg e x y g ih2)
  | @beta a b x a' b' x' h1 h2 h3 ih1 ih2 ih3 =>
    have hl := steps_trans (BDStep e) _ _ _ (bd_lam_domain e a a' b ih1) (bd_lam_body e b b' a' ih2)
    have ha := steps_trans (BDStep e) _ _ _ (bd_app_fun e (.lam a b) (.lam a' b') x hl) (bd_app_arg e x x' (.lam a' b') ih3)
    exact Steps.tail ha (BDStep.beta a' b' x')
  | delta n d hl => exact steps_single (BDStep e) _ _ (BDStep.delta n d hl)

theorem bd_to_parallel_chain (e : Env) (a b : Term) (h : BDReduces e a b) : Steps (Par e) a b :=
  steps_map (BDStep e) (Par e) (fun t => t)
    (fun x y hs => steps_single (Par e) x y (bd_step_par e x y hs)) a b h

theorem parallel_to_bd_chain (e : Env) (a b : Term) (h : Steps (Par e) a b) : BDReduces e a b :=
  steps_map (Par e) (BDStep e) (fun t => t) (par_bd_reduces e) a b h

theorem bd_parallel_iff (e : Env) (a b : Term) : BDReduces e a b ↔ Steps (Par e) a b :=
  ⟨bd_to_parallel_chain e a b,parallel_to_bd_chain e a b⟩

theorem bd_confluent (e : Env) (hc : ClosedValues e) (x y z : Term)
    (hy : BDReduces e x y) (hz : BDReduces e x z) : BDJoin e y z := by
  obtain ⟨w,h1,h2⟩ := steps_diamond (Par e) (par_diamond e hc) x z
    (bd_to_parallel_chain e x z hz) y (bd_to_parallel_chain e x y hy)
  exact ⟨w,parallel_to_bd_chain e y w h1,parallel_to_bd_chain e z w h2⟩

theorem checked_bd_confluent (e : Env) (he : CheckedEnv e) (x y z : Term)
    (hy : BDReduces e x y) (hz : BDReduces e x z) : BDJoin e y z :=
  bd_confluent e (checked_closed_values e he) x y z hy hz

theorem bd_step_raw (e : Env) (a b : Term) (h : BDStep e a b) : RawStep e a b := by
  induction h with
  | beta a b x => exact RawStep.beta a b x
  | delta n d hl => exact RawStep.delta n d hl
  | appFun x h ih => exact RawStep.appFun x ih
  | appArg f h ih => exact RawStep.appArg f ih
  | piDomain b h ih => exact RawStep.piDomain b ih
  | piBody a h ih => exact RawStep.piBody a ih
  | lamDomain b h ih => exact RawStep.lamDomain b ih
  | lamBody a h ih => exact RawStep.lamBody a ih

theorem bd_reduces_raw (e : Env) (a b : Term) (h : BDReduces e a b) : Reduces e a b := by
  change Steps (BDStep e) a b at h
  induction h with
  | refl => exact Rigidity086.Reduces.refl _
  | tail =>
    apply Rigidity086.Reduces.trans
    · assumption
    · apply Rigidity086.Reduces.single
      apply bd_step_raw
      assumption

theorem bd_join_raw (e : Env) (a b : Term) (h : BDJoin e a b) : Join e a b := by
  obtain ⟨c,ha,hb⟩ := h
  exact ⟨c,bd_reduces_raw e _ _ ha,bd_reduces_raw e _ _ hb⟩

-- Equivalence closure of the exact beta-delta step relation.
inductive BDConv (e : Env) : Term → Term → Prop where
  | refl (t : Term) : BDConv e t t
  | step {a b : Term} : BDStep e a b → BDConv e a b
  | symm {a b : Term} : BDConv e a b → BDConv e b a
  | trans {a b c : Term} : BDConv e a b → BDConv e b c → BDConv e a c

theorem bd_reduces_conv (e : Env) (a b : Term) (h : BDReduces e a b) : BDConv e a b := by
  change Steps (BDStep e) a b at h
  induction h with
  | refl => exact BDConv.refl _
  | tail =>
    apply BDConv.trans
    · assumption
    · apply BDConv.step
      assumption

theorem bd_join_conv (e : Env) (a b : Term) (h : BDJoin e a b) : BDConv e a b := by
  obtain ⟨c,ha,hb⟩ := h
  exact BDConv.trans (bd_reduces_conv e a c ha) (BDConv.symm (bd_reduces_conv e b c hb))

theorem bd_conv_join (e : Env) (hc : ClosedValues e) (a b : Term) (h : BDConv e a b) : BDJoin e a b := by
  induction h with
  | refl t => exact ⟨t,Steps.refl t,Steps.refl t⟩
  | step hs => exact ⟨_,steps_single (BDStep e) _ _ hs,Steps.refl _⟩
  | symm h ih =>
    obtain ⟨c,ha,hb⟩ := ih
    exact ⟨c,hb,ha⟩
  | trans h1 h2 ih1 ih2 =>
    obtain ⟨p,hap,hbp⟩ := ih1
    obtain ⟨q,hbq,hcq⟩ := ih2
    obtain ⟨w,hpw,hqw⟩ := bd_confluent e hc _ _ _ hbp hbq
    exact ⟨w,steps_trans (BDStep e) _ _ _ hap hpw,steps_trans (BDStep e) _ _ _ hcq hqw⟩

theorem bd_church_rosser (e : Env) (hc : ClosedValues e) (a b : Term) :
    BDConv e a b ↔ BDJoin e a b :=
  ⟨bd_conv_join e hc a b,bd_join_conv e a b⟩

theorem bd_conv_full (e : Env) (a b : Term) (h : BDConv e a b) : Conv e a b := by
  induction h with
  | refl t => exact Conv.refl t
  | step hs => exact raw_step_conversion e _ _ (bd_step_raw e _ _ hs)
  | symm h ih => exact Conv.symm ih
  | trans h1 h2 ih1 ih2 => exact Conv.trans ih1 ih2

theorem bd_pi_rigidity (e : Env) (hc : ClosedValues e) (a b c d : Term)
    (h : BDConv e (.pi a b) (.pi c d)) : Conv e a c ∧ Conv e b d :=
  join_pi_conversion e a b c d (bd_join_raw e _ _ (bd_conv_join e hc _ _ h))

theorem bd_sort_rigidity (e : Env) (hc : ClosedValues e) (u v : Nat)
    (h : BDConv e (.sort u) (.sort v)) : u = v :=
  join_sort_rigid e u v (bd_join_raw e _ _ (bd_conv_join e hc _ _ h))

theorem bd_pi_sort_disjoint (e : Env) (hc : ClosedValues e) (a b : Term) (u : Nat) :
    ¬ BDConv e (.pi a b) (.sort u) := by
  intro h
  exact join_pi_sort_disjoint e a b u (bd_join_raw e _ _ (bd_conv_join e hc _ _ h))

-- The unchecked open delta counterexample also works without iota.
theorem unchecked_bd_collapse (t : Term) : BDConv invalidEnv (.cn (.user "bad")) t := by
  have hl : lookup "bad" invalidEnv = some invalidDecl := by decide
  have h1 : BDConv invalidEnv (.app (.lam natT (.cn (.user "bad"))) t) (.cn (.user "bad")) :=
    BDConv.step (BDStep.beta natT (.cn (.user "bad")) t)
  have h2 : BDConv invalidEnv (.app (.lam natT (.cn (.user "bad"))) t) (.app (.lam natT (.var 0)) t) :=
    BDConv.step (BDStep.appFun t (BDStep.lamBody natT (BDStep.delta "bad" invalidDecl hl)))
  have h3 : BDConv invalidEnv (.app (.lam natT (.var 0)) t) t := by
    simpa [subst,lift_zero] using (BDConv.step (BDStep.beta (e := invalidEnv) natT (.var 0) t))
  exact BDConv.trans (BDConv.symm h1) (BDConv.trans h2 h3)

theorem unchecked_not_closed_values : ¬ ClosedValues invalidEnv := by
  intro h
  have hl : lookup "bad" invalidEnv = some invalidDecl := by decide
  have hs := h "bad" invalidDecl hl
  simp [invalidDecl,Scoped] at hs

theorem unchecked_bd_sort_collision : BDConv invalidEnv (.sort 0) (.sort 1) :=
  BDConv.trans (BDConv.symm (unchecked_bd_collapse (.sort 0))) (unchecked_bd_collapse (.sort 1))

-- Direct counterexample to unrestricted diamond, using the same source.
theorem unchecked_bd_not_confluent :
    ¬ (∀ x y z, BDReduces invalidEnv x y → BDReduces invalidEnv x z → BDJoin invalidEnv y z) := by
  intro hc
  have hl : lookup "bad" invalidEnv = some invalidDecl := by decide
  let t := Term.app (.lam natT (.cn (.user "bad"))) (.sort 0)
  have h1 : BDReduces invalidEnv t (.cn (.user "bad")) :=
    steps_single (BDStep invalidEnv) _ _ (BDStep.beta natT (.cn (.user "bad")) (.sort 0))
  have h2 : BDReduces invalidEnv t (.sort 0) := by
    have h : BDReduces invalidEnv t (.app (.lam natT (.var 0)) (.sort 0)) :=
      steps_single (BDStep invalidEnv) _ _ (BDStep.appFun (.sort 0) (BDStep.lamBody natT (BDStep.delta "bad" invalidDecl hl)))
    exact Steps.tail h (BDStep.beta natT (.var 0) (.sort 0))
  have h3 : BDReduces invalidEnv (.cn (.user "bad")) (.var 0) :=
    steps_single (BDStep invalidEnv) _ _ (BDStep.delta "bad" invalidDecl hl)
  obtain ⟨w,h4,h5⟩ := hc t (.var 0) (.sort 0) (steps_trans (BDStep invalidEnv) _ _ _ h1 h3) h2
  have hv : RawNormal invalidEnv (.var 0) := by
    have aux : ∀ x y, RawStep invalidEnv x y → x ≠ .var 0 := by
      intro x y h
      cases h <;> simp [recApp]
    intro y h
    exact aux _ _ h rfl
  have eq1 := reduces_normal_identity invalidEnv _ _ (bd_reduces_raw invalidEnv _ _ h4) hv
  have eq2 := reduces_normal_identity invalidEnv _ _ (bd_reduces_raw invalidEnv _ _ h5) (sort_normal invalidEnv 0)
  have eq : Term.var 0 = .sort 0 := eq1.trans eq2.symm
  cases eq

-- Internal injectivity in the restricted conversion, not just full Conv.
theorem bd_step_pi_projection (e : Env) (x y : Term) (h : BDStep e x y) :
    ∀ a b, x = .pi a b → ∃ c d, y = .pi c d ∧ BDReduces e a c ∧ BDReduces e b d := by
  cases h with
  | beta => intro a b hx; cases hx
  | delta => intro a b hx; cases hx
  | appFun => intro a b hx; cases hx
  | appArg => intro a b hx; cases hx
  | lamDomain => intro a b hx; cases hx
  | lamBody => intro a b hx; cases hx
  | piDomain =>
    intro a b hx
    cases hx
    exact ⟨_,_,rfl,steps_single (BDStep e) _ _ (by assumption),Steps.refl _⟩
  | piBody =>
    intro a b hx
    cases hx
    exact ⟨_,_,rfl,Steps.refl _,steps_single (BDStep e) _ _ (by assumption)⟩

theorem bd_reduces_pi_projection (e : Env) (x y : Term) (h : BDReduces e x y) :
    ∀ a b, x = .pi a b → ∃ c d, y = .pi c d ∧ BDReduces e a c ∧ BDReduces e b d := by
  induction h with
  | refl t =>
    intro a b hx
    exact ⟨a,b,hx,Steps.refl _,Steps.refl _⟩
  | tail h1 h2 ih =>
    intro a b hx
    obtain ⟨c,d,hy,ha,hb⟩ := ih a b hx
    obtain ⟨p,q,hz,hc,hd⟩ := bd_step_pi_projection e _ _ h2 c d hy
    exact ⟨p,q,hz,steps_trans (BDStep e) _ _ _ ha hc,steps_trans (BDStep e) _ _ _ hb hd⟩

theorem bd_join_pi_injective (e : Env) (a b c d : Term)
    (h : BDJoin e (.pi a b) (.pi c d)) : BDJoin e a c ∧ BDJoin e b d := by
  obtain ⟨z,h1,h2⟩ := h
  obtain ⟨p,q,hp,ha,hb⟩ := bd_reduces_pi_projection e _ _ h1 a b rfl
  obtain ⟨r,s,hr,hc,hd⟩ := bd_reduces_pi_projection e _ _ h2 c d rfl
  have eq : Term.pi p q = Term.pi r s := hp.symm.trans hr
  injection eq with hpr hqs
  subst r
  subst s
  exact ⟨⟨p,ha,hc⟩,⟨q,hb,hd⟩⟩

theorem bd_pi_injective (e : Env) (hc : ClosedValues e) (a b c d : Term)
    (h : BDConv e (.pi a b) (.pi c d)) : BDConv e a c ∧ BDConv e b d := by
  obtain ⟨h1,h2⟩ := bd_join_pi_injective e a b c d (bd_conv_join e hc _ _ h)
  exact ⟨bd_join_conv e _ _ h1,bd_join_conv e _ _ h2⟩

#print axioms checked_closed_values
#print axioms par_refl
#print axioms par_ren
#print axioms par_up_sub
#print axioms par_psub
#print axioms par_subst0
#print axioms par_cn_develop
#print axioms par_lam_inv
#print axioms par_lam_parts
#print axioms par_app_develop
#print axioms par_triangle
#print axioms par_complete
#print axioms par_diamond
#print axioms steps_single
#print axioms steps_trans
#print axioms steps_map
#print axioms strip
#print axioms steps_diamond
#print axioms bd_step_par
#print axioms bd_app_fun
#print axioms bd_app_arg
#print axioms bd_pi_domain
#print axioms bd_pi_body
#print axioms bd_lam_domain
#print axioms bd_lam_body
#print axioms par_bd_reduces
#print axioms bd_to_parallel_chain
#print axioms parallel_to_bd_chain
#print axioms bd_parallel_iff
#print axioms bd_confluent
#print axioms checked_bd_confluent
#print axioms bd_step_raw
#print axioms bd_reduces_raw
#print axioms bd_join_raw
#print axioms bd_reduces_conv
#print axioms bd_join_conv
#print axioms bd_conv_join
#print axioms bd_church_rosser
#print axioms bd_conv_full
#print axioms bd_pi_rigidity
#print axioms bd_sort_rigidity
#print axioms bd_pi_sort_disjoint
#print axioms unchecked_bd_collapse
#print axioms unchecked_not_closed_values
#print axioms unchecked_bd_sort_collision
#print axioms unchecked_bd_not_confluent
#print axioms bd_step_pi_projection
#print axioms bd_reduces_pi_projection
#print axioms bd_join_pi_injective
#print axioms bd_pi_injective
end SeedLeanFormal.Parallel087
#eval IO.println "SEEDLEAN087_PARALLEL_SPEC_COMPLETE"
