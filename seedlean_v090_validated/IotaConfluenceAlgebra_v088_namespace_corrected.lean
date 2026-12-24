/-! Full raw beta-delta-iota parallel reduction. Closed global values are essential.
Candidate proof layer; no changes to the frozen syntax or kernel. -/
namespace SeedLeanFormal.Iota088
open SeedLeanFormal Dependent080 Context081 Naturality082 Binder083 Reduction084 Inversion085 Rigidity086
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

inductive IPar (e : Env) : Term → Term → Prop where
  | sort (u : Nat) : IPar e (.sort u) (.sort u)
  | var (i : Nat) : IPar e (.var i) (.var i)
  | cn (c : Constant) : IPar e (.cn c) (.cn c)
  | pi {a b c d : Term} : IPar e a c → IPar e b d → IPar e (.pi a b) (.pi c d)
  | lam {a b c d : Term} : IPar e a c → IPar e b d → IPar e (.lam a b) (.lam c d)
  | app {f x g y : Term} : IPar e f g → IPar e x y → IPar e (.app f x) (.app g y)
  | beta {a b x a' b' x' : Term} : IPar e a a' → IPar e b b' → IPar e x x' →
      IPar e (.app (.lam a b) x) (subst x' 0 b')
  | iotaZero {u : Nat} {p z s p' z' s' : Term} :
      IPar e p p' → IPar e z z' → IPar e s s' →
      IPar e (.app (.app (.app (.app (.cn (.natRec u)) p) z) s) (.cn .zero)) z'
  | iotaSucc {u : Nat} {p z s n p' z' s' n' : Term} :
      IPar e p p' → IPar e z z' → IPar e s s' → IPar e n n' →
      IPar e (.app (.app (.app (.app (.cn (.natRec u)) p) z) s) (.app (.cn .succ) n)) (.app (.app s' n') (recApp u p' z' s' n'))
  | delta (n : String) (d : Decl) : lookup n e = some d → IPar e (.cn (.user n)) d.value

theorem par_refl (e : Env) (t : Term) : IPar e t t := by
  induction t with
  | sort u => exact IPar.sort u
  | var i => exact IPar.var i
  | cn c => exact IPar.cn c
  | pi a b ia ib => exact IPar.pi ia ib
  | lam a b ia ib => exact IPar.lam ia ib
  | app f x hf hx => exact IPar.app hf hx

theorem par_ren (e : Env) (a b : Term) (hc : _root_.SeedLeanFormal.Parallel087.ClosedValues e) (h : IPar e a b) :
    ∀ r, IPar e (ren r a) (ren r b) := by
  induction h with
  | sort u => intro r; exact IPar.sort u
  | var i => intro r; exact IPar.var (r i)
  | cn c => intro r; exact IPar.cn c
  | pi h1 h2 ih1 ih2 => intro r; exact IPar.pi (ih1 r) (ih2 (upRen r))
  | lam h1 h2 ih1 ih2 => intro r; exact IPar.lam (ih1 r) (ih2 (upRen r))
  | app h1 h2 ih1 ih2 => intro r; exact IPar.app (ih1 r) (ih2 r)
  | beta h1 h2 h3 ih1 ih2 ih3 =>
    intro r
    simp only [ren, ren_subst0]
    exact IPar.beta (ih1 r) (ih2 (upRen r)) (ih3 r)
  | @iotaZero u p z k p' z' k' hp hz hs ip iz ik =>
    intro r
    simp only [recApp,recT,zeroT,ren]
    simpa only [recApp,recT,zeroT,ren] using IPar.iotaZero (u := u) (ip r) (iz r) (ik r)
  | @iotaSucc u p z k n p' z' k' n' hp hz hs hn ip iz ik inn =>
    intro r
    simp only [recApp,recT,succT,ren]
    simpa only [recApp,recT,succT,ren] using IPar.iotaSucc (u := u) (ip r) (iz r) (ik r) (inn r)
  | delta n d hl =>
    intro r
    change IPar e (.cn (.user n)) (ren r d.value)
    rw [ren_closed d.value r (hc n d hl)]
    exact IPar.delta n d hl

theorem par_up_sub (e : Env) (hc : _root_.SeedLeanFormal.Parallel087.ClosedValues e) (s q : Nat → Term)
    (h : ∀ i, IPar e (s i) (q i)) : ∀ i, IPar e (upSub s i) (upSub q i) := by
  intro i
  cases i with
  | zero => exact IPar.var 0
  | succ i => exact par_ren e _ _ hc (h i) Nat.succ

theorem par_psub (e : Env) (a b : Term) (hc : _root_.SeedLeanFormal.Parallel087.ClosedValues e) (h : IPar e a b) :
    ∀ s q, (∀ i, IPar e (s i) (q i)) → IPar e (psub s a) (psub q b) := by
  induction h with
  | sort u => intro s q hs; exact IPar.sort u
  | var i => intro s q hs; exact hs i
  | cn c => intro s q hs; exact IPar.cn c
  | pi h1 h2 ih1 ih2 =>
    intro s q hs
    exact IPar.pi (ih1 s q hs) (ih2 (upSub s) (upSub q) (par_up_sub e hc s q hs))
  | lam h1 h2 ih1 ih2 =>
    intro s q hs
    exact IPar.lam (ih1 s q hs) (ih2 (upSub s) (upSub q) (par_up_sub e hc s q hs))
  | app h1 h2 ih1 ih2 =>
    intro s q hs
    exact IPar.app (ih1 s q hs) (ih2 s q hs)
  | beta h1 h2 h3 ih1 ih2 ih3 =>
    intro s q hs
    simp only [psub, psub_subst0]
    exact IPar.beta (ih1 s q hs) (ih2 (upSub s) (upSub q) (par_up_sub e hc s q hs)) (ih3 s q hs)
  | @iotaZero u p z k p' z' k' hp hz hs ip iz ik =>
    intro s q h
    simp only [recApp,recT,zeroT,psub]
    simpa only [recApp,recT,zeroT,psub] using IPar.iotaZero (u := u) (ip s q h) (iz s q h) (ik s q h)
  | @iotaSucc u p z k n p' z' k' n' hp hz hs hn ip iz ik inn =>
    intro s q h
    simp only [recApp,recT,succT,psub]
    simpa only [recApp,recT,succT,psub] using IPar.iotaSucc (u := u) (ip s q h) (iz s q h) (ik s q h) (inn s q h)
  | delta n d hl =>
    intro s q hs
    change IPar e (.cn (.user n)) (psub q d.value)
    rw [psub_closed d.value q (hc n d hl)]
    exact IPar.delta n d hl

theorem par_subst0 (e : Env) (hc : _root_.SeedLeanFormal.Parallel087.ClosedValues e) (b c x y : Term)
    (hb : IPar e b c) (hx : IPar e x y) : IPar e (subst x 0 b) (subst y 0 c) := by
  have hs : ∀ i, IPar e (headImage x i) (headImage y i) := by
    intro i
    cases i with
    | zero => exact hx
    | succ i => exact IPar.var i
  simpa only [psub_head] using par_psub e b c hc hb (headImage x) (headImage y) hs

-- The relational complete development avoids a new executable kernel.
-- Its generic application rule is allowed only if the ORIGINAL source
-- is neither beta nor fully applied primitive iota.
def recHead (u : Nat) (p z s : Term) : Term :=
  .app (.app (.app (recT u) p) z) s

def Root (f x : Term) : Prop :=
  (∃ a b, f = .lam a b) ∨
  (∃ u p z s, f = recHead u p z s ∧
    (x = zeroT ∨ ∃ n, x = .app succT n))

inductive Dev (e : Env) : Term → Term → Prop where
  | sort (u : Nat) : Dev e (.sort u) (.sort u)
  | var (i : Nat) : Dev e (.var i) (.var i)
  | cn (c : Constant) : (∀ n, c = .user n → lookup n e = none) → Dev e (.cn c) (.cn c)
  | delta (n : String) (d : Decl) : lookup n e = some d → Dev e (.cn (.user n)) d.value
  | pi {a b c d : Term} : Dev e a c → Dev e b d → Dev e (.pi a b) (.pi c d)
  | lam {a b c d : Term} : Dev e a c → Dev e b d → Dev e (.lam a b) (.lam c d)
  | app {f x g y : Term} : ¬ Root f x → Dev e f g → Dev e x y → Dev e (.app f x) (.app g y)
  | beta {a b x a' b' x' : Term} : Dev e a a' → Dev e b b' → Dev e x x' →
      Dev e (.app (.lam a b) x) (subst x' 0 b')
  | iotaZero {u : Nat} {p z s p' z' s' : Term} :
      Dev e p p' → Dev e z z' → Dev e s s' → Dev e (.app (.app (.app (.app (.cn (.natRec u)) p) z) s) (.cn .zero)) z'
  | iotaSucc {u : Nat} {p z s n p' z' s' n' : Term} :
      Dev e p p' → Dev e z z' → Dev e s s' → Dev e n n' →
      Dev e (.app (.app (.app (.app (.cn (.natRec u)) p) z) s) (.app (.cn .succ) n)) (.app (.app s' n') (recApp u p' z' s' n'))

theorem par_lam_inv (e : Env) (a b t : Term) (h : IPar e (.lam a b) t) :
    ∃ c d, t = .lam c d ∧ IPar e a c ∧ IPar e b d := by
  cases h with
  | lam ha hb => exact ⟨_,_,rfl,ha,hb⟩

theorem dev_lam_inv (e : Env) (a b t : Term) (h : Dev e (.lam a b) t) :
    ∃ c d, t = .lam c d ∧ Dev e a c ∧ Dev e b d := by
  cases h with
  | lam ha hb => exact ⟨_,_,rfl,ha,hb⟩

theorem par_zero_inv (e : Env) (t : Term) (h : IPar e zeroT t) : t = zeroT := by
  change IPar e (.cn .zero) t at h
  cases h
  rfl

theorem dev_zero_inv (e : Env) (t : Term) (h : Dev e zeroT t) : t = zeroT := by
  change Dev e (.cn .zero) t at h
  cases h
  rfl

theorem par_succ_inv (e : Env) (n t : Term) (h : IPar e (.app succT n) t) :
    ∃ k, t = .app succT k ∧ IPar e n k := by
  change IPar e (.app (.cn .succ) n) t at h
  cases h with
  | app hf hx =>
    cases hf
    exact ⟨_,rfl,hx⟩

theorem dev_succ_inv (e : Env) (n t : Term) (h : Dev e (.app succT n) t) :
    ∃ k, t = .app succT k ∧ Dev e n k := by
  change Dev e (.app (.cn .succ) n) t at h
  cases h with
  | app hn hf hx =>
    cases hf
    exact ⟨_,rfl,hx⟩

theorem par_rec_head_inv (e : Env) (u : Nat) (p z s t : Term)
    (h : IPar e (recHead u p z s) t) :
    ∃ p' z' s', t = recHead u p' z' s' ∧ IPar e p p' ∧ IPar e z z' ∧ IPar e s s' := by
  change IPar e (.app (.app (.app (.cn (.natRec u)) p) z) s) t at h
  cases h with
  | app hf hs =>
    cases hf with
    | app hg hz =>
      cases hg with
      | app hh hp =>
        cases hh
        exact ⟨_,_,_,rfl,hp,hz,hs⟩

theorem dev_rec_head_inv (e : Env) (u : Nat) (p z s t : Term)
    (h : Dev e (recHead u p z s) t) :
    ∃ p' z' s', t = recHead u p' z' s' ∧ Dev e p p' ∧ Dev e z z' ∧ Dev e s s' := by
  change Dev e (.app (.app (.app (.cn (.natRec u)) p) z) s) t at h
  cases h with
  | app h1 hf hs =>
    cases hf with
    | app h2 hg hz =>
      cases hg with
      | app h3 hh hp =>
        cases hh
        exact ⟨_,_,_,rfl,hp,hz,hs⟩

theorem dev_exists (e : Env) (t : Term) : ∃ d, Dev e t d := by
  classical
  induction t with
  | sort u => exact ⟨_,Dev.sort u⟩
  | var i => exact ⟨_,Dev.var i⟩
  | cn c =>
    cases c with
    | nat => exact ⟨_, Dev.cn .nat (by intro n h; cases h)⟩
    | zero => exact ⟨_, Dev.cn .zero (by intro n h; cases h)⟩
    | succ => exact ⟨_, Dev.cn .succ (by intro n h; cases h)⟩
    | natRec u => exact ⟨_, Dev.cn (.natRec u) (by intro n h; cases h)⟩
    | user n =>
      cases hl : lookup n e with
      | none =>
        exact ⟨_,Dev.cn (.user n) (by intro k h; cases h; exact hl)⟩
      | some d => exact ⟨_,Dev.delta n d hl⟩
  | pi a b ia ib =>
    obtain ⟨c,hc⟩ := ia
    obtain ⟨d,hd⟩ := ib
    exact ⟨_,Dev.pi hc hd⟩
  | lam a b ia ib =>
    obtain ⟨c,hc⟩ := ia
    obtain ⟨d,hd⟩ := ib
    exact ⟨_,Dev.lam hc hd⟩
  | app f x hf hx =>
    obtain ⟨g,hg⟩ := hf
    obtain ⟨y,hy⟩ := hx
    by_cases hr : Root f x
    · rcases hr with ⟨a,b,eq⟩ | ⟨u,p,z,s,eq,hxroot⟩
      · subst f
        obtain ⟨c,d,_,hc,hd⟩ := dev_lam_inv e a b g hg
        exact ⟨_,Dev.beta hc hd hy⟩
      · subst f
        obtain ⟨p',z',s',_,hp,hz,hs⟩ := dev_rec_head_inv e u p z s g hg
        rcases hxroot with eq | ⟨n,eq⟩
        · subst x
          exact ⟨_,Dev.iotaZero (u := u) hp hz hs⟩
        · subst x
          obtain ⟨n',_,hn⟩ := dev_succ_inv e n y hy
          exact ⟨_,Dev.iotaSucc (u := u) hp hz hs hn⟩
    · exact ⟨_,Dev.app hr hg hy⟩

-- Each development is itself one parallel step.
theorem dev_par (e : Env) (a b : Term) (h : Dev e a b) : IPar e a b := by
  induction h with
  | sort u => exact IPar.sort u
  | var i => exact IPar.var i
  | cn c hn => exact IPar.cn c
  | delta n d hl => exact IPar.delta n d hl
  | pi h1 h2 ih1 ih2 => exact IPar.pi ih1 ih2
  | lam h1 h2 ih1 ih2 => exact IPar.lam ih1 ih2
  | app hn hf hx ihf ihx => exact IPar.app ihf ihx
  | beta h1 h2 h3 ih1 ih2 ih3 => exact IPar.beta ih1 ih2 ih3
  | iotaZero hp hz hs ip iz ik => exact IPar.iotaZero ip iz ik
  | iotaSucc hp hz hs hn ip iz ik inn => exact IPar.iotaSucc ip iz ik inn

-- Triangle by induction on complete development. Primitive-head inversion
-- excludes iota at every proper prefix and constructor-head reduction.
theorem dev_triangle (e : Env) (hc : _root_.SeedLeanFormal.Parallel087.ClosedValues e) (a d : Term) (h : Dev e a d) :
    ∀ b, IPar e a b → IPar e b d := by
  induction h with
  | sort u =>
    intro b h
    cases h
    exact IPar.sort u
  | var i =>
    intro b h
    cases h
    exact IPar.var i
  | cn c hn =>
    intro b h
    cases h with
    | cn => exact IPar.cn _
    | delta => exfalso; have hh := hn _ rfl; simp_all
  | delta n d hl =>
    intro b h
    cases h with
    | cn => exact IPar.delta n d hl
    | delta =>
      rename_i d' hl'
      have eq := Option.some.inj (hl.symm.trans hl')
      subst d'
      exact par_refl e d.value
  | pi h1 h2 ih1 ih2 =>
    intro b h
    cases h with
    | pi ha hb => exact IPar.pi (ih1 _ ha) (ih2 _ hb)
  | lam h1 h2 ih1 ih2 =>
    intro b h
    cases h with
    | lam ha hb => exact IPar.lam (ih1 _ ha) (ih2 _ hb)
  | app hn hf hx ihf ihx =>
    intro b h
    cases h with
    | app ha hb => exact IPar.app (ihf _ ha) (ihx _ hb)
    | beta => exact False.elim (hn (Or.inl ⟨_,_,rfl⟩))
    | iotaZero => exact False.elim (hn (Or.inr ⟨_,_,_,_,rfl,Or.inl rfl⟩))
    | iotaSucc => exact False.elim (hn (Or.inr ⟨_,_,_,_,rfl,Or.inr ⟨_,rfl⟩⟩))
  | @beta a b x a' b' x' ha hb hx ia ib ix =>
    intro t h
    cases h with
    | app hf hy =>
      obtain ⟨c,d,eq,hc',hd'⟩ := par_lam_inv e a b _ hf
      rw [eq]
      exact IPar.beta (ia _ hc') (ib _ hd') (ix _ hy)
    | beta ha' hb' hx' => exact par_subst0 e hc _ _ _ _ (ib _ hb') (ix _ hx')
  | @iotaZero u p z s p' z' s' hp hz hs ip iz ik =>
    intro t h
    cases h with
    | app hf hx =>
      obtain ⟨q,w,k,eq,hq,hw,hk⟩ := par_rec_head_inv e u p z s _ hf
      have ex := par_zero_inv e _ hx
      rw [eq,ex]
      exact IPar.iotaZero (u := u) (ip _ hq) (iz _ hw) (ik _ hk)
    | iotaZero hp' hz' hs' => exact iz _ hz'
  | @iotaSucc u p z s n p' z' s' n' hp hz hs hn ip iz ik inn =>
    intro t h
    cases h with
    | app hf hx =>
      obtain ⟨q,w,k,eq,hq,hw,hk⟩ := par_rec_head_inv e u p z s _ hf
      obtain ⟨m,ex,hm⟩ := par_succ_inv e n _ hx
      rw [eq,ex]
      exact IPar.iotaSucc (u := u) (ip _ hq) (iz _ hw) (ik _ hk) (inn _ hm)
    | iotaSucc hp' hz' hs' hn' =>
      have hq := ip _ hp'
      have hw := iz _ hz'
      have hk := ik _ hs'
      have hm := inn _ hn'
      exact IPar.app (IPar.app hk hm)
        (IPar.app (IPar.app (IPar.app (IPar.app (IPar.cn (.natRec u)) hq) hw) hk) hm)

theorem par_diamond (e : Env) (hc : _root_.SeedLeanFormal.Parallel087.ClosedValues e) : _root_.SeedLeanFormal.Parallel087.Diamond (IPar e) := by
  intro a b c hb hc'
  obtain ⟨d,hd⟩ := dev_exists e a
  exact ⟨d,dev_triangle e hc a d hd b hb,dev_triangle e hc a d hd c hc'⟩

theorem raw_step_par (e : Env) (a b : Term) (h : RawStep e a b) : IPar e a b := by
  induction h with
  | beta a b x => exact IPar.beta (par_refl e a) (par_refl e b) (par_refl e x)
  | delta n d hl => exact IPar.delta n d hl
  | iotaZero u p z s => exact IPar.iotaZero (u := u) (par_refl e p) (par_refl e z) (par_refl e s)
  | iotaSucc u p z s n => exact IPar.iotaSucc (u := u) (par_refl e p) (par_refl e z) (par_refl e s) (par_refl e n)
  | appFun x h ih => exact IPar.app ih (par_refl e x)
  | appArg f h ih => exact IPar.app (par_refl e f) ih
  | lamBody a h ih => exact IPar.lam (par_refl e a) ih
  | piBody a h ih => exact IPar.pi (par_refl e a) ih
  | lamDomain b h ih => exact IPar.lam ih (par_refl e b)
  | piDomain b h ih => exact IPar.pi ih (par_refl e b)

theorem reduces_app (e : Env) (f x g y : Term)
    (hf : Reduces e f g) (hx : Reduces e x y) : Reduces e (.app f x) (.app g y) :=
  Reduces.trans (reduces_app_fun e f g x hf) (reduces_app_arg e x y g hx)

theorem reduces_rec (e : Env) (u : Nat) (p z s n p' z' s' n' : Term)
    (hp : Reduces e p p') (hz : Reduces e z z') (hs : Reduces e s s') (hn : Reduces e n n') :
    Reduces e (recApp u p z s n) (recApp u p' z' s' n') :=
  reduces_app e _ _ _ _ (reduces_app e _ _ _ _ (reduces_app e _ _ _ _
    (reduces_app e _ _ _ _ (Reduces.refl (recT u)) hp) hz) hs) hn

theorem par_raw_reduces (e : Env) (a b : Term) (h : IPar e a b) : Reduces e a b := by
  induction h with
  | sort u => exact Reduces.refl _
  | var i => exact Reduces.refl _
  | cn c => exact Reduces.refl _
  | @pi a b c d h1 h2 ih1 ih2 =>
    exact Reduces.trans (reduces_pi_domain e a c b ih1) (reduces_pi_body e b d c ih2)
  | @lam a b c d h1 h2 ih1 ih2 =>
    exact Reduces.trans (reduces_lam_domain e a c b ih1) (reduces_lam_body e b d c ih2)
  | app h1 h2 ih1 ih2 => exact reduces_app e _ _ _ _ ih1 ih2
  | @beta a b x a' b' x' h1 h2 h3 ih1 ih2 ih3 =>
    have hl := Reduces.trans (reduces_lam_domain e a a' b ih1) (reduces_lam_body e b b' a' ih2)
    exact Reduces.trans (reduces_app e _ _ _ _ hl ih3) (Reduces.single (RawStep.beta a' b' x'))
  | @iotaZero u p z s p' z' s' hp hz hs ip iz ik =>
    exact Reduces.trans (reduces_rec e u p z s zeroT p' z' s' zeroT ip iz ik (Reduces.refl zeroT))
      (Reduces.single (RawStep.iotaZero u p' z' s'))
  | @iotaSucc u p z s n p' z' s' n' hp hz hs hn ip iz ik inn =>
    exact Reduces.trans (reduces_rec e u p z s (.app succT n) p' z' s' (.app succT n')
      ip iz ik (reduces_app_arg e n n' succT inn)) (Reduces.single (RawStep.iotaSucc u p' z' s' n'))
  | delta n d hl => exact Reduces.single (RawStep.delta n d hl)

theorem raw_to_par_chain (e : Env) (a b : Term) (h : Reduces e a b) : _root_.SeedLeanFormal.Parallel087.Steps (IPar e) a b := by
  induction h with
  | refl t => exact _root_.SeedLeanFormal.Parallel087.Steps.refl _
  | single hs => exact _root_.SeedLeanFormal.Parallel087.steps_single (IPar e) _ _ (raw_step_par e _ _ hs)
  | trans h1 h2 ih1 ih2 => exact _root_.SeedLeanFormal.Parallel087.steps_trans (IPar e) _ _ _ ih1 ih2

theorem par_chain_to_raw (e : Env) (a b : Term) (h : _root_.SeedLeanFormal.Parallel087.Steps (IPar e) a b) : Reduces e a b := by
  induction h with
  | refl => exact Reduces.refl _
  | tail =>
    apply Reduces.trans
    · assumption
    · apply par_raw_reduces
      assumption

theorem raw_par_iff (e : Env) (a b : Term) :
    Reduces e a b ↔ _root_.SeedLeanFormal.Parallel087.Steps (IPar e) a b :=
  ⟨raw_to_par_chain e a b,par_chain_to_raw e a b⟩

theorem raw_confluent (e : Env) (hc : _root_.SeedLeanFormal.Parallel087.ClosedValues e) : Confluent e := by
  intro x y z hy hz
  obtain ⟨w,h1,h2⟩ := _root_.SeedLeanFormal.Parallel087.steps_diamond (IPar e) (par_diamond e hc) x z
    (raw_to_par_chain e x z hz) y (raw_to_par_chain e x y hy)
  exact ⟨w,par_chain_to_raw e _ _ h1,par_chain_to_raw e _ _ h2⟩

theorem checked_raw_confluent (e : Env) (he : CheckedEnv e) : Confluent e :=
  raw_confluent e (_root_.SeedLeanFormal.Parallel087.checked_closed_values e he)

theorem full_church_rosser (e : Env) (hc : _root_.SeedLeanFormal.Parallel087.ClosedValues e) (a b : Term) :
    Conv e a b ↔ Join e a b :=
  conversion_iff_join_if_confluent e a b (raw_confluent e hc)

theorem full_pi_injective (e : Env) (hc : _root_.SeedLeanFormal.Parallel087.ClosedValues e) : PiInjective e :=
  pi_injective_if_confluent e (raw_confluent e hc)

theorem full_sort_rigid (e : Env) (hc : _root_.SeedLeanFormal.Parallel087.ClosedValues e) : SortRigid e :=
  sort_rigid_if_confluent e (raw_confluent e hc)

theorem unchecked_raw_not_confluent : ¬ Confluent invalidEnv := by
  intro hc
  have hs := sort_rigid_if_confluent invalidEnv hc
  have eq := hs 0 1 (_root_.SeedLeanFormal.Parallel087.bd_conv_full invalidEnv _ _ _root_.SeedLeanFormal.Parallel087.unchecked_bd_sort_collision)
  cases eq

theorem checked_pi_injective (e : Env) (he : CheckedEnv e) : PiInjective e :=
  full_pi_injective e (_root_.SeedLeanFormal.Parallel087.checked_closed_values e he)

theorem checked_sort_rigid (e : Env) (he : CheckedEnv e) : SortRigid e :=
  full_sort_rigid e (_root_.SeedLeanFormal.Parallel087.checked_closed_values e he)

theorem checked_pi_sort_disjoint (e : Env) (he : CheckedEnv e) (a b : Term) (u : Nat) :
    ¬ Conv e (.pi a b) (.sort u) :=
  pi_sort_disjoint_if_confluent e (checked_raw_confluent e he) a b u

theorem checked_typing_unique (e : Env) (g : Ctx) (t a b : Term)
    (he : CheckedEnv e) (h : HasType e g t a) (ht : HasType e g t b) : Conv e a b :=
  typing_unique_if_rigid e g t a b he (checked_pi_injective e he) (checked_sort_rigid e he) h ht

theorem checked_root_beta_preservation (e : Env) (g : Ctx) (a b x t : Term)
    (he : CheckedEnv e) (hg : WellFormedCtx e g)
    (ht : HasType e g (.app (.lam a b) x) t) : HasType e g (subst x 0 b) t :=
  beta_subject_reduction_if_pi_injective e g a b x t he hg (checked_pi_injective e he) ht

#print axioms par_refl
#print axioms par_ren
#print axioms par_up_sub
#print axioms par_psub
#print axioms par_subst0
#print axioms par_lam_inv
#print axioms dev_lam_inv
#print axioms par_zero_inv
#print axioms dev_zero_inv
#print axioms par_succ_inv
#print axioms dev_succ_inv
#print axioms par_rec_head_inv
#print axioms dev_rec_head_inv
#print axioms dev_exists
#print axioms dev_par
#print axioms dev_triangle
#print axioms par_diamond
#print axioms raw_step_par
#print axioms reduces_app
#print axioms reduces_rec
#print axioms par_raw_reduces
#print axioms raw_to_par_chain
#print axioms par_chain_to_raw
#print axioms raw_par_iff
#print axioms raw_confluent
#print axioms checked_raw_confluent
#print axioms full_church_rosser
#print axioms full_pi_injective
#print axioms full_sort_rigid
#print axioms unchecked_raw_not_confluent
#print axioms checked_pi_injective
#print axioms checked_sort_rigid
#print axioms checked_pi_sort_disjoint
#print axioms checked_typing_unique
#print axioms checked_root_beta_preservation
end SeedLeanFormal.Iota088
#eval IO.println "SEEDLEAN088_IOTA_SPEC_COMPLETE"
