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
