/- EXIT.lean: a two-state potential mean field game with quadratic switching cost and terminal cost only,
in which the value differences of the N-player Nash system stay away from those of the minimiser of the
potential problem. Self-contained (Mathlib only). Main statements: `Exit.exit_main` (T = 3) and
`Exit.game_bound` (every T >= 1). -/
import Mathlib

set_option linter.all false
set_option maxHeartbeats 800000

namespace Exit

open Set Real Finset Filter MeasureTheory
open scoped Topology NNReal

/-! ## 1. The data: terminal cost and potential -/

/-- terminal cost of a player in state 0 when the share of the others in state 0 is y:
min(14, max(1/sqrt y - 2, 2/7)), and 14 at y = 0 (see `g_low`, `g_mid`, `g_high`) -/
noncomputable def g (y : ℝ) : ℝ := max (2/7) (1/sqrt (max y (1/256)) - 2)

/-- the potential: the primitive of the terminal cost -/
noncomputable def G (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, g y

/-! ## 2. The N-player game. A configuration says for each player whether it is in state 0 (true) or 1. -/

variable {N : ℕ}

def flip' (x : Fin N → Bool) (j : Fin N) : Fin N → Bool := Function.update x j (!x j)

/-- number of players other than i in state 0 -/
def oth (x : Fin N → Bool) (i : Fin N) : ℕ := ((univ.erase i).filter fun j => x j = true).card

/-- terminal cost: g(share of the others in 0) in state 0, nothing in state 1 -/
noncomputable def term (i : Fin N) (x : Fin N → Bool) : ℝ :=
  if x i then g ((oth x i : ℝ)/((N:ℝ)-1)) else 0

/-- the optimal switching rate of player i (quadratic switching cost) -/
noncomputable def rate (v : Fin N → (Fin N → Bool) → ℝ → ℝ) (i : Fin N) (x : Fin N → Bool) (t : ℝ) : ℝ :=
  max (v i x t - v i (flip' x i) t) 0

/-- the Nash system, t = time to go -/
structure NashSys (T : ℝ) (v : Fin N → (Fin N → Bool) → ℝ → ℝ) : Prop where
  eq : ∀ i x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (v i x)
    (-(rate v i x t)^2/2 + ∑ j ∈ univ.erase i, rate v j x t * (v i (flip' x j) t - v i x t)) (Icc 0 T) t
  init : ∀ i x, v i x 0 = term i x

/-! ## 3. The potential problem: x = share in state 0, al = rate 0 -> 1, be = rate 1 -> 0 -/

structure Adm (T x0 : ℝ) (x al be : ℝ → ℝ) : Prop where
  al_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ al t
  be_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ be t
  al_int : IntervalIntegrable al volume 0 T
  be_int : IntervalIntegrable be volume 0 T
  al_sq : IntervalIntegrable (fun t => (al t)^2) volume 0 T
  be_sq : IntervalIntegrable (fun t => (be t)^2) volume 0 T
  cont : ContinuousOn x (Icc 0 T)
  share : ∀ t ∈ Icc 0 T, 0 ≤ x t ∧ x t ≤ 1
  state : ∀ t ∈ Icc 0 T, x t = x0 + ∫ s in (0:ℝ)..t, ((1 - x s) * be s - x s * al s)

/-- running cost plus the potential at the end -/
noncomputable def potCost (T : ℝ) (x al be : ℝ → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..T, (x t * (al t)^2 + (1 - x t) * (be t)^2)/2) + G (x T)

def costs (T x0 : ℝ) : Set ℝ := {c | ∃ x al be : ℝ → ℝ, Adm T x0 x al be ∧ c = potCost T x al be}

/-- the value function of the potential problem -/
noncomputable def uval (T x0 : ℝ) : ℝ := sInf (costs T x0)

/-! ## 4. The closed formulas -/

/-- the solution of z' = -z^2/2 with z(0) = v -/
noncomputable def Zt (v t : ℝ) : ℝ := v/(1+v*t/2)
noncomputable def a (T : ℝ) : ℝ := 14/(1+7*T)
noncomputable def b (T : ℝ) : ℝ := (2/7)/(1+T/7)
/-- the point where the derivative of the value function jumps from a to b -/
noncomputable def X (T : ℝ) : ℝ := (1+7*T)*(7+T)/256
/-- the derivative of the value function (at the jump point the value b is taken) -/
noncomputable def ux (T x : ℝ) : ℝ := if x < X T then a T else b T
noncomputable def Lg (T : ℝ) : ℝ := log (a T / b T)
/-- the front of the finite game -/
noncomputable def Y (T : ℝ) : ℝ := (log 7 / Lg T)^2/4
noncomputable def Cst (T : ℝ) : ℝ := b T + (a T - b T) * log 7 * (7 + log 49) / (Lg T)^2

/-! ## 5. The terminal cost and the potential -/

lemma sqp (y : ℝ) : 0 < sqrt (max y (1/256)) := sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_right _ _))

lemma g_cont : Continuous g := by
  unfold g
  exact continuous_const.max ((continuous_const.div (continuous_sqrt.comp (continuous_id.max continuous_const))
    (fun y => (sqp y).ne')).sub continuous_const)

lemma g_anti : Antitone g := by
  intro x y h
  unfold g
  have m := sqrt_le_sqrt (max_le_max h (le_refl (1/256:ℝ)))
  exact max_le_max le_rfl (sub_le_sub_right (one_div_le_one_div_of_le (sqp x) m) _)

lemma g_ge (y : ℝ) : 2/7 ≤ g y := le_max_left _ _
lemma g_pos (y : ℝ) : 0 < g y := lt_of_lt_of_le (by norm_num) (g_ge y)

lemma sq256 : sqrt (1/256) = 1/16 := by
  rw [show (1/256:ℝ) = (1/16)^2 by norm_num, sqrt_sq (by norm_num)]
lemma sq49 : sqrt (49/256) = 7/16 := by
  rw [show (49/256:ℝ) = (7/16)^2 by norm_num, sqrt_sq (by norm_num)]

lemma g_low {y : ℝ} (h : y ≤ 1/256) : g y = 14 := by
  unfold g; rw [max_eq_right h, sq256]; norm_num

lemma g_mid {y : ℝ} (h1 : 1/256 ≤ y) (h2 : y ≤ 49/256) : g y = 1/sqrt y - 2 := by
  unfold g
  rw [max_eq_left h1]
  refine max_eq_right ?_
  have l := sqrt_le_sqrt h1
  have u := sqrt_le_sqrt h2
  rw [sq256] at l; rw [sq49] at u
  have : 16/7 ≤ 1/sqrt y := by
    rw [le_div_iff₀ (by linarith)]; linarith
  linarith

lemma g_high {y : ℝ} (h : 49/256 ≤ y) : g y = 2/7 := by
  unfold g
  rw [max_eq_left (le_trans (by norm_num) h)]
  refine max_eq_left ?_
  have l := sqrt_le_sqrt h
  rw [sq49] at l
  have : 1/sqrt y ≤ 16/7 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

lemma g_le (y : ℝ) : g y ≤ 14 := by
  rcases le_total y (1/256) with h | h
  · rw [g_low h]
  · have := g_anti h
    rwa [g_low le_rfl] at this

lemma g_int (u v : ℝ) : IntervalIntegrable g volume u v := g_cont.intervalIntegrable u v

lemma G_split (u v : ℝ) : G v = G u + ∫ y in u..v, g y := by
  unfold G
  rw [intervalIntegral.integral_add_adjacent_intervals (g_int _ _) (g_int _ _)]

lemma G_low {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1/256) : G x = 14*x := by
  unfold G
  rw [intervalIntegral.integral_congr (g := fun _ => (14:ℝ)) (fun y hy => by
    rw [Set.uIcc_of_le h0] at hy
    exact g_low (hy.2.trans h))]
  simp [mul_comm]

lemma G_mid {x : ℝ} (h1 : 1/256 ≤ x) (h2 : x ≤ 49/256) : G x = 2*sqrt x - 2*x - 1/16 := by
  have i : ∫ y in (1/256:ℝ)..x, g y = (2*sqrt x - 2*x) - (2*sqrt (1/256) - 2*(1/256)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => 2*sqrt y - 2*y) (fun y hy => ?_) (g_int _ _)
    rw [Set.uIcc_of_le h1] at hy
    have y0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    rw [g_mid hy.1 (hy.2.trans h2)]
    refine (((hasDerivAt_sqrt y0.ne').const_mul 2).sub ((hasDerivAt_id y).const_mul 2)).congr_deriv ?_
    have := (sqrt_pos.2 y0).ne'
    field_simp
  rw [G_split (1/256), G_low (by norm_num) le_rfl, i, sq256]; ring

lemma G_high {x : ℝ} (h : 49/256 ≤ x) : G x = 2*x/7 + 3/8 := by
  have i : ∫ y in (49/256:ℝ)..x, g y = (2/7)*(x - 49/256) := by
    rw [intervalIntegral.integral_congr (g := fun _ => (2/7:ℝ)) (fun y hy => by
      rw [Set.uIcc_of_le h] at hy
      exact g_high hy.1)]
    simp [mul_comm] <;> ring
  rw [G_split (49/256), G_mid (by norm_num) le_rfl, i, sq49]; ring

lemma G_mono {x y : ℝ} (h : x ≤ y) : G x ≤ G y := by
  have : 0 ≤ ∫ z in x..y, g z := intervalIntegral.integral_nonneg h fun z _ => (g_pos z).le
  have := G_split x y
  linarith

lemma G_zero : G 0 = 0 := by simp [G]

/-- G lies below both lines -/
lemma G_le {x : ℝ} (x0 : 0 ≤ x) : G x ≤ 14*x ∧ G x ≤ 2*x/7 + 3/8 := by
  constructor
  · have h : ∫ y in (0:ℝ)..x, g y ≤ ∫ _ in (0:ℝ)..x, (14:ℝ) :=
      intervalIntegral.integral_mono_on x0 (g_int _ _) intervalIntegrable_const fun y _ => g_le y
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    unfold G; linarith
  · rcases le_total (49/256) x with h | h
    · rw [G_high h]
    · have m : ∫ _ in x..(49/256:ℝ), (2/7:ℝ) ≤ ∫ y in x..(49/256:ℝ), g y :=
        intervalIntegral.integral_mono_on h intervalIntegrable_const (g_int _ _) fun y _ => g_ge y
      rw [intervalIntegral.integral_const, smul_eq_mul] at m
      have s := G_split x (49/256)
      rw [G_high le_rfl] at s
      linarith

lemma G_one : G 1 = 2/7 + 3/8 := by rw [G_high (by norm_num)]; norm_num

/-! ## 6. The potential problem -/

/-- verification for a linear terminal cost A x -/
lemma verif {T x0 : ℝ} (T0 : 0 ≤ T) {x al be : ℝ → ℝ} (h : Adm T x0 x al be) {A : ℝ} (hA : 0 ≤ A) :
    A / (1 + A*T/2) * x0
      ≤ (∫ t in (0:ℝ)..T, (x t * (al t)^2 + (1 - x t) * (be t)^2)/2) + A * x T := by
  have uI : uIcc (0:ℝ) T = Icc 0 T := Set.uIcc_of_le T0
  set p : ℝ → ℝ := fun t => A / (1 + A*(T-t)/2) with hp
  have den : ∀ t ∈ Icc 0 T, 0 < 1 + A*(T-t)/2 := fun t ht => by
    have := mul_nonneg hA (sub_nonneg.2 ht.2)
    linarith
  have pd : ∀ t ∈ Icc 0 T, HasDerivAt p ((p t)^2/2) t := by
    intro t ht
    have d : HasDerivAt (fun t => 1 + A*(T-t)/2) (A * (-1)/2) t :=
      ((((hasDerivAt_id t).const_sub T).const_mul A).div_const 2).const_add 1
    refine ((hasDerivAt_const t A).div d (den t ht).ne').congr_deriv ?_
    have := (den t ht).ne'
    simp only [hp]; field_simp; ring
  set v : ℝ → ℝ := fun s => (1 - x s) * be s - x s * al s with hv
  have xc : ContinuousOn x (uIcc 0 T) := by rw [uI]; exact h.cont
  have vint : IntervalIntegrable v volume 0 T :=
    (h.be_int.continuousOn_mul (continuousOn_const.sub xc)).sub (h.al_int.continuousOn_mul xc)
  set Y : ℝ → ℝ := fun t => x0 + ∫ s in (0:ℝ)..t, v s with hY
  have Yx : ∀ t ∈ Icc 0 T, Y t = x t := fun t ht => (h.state t ht).symm
  have Yac : AbsolutelyContinuousOnInterval Y 0 T := by
    have h1 := vint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (left_mem_uIcc)
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => x0) 0 T :=
      (LipschitzWith.const x0).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h2.fun_add h1
  have pC : ContDiffOn ℝ 1 p (uIcc 0 T) := by
    rw [uI]
    refine contDiffOn_const.div ?_ (fun t ht => (den t ht).ne')
    exact contDiffOn_const.add ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).div_const 2)
  have pac : AbsolutelyContinuousOnInterval p 0 T := by
    obtain ⟨K, hK⟩ := pC.exists_lipschitzOnWith (by norm_num) (by rw [uI]; exact convex_Icc _ _) isCompact_uIcc
    exact hK.absolutelyContinuousOnInterval
  have parts := pac.integral_deriv_mul_eq_sub Yac
  have ae : ∀ᵐ t, t ∈ uIoc 0 T → deriv p t * Y t + p t * deriv Y t = (p t)^2/2 * x t + p t * v t := by
    filter_upwards [vint.ae_hasDerivAt_integral] with t ht htm
    have htu : t ∈ uIcc 0 T := uIoc_subset_uIcc htm
    have htI : t ∈ Icc 0 T := by rwa [uI] at htu
    have d1 := (pd t htI).deriv
    have d2 := ((ht htu 0 left_mem_uIcc).const_add x0).deriv
    rw [d1, show deriv Y t = v t from d2, Yx t htI]
  rw [intervalIntegral.integral_congr_ae ae] at parts
  have pcont : ContinuousOn p (uIcc 0 T) := pC.continuousOn
  have i1 : IntervalIntegrable (fun t => (p t)^2/2 * x t + p t * v t) volume 0 T :=
    ((((pcont.pow 2).div_const 2).mul xc).intervalIntegrable).add (vint.continuousOn_mul pcont)
  have i2 : IntervalIntegrable (fun t => (x t * (al t)^2 + (1 - x t) * (be t)^2)/2) volume 0 T :=
    ((h.al_sq.continuousOn_mul xc).add (h.be_sq.continuousOn_mul (continuousOn_const.sub xc))).div_const 2
  have nn : 0 ≤ ∫ t in (0:ℝ)..T, ((x t * (al t)^2 + (1 - x t) * (be t)^2)/2
      + ((p t)^2/2 * x t + p t * v t)) := by
    refine intervalIntegral.integral_nonneg T0 fun t ht => ?_
    have s := h.share t ht
    have p0 : 0 ≤ p t := div_nonneg hA (den t ht).le
    have c := h.be_nonneg t ht
    have e : (x t * (al t)^2 + (1 - x t) * (be t)^2)/2 + ((p t)^2/2 * x t + p t * v t)
        = x t * (al t - p t)^2/2 + (1 - x t) * ((be t)^2/2 + p t * be t) := by
      simp only [hv]; ring
    rw [e]
    exact add_nonneg (div_nonneg (mul_nonneg s.1 (sq_nonneg _)) (by norm_num))
      (mul_nonneg (by linarith) (add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (mul_nonneg p0 c)))
  rw [intervalIntegral.integral_add i2 i1, parts] at nn
  have pT : p T = A := by simp [hp]
  have Y0 : Y 0 = x0 := by simp [hY]
  have p00 : p 0 = A/(1+A*T/2) := by simp only [hp, sub_zero]
  rw [pT, Y0, Yx T ⟨T0, le_rfl⟩, p00] at nn
  linarith

lemma run_nonneg {T x0 : ℝ} (T0 : 0 ≤ T) {x al be : ℝ → ℝ} (h : Adm T x0 x al be) :
    0 ≤ ∫ t in (0:ℝ)..T, (x t * (al t)^2 + (1 - x t) * (be t)^2)/2 := by
  refine intervalIntegral.integral_nonneg T0 fun t ht => ?_
  have s := h.share t ht
  exact div_nonneg (add_nonneg (mul_nonneg s.1 (sq_nonneg _))
    (mul_nonneg (by linarith) (sq_nonneg _))) (by norm_num)

lemma lower {T x0 : ℝ} (T1 : 1 ≤ T) (h0 : 0 ≤ x0) {x al be : ℝ → ℝ} (h : Adm T x0 x al be) :
    min (a T * x0) (b T * x0 + 3/8) ≤ potCost T x al be := by
  have T0 : 0 ≤ T := by linarith
  have run := run_nonneg T0 h
  have y0 := (h.share T ⟨T0, le_rfl⟩).1
  unfold potCost
  set y := x T with hy
  set R := ∫ t in (0:ℝ)..T, (x t * (al t)^2 + (1 - x t) * (be t)^2)/2 with hR
  have va : a T * x0 ≤ R + 14*y := by
    have v := verif T0 h (A := 14) (by norm_num)
    have e : (14:ℝ)/(1+14*T/2) = a T := by unfold a; ring_nf
    rwa [e] at v
  have vb : b T * x0 ≤ R + 2*y/7 := by
    have v := verif T0 h (A := 2/7) (by norm_num)
    have e : (2/7:ℝ)/(1+(2/7)*T/2) = b T := by unfold b; ring_nf
    rw [e] at v
    rw [← hR, ← hy] at v
    linarith
  rcases le_total y (1/256) with c1 | c1
  · rw [G_low y0 c1]; exact le_trans (min_le_left _ _) va
  rcases le_total (49/256) y with c2 | c2
  · rw [G_high c2]; exact le_trans (min_le_right _ _) (by linarith)
  have a3 : a T ≤ 7/4 := by
    unfold a; rw [div_le_iff₀ (by linarith)]; linarith
  rcases le_total x0 y with c3 | c3
  · have m := G_mono c3
    have z : a T * x0 ≤ G x0 := by
      have p := mul_le_mul_of_nonneg_right a3 h0
      rcases le_total x0 (1/256) with d1 | d1
      · rw [G_low h0 d1]; linarith
      · have d2 : x0 ≤ 49/256 := c3.trans c2
        rw [G_mid d1 d2]
        set s := sqrt x0 with hs
        have sl := sqrt_le_sqrt d1
        have su := sqrt_le_sqrt d2
        rw [sq256, ← hs] at sl; rw [sq49, ← hs] at su
        have ss : s^2 = x0 := sq_sqrt h0
        rw [← ss] at p ⊢
        nlinarith [mul_nonneg (sub_nonneg.2 sl) (sub_nonneg.2 su)]
    exact le_trans (min_le_left _ _) (by linarith)
  -- the path really transports mass: the bound 2 (s - sg)^2 / T
  set s := sqrt x0 with hs
  set sg := sqrt y with hsg
  have sl : 1/16 ≤ sg := by have := sqrt_le_sqrt c1; rwa [sq256] at this
  have su : sg ≤ 7/16 := by have := sqrt_le_sqrt c2; rwa [sq49] at this
  have sgs : sg ≤ s := sqrt_le_sqrt c3
  have ss : s^2 = x0 := sq_sqrt h0
  have gg : sg^2 = y := sq_sqrt y0
  have sg0 : 0 < sg := lt_of_lt_of_le (by norm_num) sl
  have Tp : 0 < T := by linarith
  have transport : 2*(s-sg)^2/T ≤ R := by
    set A := 2*(s/sg - 1)/T with hA
    have A0 : 0 ≤ A := by
      have : 1 ≤ s/sg := by rw [le_div_iff₀ sg0]; linarith
      exact div_nonneg (by linarith) Tp.le
    have v := verif T0 h A0
    rw [← hR, ← hy] at v
    have s0 : 0 < s := lt_of_lt_of_le sg0 sgs
    have u : 1 + A*T/2 = s/sg := by
      have := Tp.ne'
      have := sg0.ne'
      rw [hA]; field_simp; ring
    rw [u, ← ss, ← gg] at v
    have e : A / (s/sg) * s^2 - A * sg^2 = 2*(s-sg)^2/T := by
      have := Tp.ne'
      have := sg0.ne'
      have := s0.ne'
      rw [hA]; field_simp
    linarith
  rw [G_mid c1 c2, ← hsg, ← gg]
  -- concavity in sg: the minimum over the middle interval is at one of its ends
  have piece : ∀ A z : ℝ, 0 ≤ A → A * s^2/(1+A*T/2) ≤ A * z^2 + 2*(s-z)^2/T := by
    intro A z A0
    have p : 0 ≤ A*T := mul_nonneg A0 Tp.le
    have e : A * z^2 + 2*(s-z)^2/T - A * s^2/(1+A*T/2) = ((A*T+2)*z - 2*s)^2/(T*(A*T+2)) := by
      have h1 : A*T+2 ≠ 0 := by intro h; linarith
      have h2 := Tp.ne'
      rw [show 1+A*T/2 = (A*T+2)/2 by ring]
      field_simp; ring
    have : 0 ≤ ((A*T+2)*z - 2*s)^2/(T*(A*T+2)) :=
      div_nonneg (sq_nonneg _) (mul_nonneg Tp.le (by linarith))
    linarith
  set f : ℝ → ℝ := fun z => 2*z - 2*z^2 - 1/16 + 2*(s-z)^2/T with hf
  have conc : f sg - (((7/16 - sg)*(8/3)) * f (1/16) + ((sg - 1/16)*(8/3)) * f (7/16))
      = (2 - 2/T) * ((sg - 1/16) * (7/16 - sg)) := by
    have := Tp.ne'
    simp only [hf]; field_simp; ring
  have c0 : 0 ≤ (2 - 2/T) * ((sg - 1/16) * (7/16 - sg)) := by
    refine mul_nonneg ?_ (mul_nonneg (by linarith) (by linarith))
    have : 2/T ≤ 2 := by rw [div_le_iff₀ Tp]; linarith
    linarith
  have m1 : min (f (1/16)) (f (7/16)) ≤ f sg := by
    have w1 : 0 ≤ (7/16 - sg)*(8/3) := by linarith
    have w2 : 0 ≤ (sg - 1/16)*(8/3) := by linarith
    have p := mul_le_mul_of_nonneg_left (min_le_left (f (1/16)) (f (7/16))) w1
    have q := mul_le_mul_of_nonneg_left (min_le_right (f (1/16)) (f (7/16))) w2
    have e : (7/16 - sg)*(8/3) * min (f (1/16)) (f (7/16)) + (sg - 1/16)*(8/3) * min (f (1/16)) (f (7/16))
        = min (f (1/16)) (f (7/16)) := by ring
    linarith
  have e8 : a T * x0 ≤ f (1/16) := by
    have p := piece 14 (1/16) (by norm_num)
    have e : 14 * s^2/(1+14*T/2) = a T * x0 := by rw [← ss]; unfold a; ring
    have e' : f (1/16) = 14 * (1/16)^2 + 2*(s-1/16)^2/T := by simp only [hf]; ring
    linarith
  have e4 : b T * x0 + 3/8 ≤ f (7/16) := by
    have p := piece (2/7) (7/16) (by norm_num)
    have e : (2/7) * s^2/(1+(2/7)*T/2) = b T * x0 := by rw [← ss]; unfold b; ring
    have e' : f (7/16) = (2/7) * (7/16)^2 + 2*(s-7/16)^2/T + 3/8 := by simp only [hf]; ring
    linarith
  have m2 := le_trans (min_le_min e8 e4) m1
  refine le_trans m2 ?_
  simp only [hf]
  linarith

lemma adm_const {T c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) : Adm T c (fun _ => c) (fun _ => 0) (fun _ => 0) :=
  { al_nonneg := fun _ _ => le_rfl, be_nonneg := fun _ _ => le_rfl,
    al_int := intervalIntegrable_const, be_int := intervalIntegrable_const,
    al_sq := by simp, be_sq := by simp, cont := continuousOn_const,
    share := fun _ _ => ⟨c0, c1⟩, state := fun _ _ => by simp }

/-- the straight path in the variable sqrt x from sqrt x0 to sg -/
lemma path {T x0 sg : ℝ} (T0 : 0 < T) (h1 : x0 ≤ 1) (h0 : 0 ≤ x0) (sg0 : 0 < sg) (sgs : sg ≤ sqrt x0) :
    ∃ x al : ℝ → ℝ, Adm T x0 x al (fun _ => 0) ∧ potCost T x al (fun _ => 0) = 2*(sqrt x0 - sg)^2/T + G (sg^2) := by
  set s := sqrt x0 with hs
  have ss : s^2 = x0 := sq_sqrt h0
  have s0 : 0 ≤ s := sqrt_nonneg _
  have s1 : s ≤ 1 := by have := sqrt_le_sqrt h1; rwa [sqrt_one] at this
  set r : ℝ → ℝ := fun t => s - (s - sg)*t/T with hr
  have rb : ∀ t ∈ Icc 0 T, sg ≤ r t ∧ r t ≤ s := by
    intro t ht
    have q0 : 0 ≤ t/T := div_nonneg ht.1 T0.le
    have q1 : t/T ≤ 1 := by rw [div_le_one T0]; exact ht.2
    have e : r t = s - (s-sg)*(t/T) := by simp only [hr]; ring
    have m1 := mul_le_mul_of_nonneg_left q1 (sub_nonneg.2 sgs)
    have m2 := mul_nonneg (sub_nonneg.2 sgs) q0
    rw [e]; constructor <;> linarith
  have rc : Continuous r := continuous_const.sub ((continuous_const.mul continuous_id).div_const T)
  have rd : ∀ t, HasDerivAt r (-((s-sg)/T)) t := by
    intro t
    refine ((((hasDerivAt_id t).const_mul (s-sg)).div_const T).const_sub s).congr_deriv ?_
    ring
  set x : ℝ → ℝ := fun t => (r t)^2 with hx
  set al : ℝ → ℝ := fun t => 2*(s-sg)/(T * r t) with hal
  have uI : uIcc (0:ℝ) T = Icc 0 T := Set.uIcc_of_le T0.le
  have alc : ContinuousOn al (uIcc 0 T) := by
    rw [uI]
    refine continuousOn_const.div (continuous_const.mul rc).continuousOn fun t ht => ?_
    exact (mul_pos T0 (lt_of_lt_of_le sg0 (rb t ht).1)).ne'
  have flux : ∀ t ∈ Icc 0 T, x t * al t = 2*(s-sg)/T * r t := by
    intro t ht
    have rp := (lt_of_lt_of_le sg0 (rb t ht).1).ne'
    have := T0.ne'
    simp only [hx, hal]; field_simp
  have adm : Adm T x0 x al (fun _ => 0) := by
    refine ⟨fun t ht => ?_, fun _ _ => le_rfl, alc.intervalIntegrable, intervalIntegrable_const,
      (alc.pow 2).intervalIntegrable, by simp, (rc.pow 2).continuousOn, fun t ht => ?_, fun t ht => ?_⟩
    · exact div_nonneg (by linarith) (mul_nonneg T0.le (le_trans sg0.le (rb t ht).1))
    · have q := rb t ht
      refine ⟨sq_nonneg _, ?_⟩
      exact pow_le_one₀ (le_trans sg0.le q.1) (q.2.trans s1)
    · have sub : uIcc 0 t ⊆ Icc 0 T := by
        rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
      have i : ∫ u in (0:ℝ)..t, ((1 - x u) * 0 - x u * al u) = x t - x 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) ?_
        · rw [mul_zero, zero_sub, flux u (sub hu)]
          refine ((rd u).pow 2).congr_deriv ?_
          simp; ring
        · refine ContinuousOn.intervalIntegrable ?_
          simp only [mul_zero, zero_sub]
          exact (((rc.pow 2).continuousOn).mul (alc.mono (by rw [uI]; exact sub))).neg
      have x00 : x 0 = x0 := by simp [hx, hr, ss]
      rw [i, x00]; ring
  refine ⟨x, al, adm, ?_⟩
  unfold potCost
  have run : ∫ t in (0:ℝ)..T, (x t * (al t)^2 + (1 - x t) * (0:ℝ)^2)/2 = 2*(s-sg)^2/T := by
    rw [intervalIntegral.integral_congr (g := fun _ => 2*(s-sg)^2/T^2) (fun t ht => by
      rw [uI] at ht
      have rp := (lt_of_lt_of_le sg0 (rb t ht).1).ne'
      have := T0.ne'
      simp only [hx, hal]; field_simp; ring)]
    have := T0.ne'
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp
  have xT : x T = sg^2 := by
    have : r T = sg := by simp only [hr]; rw [mul_div_cancel_right₀ _ T0.ne']; ring
    simp only [hx, this]
  rw [run, xT]

/-- the value is attained by a path on which nobody returns to state 0 -/
theorem potential_forward {T x0 : ℝ} (T1 : 1 ≤ T) (h0 : 0 ≤ x0) (h1 : x0 ≤ 1) :
    ∃ x al : ℝ → ℝ, Adm T x0 x al (fun _ => 0) ∧
      potCost T x al (fun _ => 0) = min (a T * x0) (b T * x0 + 3/8) := by
  have low : ∀ x al : ℝ → ℝ, Adm T x0 x al (fun _ => 0) →
      min (a T * x0) (b T * x0 + 3/8) ≤ potCost T x al (fun _ => 0) := fun x al h => lower T1 h0 h
  have T0 : 0 < T := by linarith
  rcases h0.eq_or_lt with e | pos
  · subst e
    refine ⟨_, _, adm_const le_rfl zero_le_one, ?_⟩
    unfold potCost
    simp [G_zero] <;> norm_num
  have up : ∀ A k : ℝ, 0 ≤ A → (∀ y, 0 ≤ y → G y ≤ A*y + k) →
      ∃ x al : ℝ → ℝ, Adm T x0 x al (fun _ => 0) ∧ potCost T x al (fun _ => 0) ≤ A/(1+A*T/2) * x0 + k := by
    intro A k A0 hG
    have p : 0 ≤ A*T := mul_nonneg A0 T0.le
    have den : 0 < 1 + A*T/2 := by linarith
    set s := sqrt x0 with hs
    have s0 : 0 < s := sqrt_pos.2 pos
    have ss : s^2 = x0 := sq_sqrt h0
    set sg := s/(1+A*T/2) with hsg
    have sg0 : 0 < sg := div_pos s0 den
    have sgs : sg ≤ s := div_le_self s0.le (by linarith)
    obtain ⟨x, al, adm, c⟩ := path T0 h1 h0 sg0 sgs
    refine ⟨x, al, adm, ?_⟩
    have u := hG (sg^2) (sq_nonneg _)
    have e : 2*(s-sg)^2/T + A*sg^2 = A/(1+A*T/2) * x0 := by
      have d2 : 2 + A*T ≠ 0 := by intro h; linarith
      have := T0.ne'
      rw [← ss, hsg]
      rw [show 1+A*T/2 = (2+A*T)/2 by ring]
      field_simp; ring
    rw [c, ← hs]; linarith
  rcases le_total (a T * x0) (b T * x0 + 3/8) with m | m
  · obtain ⟨x, al, h, le⟩ := up 14 0 (by norm_num) (fun y hy => by rw [add_zero]; exact (G_le hy).1)
    refine ⟨x, al, h, le_antisymm ?_ (low x al h)⟩
    rw [min_eq_left m]
    have e : (14:ℝ)/(1+14*T/2) = a T := by unfold a; ring_nf
    rwa [add_zero, e] at le
  · obtain ⟨x, al, h, le⟩ := up (2/7) (3/8) (by norm_num) (fun y hy => by
      have := (G_le hy).2; linarith)
    refine ⟨x, al, h, le_antisymm ?_ (low x al h)⟩
    rw [min_eq_right m]
    have e : (2/7:ℝ)/(1+(2/7)*T/2) = b T := by unfold b; ring_nf
    rwa [e] at le

/-- the value function of the potential problem, for horizons T >= 1 -/
theorem potential {T x0 : ℝ} (T1 : 1 ≤ T) (h0 : 0 ≤ x0) (h1 : x0 ≤ 1) :
    IsLeast (costs T x0) (min (a T * x0) (b T * x0 + 3/8)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, al, h, e⟩ := potential_forward T1 h0 h1
    exact ⟨x, al, _, h, e.symm⟩
  · rintro c ⟨x, al, be, h, rfl⟩
    exact lower T1 h0 h

lemma a_sub_b {T : ℝ} (T0 : 0 ≤ T) : (a T - b T) * X T = 3/8 := by
  have h1 : 1+7*T ≠ 0 := by intro h; linarith
  have h2 : 7+T ≠ 0 := by intro h; linarith
  unfold a b X
  rw [show 1+T/7 = (7+T)/7 by ring]
  field_simp; ring

lemma b_pos {T : ℝ} (T0 : 0 ≤ T) : 0 < b T := div_pos (by norm_num) (by linarith)
lemma X_pos {T : ℝ} (T0 : 0 ≤ T) : 0 < X T := by
  unfold X; exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
lemma b_lt_a {T : ℝ} (T0 : 0 ≤ T) : b T < a T := by
  have e := a_sub_b T0
  have x := X_pos T0
  by_contra h
  push Not at h
  have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) x.le
  linarith

/-- ux is the derivative of the value function, except at the jump point -/
theorem uval_deriv {T x : ℝ} (T1 : 1 ≤ T) (x0 : 0 < x) (x1 : x < 1) (xX : x ≠ X T) :
    HasDerivAt (uval T) (ux T x) x := by
  have T0 : 0 ≤ T := by linarith
  have e := a_sub_b T0
  have Xp := X_pos T0
  have val : ∀ y ∈ Ioo (0:ℝ) 1, uval T y = min (a T * y) (b T * y + 3/8) := fun y hy =>
    (potential T1 hy.1.le hy.2.le).csInf_eq
  have ab : 0 < a T - b T := sub_pos.2 (b_lt_a T0)
  have nb : ∀ᶠ y in 𝓝 x, y ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhds x0 x1
  rcases lt_or_gt_of_ne xX with c | c
  · have d : HasDerivAt (fun y => a T * y) (a T) x := by
      simpa using (hasDerivAt_id x).const_mul (a T)
    rw [show ux T x = a T from if_pos c]
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [nb, Iio_mem_nhds c] with y hy hy'
    rw [val y hy]
    refine min_eq_left ?_
    have hy'' : y ≤ X T := le_of_lt hy'
    have := mul_le_mul_of_nonneg_left hy'' ab.le
    linarith
  · have d : HasDerivAt (fun y => b T * y + 3/8) (b T) x := by
      simpa using ((hasDerivAt_id x).const_mul (b T)).add_const (3/8)
    rw [show ux T x = b T from if_neg (not_lt.2 c.le)]
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [nb, Ioi_mem_nhds c] with y hy hy'
    rw [val y hy]
    refine min_eq_right ?_
    have hy'' : X T ≤ y := le_of_lt hy'
    have := mul_le_mul_of_nonneg_left hy'' ab.le
    linarith

/-! ## 7. The reduced system, for general terminal data gm n (n = number of others in state 0) -/

/-- the solution of l' = k l - m l^2, l 0 = gm -/
noncomputable def Fs (gm m : ℝ) (k : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp (∫ s in (0:ℝ)..max t 0, k s) / (1/gm + m * ∫ s in (0:ℝ)..max t 0, exp (∫ u in (0:ℝ)..s, k u))

lemma Fs_props {gm m : ℝ} {k : ℝ → ℝ} (g0 : 0 < gm) (m0 : 0 ≤ m) (kc : Continuous k) :
    Continuous (Fs gm m k) ∧ (∀ t, 0 < Fs gm m k t) ∧ Fs gm m k 0 = gm ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt (Fs gm m k) (k t * Fs gm m k t - m * (Fs gm m k t)^2) (Ici 0) t := by
  set E : ℝ → ℝ := fun s => exp (∫ u in (0:ℝ)..s, k u) with hE
  set Dn : ℝ → ℝ := fun s => 1/gm + m * ∫ u in (0:ℝ)..s, E u with hD
  have kd : ∀ s, HasDerivAt (fun s => ∫ u in (0:ℝ)..s, k u) (k s) s := fun s =>
    kc.integral_hasStrictDerivAt 0 s |>.hasDerivAt
  have Ed : ∀ s, HasDerivAt E (E s * k s) s := fun s => (kd s).exp
  have Ec : Continuous E := continuous_iff_continuousAt.2 fun s => (Ed s).continuousAt
  have Dd : ∀ s, HasDerivAt Dn (m * E s) s := fun s =>
    ((Ec.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul m).const_add _
  have Dc : Continuous Dn := continuous_iff_continuousAt.2 fun s => (Dd s).continuousAt
  have Dp : ∀ s, 0 ≤ s → 0 < Dn s := fun s s0 => by
    have : 0 ≤ ∫ u in (0:ℝ)..s, E u := intervalIntegral.integral_nonneg s0 fun u _ => (exp_pos _).le
    have := mul_nonneg m0 this
    have := div_pos one_pos g0
    simp only [hD]; linarith
  have Fe : Fs gm m k = fun t => E (max t 0) / Dn (max t 0) := rfl
  have cm : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  refine ⟨?_, fun t => ?_, ?_, fun t t0 => ?_⟩
  · rw [Fe]
    exact (Ec.comp cm).div (Dc.comp cm) fun t => (Dp _ (le_max_right _ _)).ne'
  · rw [Fe]; exact div_pos (exp_pos _) (Dp _ (le_max_right _ _))
  · rw [Fe]; simp [hE, hD]
  · have d := ((Ed t).div (Dd t) (Dp t t0).ne')
    have eq : ∀ u ∈ Ici (0:ℝ), Fs gm m k u = E u / Dn u := fun u hu => by
      rw [Fe]; simp only [max_eq_left (mem_Ici.1 hu)]
    refine (d.hasDerivWithinAt.congr eq (eq t t0)).congr_deriv ?_
    rw [eq t t0]
    have := (Dp t t0).ne'
    field_simp

/-- the value difference with n others in state 0 -/
noncomputable def lv (gm : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => Fs (gm 0) (1/2) (fun _ => 0)
  | n+1 => Fs (gm (n+1)) ((n:ℝ)+3/2) (fun s => ((n:ℝ)+1) * lv gm n s)

section
variable {gm : ℕ → ℝ} (gp : ∀ n, 0 < gm n)
include gp

lemma lv_props (n : ℕ) : Continuous (lv gm n) ∧ (∀ t, 0 < lv gm n t) ∧ lv gm n 0 = gm n ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt (lv gm n)
      ((n:ℝ) * lv gm (n-1) t * lv gm n t - ((n:ℝ)+1/2) * (lv gm n t)^2) (Ici 0) t := by
  induction n with
  | zero =>
    have h := Fs_props (gp 0) (m := 1/2) (k := fun _ => (0:ℝ)) (by norm_num) continuous_const
    refine ⟨h.1, h.2.1, h.2.2.1, fun t t0 => (h.2.2.2 t t0).congr_deriv ?_⟩
    simp only [lv, Nat.cast_zero, zero_mul, zero_add]
  | succ n ih =>
    have h := Fs_props (gp (n+1)) (m := (n:ℝ)+3/2) (k := fun s => ((n:ℝ)+1) * lv gm n s)
      (by positivity) (continuous_const.mul ih.1)
    refine ⟨h.1, h.2.1, h.2.2.1, fun t t0 => (h.2.2.2 t t0).congr_deriv ?_⟩
    simp only [lv, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

end

/-- f' >= -c f and f 0 >= 0 give f >= 0 -/
lemma nonneg_of_deriv {f f' c : ℝ → ℝ} (cc : Continuous c)
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    (h : ∀ t, 0 ≤ t → -(c t) * f t ≤ f' t) (f0 : 0 ≤ f 0) : ∀ t, 0 ≤ t → 0 ≤ f t := by
  set E : ℝ → ℝ := fun s => exp (∫ u in (0:ℝ)..s, c u) with hE
  have Ed : ∀ s, HasDerivAt E (E s * c s) s := fun s =>
    ((cc.integral_hasStrictDerivAt 0 s).hasDerivAt).exp
  have d : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => f t * E t) (f' t * E t + f t * (E t * c t)) (Ici 0) t :=
    fun t t0 => (hf t t0).mul (Ed t).hasDerivWithinAt
  have mono : MonotoneOn (fun t => f t * E t) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (d t ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
      (f' := fun t => f' t * E t + f t * (E t * c t))
    · exact (d t (interior_subset ht)).mono interior_subset
    · have := mul_le_mul_of_nonneg_right (h t (interior_subset ht)) (exp_pos (∫ u in (0:ℝ)..t, c u)).le
      simp only [hE]; linarith
  intro t t0
  have m := mono (self_mem_Ici) t0 t0
  have e0 : E 0 = 1 := by simp [hE]
  simp only [e0, mul_one] at m
  have : 0 ≤ f t * E t := f0.trans m
  exact nonneg_of_mul_nonneg_left this (exp_pos _)

section
variable {gm : ℕ → ℝ} (gp : ∀ n, 0 < gm n) (ga : Antitone gm)
include gp ga

/-- the value differences decrease in the number of others in state 0 -/
lemma lv_anti (n : ℕ) : ∀ t, 0 ≤ t → lv gm (n+1) t ≤ lv gm n t := by
  induction n with
  | zero =>
    intro t t0
    have p0 := lv_props gp 0
    have p1 := lv_props gp 1
    have h := nonneg_of_deriv (f := fun t => lv gm 0 t - lv gm 1 t)
      (c := fun t => (lv gm 0 t + lv gm 1 t)/2 + lv gm 1 t)
      (((p0.1.add p1.1).div_const 2).add p1.1)
      (fun t t0 => (p0.2.2.2 t t0).sub (p1.2.2.2 t t0))
      (fun t _ => le_of_eq (by simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_self, zero_mul]; ring))
      (by rw [p0.2.2.1, p1.2.2.1]; exact sub_nonneg.2 (ga (Nat.zero_le 1))) t t0
    simp only [zero_add] at *
    linarith
  | succ n ih =>
    intro t t0
    have p0 := lv_props gp n
    have p1 := lv_props gp (n+1)
    have p2 := lv_props gp (n+2)
    have h := nonneg_of_deriv (f := fun t => lv gm (n+1) t - lv gm (n+2) t)
      (c := fun t => (lv gm (n+1) t + lv gm (n+2) t)/2 + ((n:ℝ)+2) * lv gm (n+2) t)
      (((p1.1.add p2.1).div_const 2).add (continuous_const.mul p2.1))
      (fun t t0 => (p1.2.2.2 t t0).sub (p2.2.2.2 t t0))
      (fun t t0 => by
        have i := ih t t0
        have w : 0 ≤ ((n:ℝ)+1) * lv gm (n+1) t * (lv gm n t - lv gm (n+1) t) :=
          mul_nonneg (mul_nonneg (by positivity) (p1.2.1 t).le) (sub_nonneg.2 i)
        simp only [Nat.add_sub_cancel, show n+2-1 = n+1 from rfl, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        linarith)
      (by rw [p1.2.2.1, p2.2.2.1]; exact sub_nonneg.2 (ga (Nat.le_succ _))) t t0
    show lv gm (n+2) t ≤ lv gm (n+1) t
    linarith

lemma lv_ge {M n : ℕ} (nM : n ≤ M) {t : ℝ} (t0 : 0 ≤ t) : lv gm M t ≤ lv gm n t := by
  induction nM with
  | refl => exact le_rfl
  | step _ ih => exact (lv_anti gp ga _ t t0).trans ih

end

lemma Zt_deriv {v t : ℝ} (v0 : 0 < v) (t0 : 0 ≤ t) : HasDerivAt (Zt v) (-(Zt v t)^2/2) t := by
  have d : HasDerivAt (fun t : ℝ => 1 + v*t/2) (v*1/2) t :=
    (((hasDerivAt_id t).const_mul v).div_const 2).const_add 1
  have ne : 1 + v*t/2 ≠ 0 := by
    have := mul_nonneg v0.le t0
    intro h; linarith
  refine ((hasDerivAt_const t v).div d ne).congr_deriv ?_
  unfold Zt; field_simp; ring

lemma Zt_cont {v : ℝ} (v0 : 0 < v) : Continuous (fun t : ℝ => Zt v (max t 0)) := by
  unfold Zt
  refine continuous_const.div (continuous_const.add
    ((continuous_const.mul (continuous_id.max continuous_const)).div_const 2)) fun t => ?_
  have := mul_nonneg v0.le (le_max_right t 0)
  intro h
  have h' : 1 + v * max t 0 / 2 = 0 := h
  linarith

section
variable {gm : ℕ → ℝ} (gp : ∀ n, 0 < gm n) (ga : Antitone gm)
include gp ga

/-- the lower bound -/
lemma lv_bot {M : ℕ} {v : ℝ} (v0 : 0 < v) (gM : v ≤ gm M) {t : ℝ} (t0 : 0 ≤ t) : Zt v t ≤ lv gm M t := by
  have p := lv_props gp M
  have h := nonneg_of_deriv (f := fun t => lv gm M t - Zt v t)
    (c := fun t => (lv gm M t + Zt v (max t 0))/2)
    ((p.1.add (Zt_cont v0)).div_const 2)
    (fun t t0 => (p.2.2.2 t t0).sub (Zt_deriv v0 t0).hasDerivWithinAt)
    (fun t t0 => by
      have w : 0 ≤ (M:ℝ) * lv gm M t * (lv gm (M-1) t - lv gm M t) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (p.2.1 t).le)
          (sub_nonneg.2 (lv_ge gp ga (Nat.sub_le M 1) t0))
      rw [max_eq_left t0]; linarith)
    (by rw [p.2.2.1]; simp only [Zt, mul_zero, zero_div, add_zero, div_one]; linarith) t t0
  linarith

/-- the upper bound -/
lemma lv_top (n : ℕ) {t : ℝ} (t0 : 0 ≤ t) : lv gm n t ≤ Zt (gm 0) t := by
  refine (lv_ge gp ga (Nat.zero_le n) t0).trans ?_
  have p := lv_props gp 0
  have v0 := gp 0
  have h := nonneg_of_deriv (f := fun t => Zt (gm 0) t - lv gm 0 t)
    (c := fun t => (lv gm 0 t + Zt (gm 0) (max t 0))/2)
    ((p.1.add (Zt_cont v0)).div_const 2)
    (fun t t0 => (Zt_deriv v0 t0).hasDerivWithinAt.sub (p.2.2.2 t t0))
    (fun t t0 => le_of_eq (by rw [max_eq_left t0]; simp only [Nat.cast_zero, zero_mul]; ring))
    (by rw [p.2.2.1]; simp only [Zt, mul_zero, zero_div, add_zero, div_one, sub_self, le_refl]) t t0
  linarith

end

lemma sum_parts (f : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ range (M+1), (n:ℝ) * (f (n-1) - f n) = ∑ n ∈ range (M+1), f n - ((M:ℝ)+1) * f M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, sum_range_succ f (M+1), Nat.add_sub_cancel]
    push_cast; ring

/-- a function with nonpositive derivative after c is below its value at c -/
lemma anti_from {f f' : ℝ → ℝ} {c t : ℝ} (c0 : 0 ≤ c) (ct : c ≤ t)
    (d : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (n : ∀ t, c ≤ t → f' t ≤ 0) : f t ≤ f c := by
  have sub : Ici c ⊆ Ici (0:ℝ) := Ici_subset_Ici.2 c0
  have mono : AntitoneOn f (Ici c) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici c)
      (fun t ht => ((d t (sub ht)).continuousWithinAt).mono sub)
      (fun t ht => (d t (sub (interior_subset ht))).mono (interior_subset.trans sub))
      (fun t ht => n t (interior_subset ht))
  exact mono self_mem_Ici ct ct

/-- the chord inequality of the exponential -/
lemma chord {l p q : ℝ} (p0 : 0 < p) (pq : p < q) (l1 : p ≤ l) (l2 : l ≤ q) :
    l - p ≤ (q - p)/log (q/p) * log (l/p) := by
  have q0 : 0 < q := p0.trans pq
  have l0 : 0 < l := p0.trans_le l1
  set L := log (q/p) with hL
  have L0 : 0 < L := log_pos (by rw [lt_div_iff₀ p0]; linarith)
  set th := log (l/p)/L with hth
  have th0 : 0 ≤ th := div_nonneg (log_nonneg (by rw [le_div_iff₀ p0]; linarith)) L0.le
  have th1 : th ≤ 1 := by
    rw [hth, div_le_one L0, hL]
    exact log_le_log (div_pos l0 p0) (div_le_div_of_nonneg_right l2 p0.le)
  have c := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ L) (sub_nonneg.2 th1) th0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at c
  have e1 : th * L = log (l/p) := by rw [hth, div_mul_cancel₀ _ L0.ne']
  rw [e1, exp_log (div_pos l0 p0), hL, exp_log (div_pos q0 p0)] at c
  have m := mul_le_mul_of_nonneg_left c p0.le
  have e2 : p * (l/p) = l := by field_simp
  have e3 : p * (1 - th + th * (q/p)) = p + th*(q - p) := by field_simp; ring
  have e4 : (q - p)/L * log (l/p) = th*(q-p) := by rw [hth]; ring
  linarith

/-! ## 7b. The bound on the mean value difference -/

lemma riemann {f : ℝ → ℝ} (fa : AntitoneOn f (Icc 0 1)) {M : ℕ} (M0 : 0 < M) :
    ∑ n ∈ range (M+1), f ((n:ℝ)/M) ≤ M * (∫ y in (0:ℝ)..1, f y) + f 0 := by
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have h : AntitoneOn (fun u => f (u/M)) (Icc 0 (0 + (M:ℝ))) := by
    intro x hx y hy xy
    rw [zero_add] at hx hy
    refine fa ⟨div_nonneg hx.1 Mr.le, ?_⟩ ⟨div_nonneg hy.1 Mr.le, ?_⟩ (div_le_div_of_nonneg_right xy Mr.le)
    · rw [div_le_one Mr]; exact hx.2
    · rw [div_le_one Mr]; exact hy.2
  have s := h.sum_le_integral
  rw [zero_add, intervalIntegral.integral_comp_div f Mr.ne', zero_div, div_self Mr.ne', smul_eq_mul] at s
  rw [sum_range_succ']
  simp only [zero_add] at s
  simp only [Nat.cast_zero, zero_div]
  linarith

noncomputable def lg (y : ℝ) : ℝ := log (g y / (2/7))

lemma lg_anti : Antitone lg := fun x y h =>
  log_le_log (div_pos (g_pos y) (by norm_num)) (div_le_div_of_nonneg_right (g_anti h) (by norm_num))

lemma lg_cont : Continuous lg := (g_cont.div_const _).log fun y => (div_pos (g_pos y) (by norm_num)).ne'

/-- the integral of the logarithm of the data -/
lemma int_lg : ∫ y in (0:ℝ)..1, lg y = log 7/4 - 3/16 := by
  have ii : ∀ u v : ℝ, IntervalIntegrable lg volume u v := fun u v => lg_cont.intervalIntegrable u v
  have l49 : log 49 = 2 * log 7 := by
    rw [show (49:ℝ) = 7^2 by norm_num, log_pow]; norm_num
  have p1 : ∫ y in (0:ℝ)..(1/256), lg y = log 49/256 := by
    rw [intervalIntegral.integral_congr (g := fun _ => log 49) (fun y hy => by
      rw [Set.uIcc_of_le (by norm_num)] at hy
      simp only [lg, g_low hy.2]; norm_num)]
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have p3 : ∫ y in (49/256:ℝ)..1, lg y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun y hy => by
      rw [Set.uIcc_of_le (by norm_num)] at hy
      simp only [lg, g_high hy.1]; norm_num)]
    simp
  set H : ℝ → ℝ := fun y => y * log 7 + (y - 1/4) * log (1 - 2*sqrt y) - y * log (2*sqrt y) - sqrt y/2 with hH
  have p2 : ∫ y in (1/256:ℝ)..(49/256), lg y = H (49/256) - H (1/256) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => ?_) (ii _ _)
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have y0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have l := sqrt_le_sqrt hy.1
    have u := sqrt_le_sqrt hy.2
    rw [sq256] at l; rw [sq49] at u
    set r := sqrt y with hr
    have r0 : 0 < r := by linarith
    have rr : r^2 = y := sq_sqrt y0.le
    have m0 : 1 - 2*r ≠ 0 := by intro h; linarith
    have s0 : 2*r ≠ 0 := by intro h; linarith
    have dr : HasDerivAt sqrt (1/(2*r)) y := hasDerivAt_sqrt y0.ne'
    have d1 : HasDerivAt (fun y => 1 - 2*sqrt y) (-(2*(1/(2*r)))) y := (dr.const_mul 2).const_sub 1
    have d2 : HasDerivAt (fun y => 2*sqrt y) (2*(1/(2*r))) y := dr.const_mul 2
    have d := ((((hasDerivAt_id y).mul_const (log 7)).add
      (((hasDerivAt_id y).sub_const (1/4)).mul (d1.log m0))).sub
      ((hasDerivAt_id y).mul (d2.log s0))).sub (dr.div_const 2)
    refine d.congr_deriv ?_
    have e : g y / (2/7) = 7 * ((1 - 2*r)/(2*r)) := by
      rw [g_mid hy.1 hy.2, ← hr]; field_simp <;> ring
    unfold lg
    rw [e, log_mul (by norm_num) (div_ne_zero m0 s0), log_div m0 s0]
    simp only [id_eq]
    rw [← hr, ← rr]
    have m1 : 1 - r*2 ≠ 0 := by intro h; linarith
    field_simp
    ring
  have v49 : H (49/256) = (49/256) * log 7 + (49/256 - 1/4) * log (1/8) - (49/256) * log (7/8) - 7/32 := by
    simp only [hH, sq49]; norm_num
  have v1 : H (1/256) = (1/256) * log 7 + (1/256 - 1/4) * log (7/8) - (1/256) * log (1/8) - 1/32 := by
    simp only [hH, sq256]; norm_num
  have l8 : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
  have l18 : log (1/8) = -(3 * log 2) := by rw [one_div, log_inv, l8]
  have l78 : log (7/8) = log 7 - 3 * log 2 := by rw [log_div (by norm_num) (by norm_num), l8]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (1/256)) (ii (1/256) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (1/256) (49/256)) (ii (49/256) 1),
    p1, p2, p3, v49, v1, l18, l78, l49]
  ring

/-- The bound for the reduced system with the data g(n/M), for every time T >= 1. -/
theorem mean_bound {M : ℕ} (M0 : 0 < M) {T : ℝ} (T1 : 1 ≤ T) :
    (∑ n ∈ range (M+1), lv (fun n : ℕ => g ((n:ℝ)/M)) n T)/M ≤ b T + (a T - b T) * Y T + Cst T/M := by
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have Mne := Mr.ne'
  have T0 : 0 ≤ T := by linarith
  set gm : ℕ → ℝ := fun n => g ((n:ℝ)/M) with hgm
  have gp : ∀ n, 0 < gm n := fun n => g_pos _
  have ga : Antitone gm := fun m n h => g_anti (div_le_div_of_nonneg_right (by exact_mod_cast h) Mr.le)
  have gM : 2/7 ≤ gm M := g_ge _
  have g0 : gm 0 = 14 := by
    simp only [hgm, Nat.cast_zero, zero_div]; exact g_low (by norm_num)
  have bZ : ∀ t, b t = Zt (2/7) t := fun t => by unfold b Zt; ring_nf
  have aZ : ∀ t, a t = Zt 14 t := fun t => by unfold a Zt; ring_nf
  have bd : ∀ t, 0 ≤ t → HasDerivAt b (-(b t)^2/2) t := fun t t0 => by
    have := Zt_deriv (v := 2/7) (by norm_num) t0
    rw [← bZ] at this
    rwa [show Zt (2/7) = b from (funext bZ).symm] at this
  have ad : ∀ t, 0 ≤ t → HasDerivAt a (-(a t)^2/2) t := fun t t0 => by
    have := Zt_deriv (v := 14) (by norm_num) t0
    rw [← aZ] at this
    rwa [show Zt 14 = a from (funext aZ).symm] at this
  have low : ∀ n ≤ M, ∀ t, 0 ≤ t → b t ≤ lv gm n t := fun n hn t t0 => by
    rw [bZ]
    exact (lv_bot gp ga (by norm_num) gM t0).trans (lv_ge gp ga hn t0)
  have top : ∀ n, ∀ t, 0 ≤ t → lv gm n t ≤ a t := fun n t t0 => by
    have := lv_top gp ga n t0
    rwa [g0, ← aZ] at this
  set S : ℝ → ℝ := fun t => ∑ n ∈ range (M+1), lv gm n t with hS
  have s1 : ∑ n ∈ range (M+1), gm n ≤ M * (2/7 + 3/8) + 14 := by
    have h := riemann (g_anti.antitoneOn _) M0
    rwa [← G, G_one, g_low (by norm_num : (0:ℝ) ≤ 1/256)] at h
  -- first balance
  have bal : ∀ t, 0 ≤ t → S t ≤ M * (3/8) + 14 + ((M:ℝ)+1) * b t := by
    intro t t0
    have h := anti_from (f := fun t => S t - ((M:ℝ)+1) * b t)
      (f' := fun t => ∑ n ∈ range (M+1), ((n:ℝ) * lv gm (n-1) t * lv gm n t - ((n:ℝ)+1/2) * (lv gm n t)^2)
        - ((M:ℝ)+1) * (-(b t)^2/2)) le_rfl t0
      (fun t t0 => (HasDerivWithinAt.fun_sum fun n _ => (lv_props gp n).2.2.2 t t0).sub
        ((bd t t0).hasDerivWithinAt.const_mul _))
      (fun t t0 => by
        have one : ∀ n ∈ range (M+1), (n:ℝ) * lv gm (n-1) t * lv gm n t - ((n:ℝ)+1/2) * (lv gm n t)^2
            ≤ (n:ℝ) * ((lv gm (n-1) t)^2 - (lv gm n t)^2)/2 - (lv gm n t)^2/2 := by
          intro n _
          have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (lv gm (n-1) t - lv gm n t))
          linarith
        have s := sum_le_sum one
        rw [sum_sub_distrib (f := fun n : ℕ => (n:ℝ) * ((lv gm (n-1) t)^2 - (lv gm n t)^2)/2),
          ← sum_div, ← sum_div, sum_parts (fun n => (lv gm n t)^2) M] at s
        have sq := pow_le_pow_left₀ (b_pos t0).le (low M le_rfl t t0) 2
        have m := mul_le_mul_of_nonneg_left sq (show (0:ℝ) ≤ (M:ℝ)+1 by positivity)
        linarith)
    have e : S 0 = ∑ n ∈ range (M+1), gm n := sum_congr rfl fun n _ => (lv_props gp n).2.2.1
    have b0 : b 0 = 2/7 := by simp [b]
    rw [e, b0] at h
    linarith
  -- P = (1/M) sum ln (lam_n / b)
  set P : ℝ → ℝ := fun t => (∑ n ∈ range (M+1), log (lv gm n t / b t))/M with hP
  set P' : ℝ → ℝ := fun t => (S t/2 - ((M:ℝ)+1) * lv gm M t + ((M:ℝ)+1) * (b t/2))/M with hP'
  have Pd : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Ici 0) t := by
    intro t t0
    have one : ∀ n ∈ range (M+1), HasDerivWithinAt (fun t => log (lv gm n t / b t))
        ((n:ℝ) * (lv gm (n-1) t - lv gm n t) - lv gm n t/2 + b t/2) (Ici 0) t := by
      intro n _
      have p := lv_props gp n
      have l0 := (p.2.1 t).ne'
      have b0 := (b_pos t0).ne'
      refine (((p.2.2.2 t t0).div (bd t t0).hasDerivWithinAt b0).log (div_ne_zero l0 b0)).congr_deriv ?_
      simp only [Pi.div_apply]
      field_simp; ring
    refine ((HasDerivWithinAt.fun_sum one).div_const (M:ℝ)).congr_deriv ?_
    simp only [hP', hS]
    rw [sum_add_distrib, sum_sub_distrib, sum_parts (fun n => lv gm n t) M, ← sum_div, sum_const,
      card_range, nsmul_eq_mul]
    push_cast; ring
  have P'le : ∀ t, 0 ≤ t → P' t ≤ (S t - ((M:ℝ)+1) * b t)/(2*M) := by
    intro t t0
    have m := mul_le_mul_of_nonneg_left (low M le_rfl t t0) (show (0:ℝ) ≤ (M:ℝ)+1 by positivity)
    simp only [hP']
    rw [div_le_div_iff₀ Mr (by positivity)]
    have := mul_le_mul_of_nonneg_right m (show (0:ℝ) ≤ 2*M by positivity)
    linarith
  -- time 0 and [0,1]
  have P0 : P 0 ≤ log 7/4 - 3/16 + log 49/M := by
    have h := riemann (lg_anti.antitoneOn _) M0
    rw [int_lg] at h
    have l0 : lg 0 = log 49 := by
      unfold lg; rw [g_low (by norm_num)]; norm_num
    rw [l0] at h
    have e : ∑ n ∈ range (M+1), log (lv gm n 0 / b 0) = ∑ n ∈ range (M+1), lg ((n:ℝ)/M) :=
      sum_congr rfl fun n _ => by
        rw [(lv_props gp n).2.2.1]
        have b0 : b 0 = 2/7 := by simp [b]
        rw [b0]; rfl
    simp only [hP]
    rw [e, div_le_iff₀ Mr]
    have e2 : (log 7/4 - 3/16 + log 49/M) * M = M * (log 7/4 - 3/16) + log 49 := by field_simp
    linarith
  have P1 : P 1 ≤ log 7/4 + (7 + log 49)/M := by
    have h := anti_from (f := fun t => P t - (3/16 + 7/M) * t)
      (f' := fun t => P' t - (3/16 + 7/M) * 1) le_rfl zero_le_one
      (fun t t0 => (Pd t t0).sub ((hasDerivAt_id t).const_mul _).hasDerivWithinAt)
      (fun t t0 => by
        have p := P'le t t0
        have q : (S t - ((M:ℝ)+1) * b t)/(2*M) ≤ 3/16 + 7/M := by
          rw [div_le_iff₀ (by positivity)]
          have e : (3/16 + 7/(M:ℝ)) * (2*M) = M * (3/8) + 14 := by field_simp; ring
          have := bal t t0
          linarith
        linarith)
    simp only [mul_one, mul_zero, sub_zero] at h
    have e : (7 + log 49)/(M:ℝ) = 7/M + log 49/M := add_div _ _ _
    linarith
  -- [1,T]: P L decreases
  have Lpos : ∀ t, 0 ≤ t → 0 < Lg t := fun t t0 => by
    have := b_pos t0
    exact log_pos (by rw [lt_div_iff₀ this]; have := b_lt_a t0; linarith)
  have Ld : ∀ t, 0 ≤ t → HasDerivAt Lg (-(a t - b t)/2) t := by
    intro t t0
    have ap : a t ≠ 0 := ((b_pos t0).trans (b_lt_a t0)).ne'
    have bp := (b_pos t0).ne'
    refine (((ad t t0).div (bd t t0) bp).log (div_ne_zero ap bp)).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp; ring
  have ch : ∀ t, 0 ≤ t → S t - ((M:ℝ)+1) * b t ≤ (a t - b t)/Lg t * (M * P t) := by
    intro t t0
    have one : ∀ n ∈ range (M+1), lv gm n t - b t ≤ (a t - b t)/Lg t * log (lv gm n t / b t) := by
      intro n hn
      rw [Finset.mem_range] at hn
      exact chord (b_pos t0) (b_lt_a t0) (low n (by omega) t t0) (top n t t0)
    have s := sum_le_sum one
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at s
    have e : (M:ℝ) * P t = ∑ n ∈ range (M+1), log (lv gm n t / b t) := by
      simp only [hP]; field_simp
    rw [e]
    push_cast at s
    exact s
  have PL : P T * Lg T ≤ P 1 * Lg 1 := by
    refine anti_from (f := fun t => P t * Lg t) (f' := fun t => P' t * Lg t + P t * (-(a t - b t)/2))
      zero_le_one T1 (fun t t0 => (Pd t t0).mul (Ld t t0).hasDerivWithinAt) (fun t t1 => ?_)
    have t0 : 0 ≤ t := by linarith
    have L0 := Lpos t t0
    have p := P'le t t0
    have q : (S t - ((M:ℝ)+1) * b t)/(2*M) ≤ (a t - b t)/Lg t * P t/2 := by
      rw [div_le_iff₀ (by positivity)]
      have e : (a t - b t)/Lg t * P t/2 * (2*M) = (a t - b t)/Lg t * (M * P t) := by ring
      rw [e]; exact ch t t0
    have m := mul_le_mul_of_nonneg_right (p.trans q) L0.le
    have e : (a t - b t)/Lg t * P t/2 * Lg t = (a t - b t) * P t/2 := by
      have := L0.ne'
      field_simp
    linarith
  have L1 : Lg 1 = log 7 := by
    unfold Lg a b; norm_num
  have L0 := Lpos T T0
  have l7 : 0 ≤ log 7 := log_nonneg (by norm_num)
  have PT : P T ≤ (log 7/4 + (7 + log 49)/M) * log 7/Lg T := by
    rw [le_div_iff₀ L0]
    rw [L1] at PL
    exact PL.trans (mul_le_mul_of_nonneg_right P1 l7)
  have ab : 0 ≤ (a T - b T)/Lg T := div_nonneg (sub_nonneg.2 (b_lt_a T0).le) L0.le
  have fin : S T - ((M:ℝ)+1) * b T ≤ (a T - b T)/Lg T * (M * ((log 7/4 + (7 + log 49)/M) * log 7/Lg T)) :=
    (ch T T0).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left PT Mr.le) ab)
  show S T/M ≤ _
  rw [div_le_iff₀ Mr]
  have e : (b T + (a T - b T) * Y T + Cst T/M) * M
      = ((M:ℝ)+1) * b T + (a T - b T)/Lg T * (M * ((log 7/4 + (7 + log 49)/M) * log 7/Lg T)) := by
    unfold Y Cst
    have := L0.ne'
    field_simp
    ring
  linarith

/-! ## 8. Existence and uniqueness for the Nash system -/

lemma oth_le (x : Fin N → Bool) (i : Fin N) : oth x i ≤ N-1 := by
  unfold oth
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

lemma oth_update_self (x : Fin N → Bool) (i : Fin N) (s : Bool) : oth (Function.update x i s) i = oth x i := by
  unfold oth
  congr 1
  refine filter_congr fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

lemma oth_both {x : Fin N → Bool} {i j : Fin N} (hi : x i = true) (hj : x j = true) : oth x j = oth x i := by
  have e : ∀ k : Fin N, x k = true → oth x k + 1 = (univ.filter fun l => x l = true).card := by
    intro k hk
    unfold oth
    rw [filter_erase, card_erase_add_one]
    simp [hk]
  have := e i hi
  have := e j hj
  omega

lemma oth_flip_true {x : Fin N → Bool} {i j : Fin N} (h : j ≠ i) (hj : x j = true) :
    oth (flip' x j) i = oth x i - 1 := by
  unfold oth flip'
  have e : ((univ.erase i).filter fun k => Function.update x j (!x j) k = true)
      = ((univ.erase i).filter fun k => x k = true).erase j := by
    ext k
    by_cases hk : k = j
    · subst hk; simp [hj]
    · simp [hk, Function.update_of_ne hk]
  rw [e, card_erase_of_mem (by simp [h, hj])]

/-- the symmetric solution -/
noncomputable def sol (gm : ℕ → ℝ) : Fin N → (Fin N → Bool) → ℝ → ℝ :=
  fun i x t => if x i then lv gm (oth x i) t else 0

lemma sol_nash {gm : ℕ → ℝ} (gp : ∀ n, 0 < gm n) (hg : ∀ n : ℕ, gm n = g ((n:ℝ)/((N:ℝ)-1))) (T : ℝ) :
    NashSys T (sol gm : Fin N → (Fin N → Bool) → ℝ → ℝ) := by
  have fs : ∀ (x : Fin N → Bool) (j : Fin N), flip' x j j = !x j := fun x j => by simp [flip']
  have fo : ∀ (x : Fin N → Bool) (i j : Fin N), j ≠ i → flip' x j i = x i := fun x i j h => by
    simp [flip', Function.update_of_ne h.symm]
  constructor
  · intro i x t ht
    have t0 := ht.1
    have pos : ∀ n, 0 < lv gm n t := fun n => (lv_props gp n).2.1 t
    by_cases hi : x i = true
    · set n := oth x i with hn
      have own : rate (sol gm) i x t = lv gm n t := by
        unfold rate sol
        rw [fs, hi]
        simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false, sub_zero, ← hn]
        exact max_eq_left (pos n).le
      have others : ∀ j ∈ univ.erase i, rate (sol gm) j x t * (sol gm i (flip' x j) t - sol gm i x t)
          = if x j = true then lv gm n t * (lv gm (n-1) t - lv gm n t) else 0 := by
        intro j hj
        have ji := ne_of_mem_erase hj
        by_cases hx : x j = true
        · rw [if_pos hx]
          have r : rate (sol gm) j x t = lv gm n t := by
            unfold rate sol
            rw [fs, hx]
            simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false, sub_zero]
            rw [oth_both hi hx, ← hn]
            exact max_eq_left (pos n).le
          have d : sol gm i (flip' x j) t - sol gm i x t = lv gm (n-1) t - lv gm n t := by
            unfold sol
            rw [fo x i j ji, hi, oth_flip_true ji hx, ← hn]
            simp
          rw [r, d]
        · rw [if_neg hx]
          have xf : x j = false := by simpa using hx
          have r : rate (sol gm) j x t = 0 := by
            unfold rate sol
            rw [fs, xf]
            simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, zero_sub]
            exact max_eq_right (neg_nonpos.2 (pos _).le)
          rw [r, zero_mul]
      have S : ∑ j ∈ univ.erase i, rate (sol gm) j x t * (sol gm i (flip' x j) t - sol gm i x t)
          = (n:ℝ) * (lv gm n t * (lv gm (n-1) t - lv gm n t)) := by
        rw [sum_congr rfl others, ← sum_filter, sum_const, nsmul_eq_mul]
        rfl
      have f : sol gm i x = lv gm n := by
        funext s; simp only [sol, hi, if_true, ← hn]
      rw [own, S, f]
      refine (((lv_props gp n).2.2.2 t t0).mono Icc_subset_Ici_self).congr_deriv ?_
      ring
    · have xf : x i = false := by simpa using hi
      have z : ∀ y : Fin N → Bool, y i = false → sol gm i y = fun _ => 0 := by
        intro y hy; funext s; simp [sol, hy]
      have own : rate (sol gm) i x t = 0 := by
        unfold rate
        rw [z x xf]
        unfold sol
        rw [fs, xf]
        simp only [Bool.not_false, if_true, zero_sub]
        exact max_eq_right (neg_nonpos.2 (pos _).le)
      have others : ∑ j ∈ univ.erase i, rate (sol gm) j x t * (sol gm i (flip' x j) t - sol gm i x t) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rw [z x xf, z (flip' x j) (by rw [fo x i j (ne_of_mem_erase hj)]; exact xf)]
        simp
      rw [own, others, z x xf]
      simpa using (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt
  · intro i x
    unfold sol term
    rw [(lv_props gp _).2.2.1, hg]

/-- bounded and Lipschitz on a set -/
def BL {E : Type*} [NormedAddCommGroup E] (s : Set E) (f : E → ℝ) : Prop :=
  (∃ C, 0 ≤ C ∧ ∀ y ∈ s, |f y| ≤ C) ∧ ∃ K, 0 ≤ K ∧ ∀ y ∈ s, ∀ z ∈ s, |f y - f z| ≤ K * ‖y - z‖

namespace BL
variable {E : Type*} [NormedAddCommGroup E] {s : Set E} {f f' : E → ℝ}

lemma add (h : BL s f) (h' : BL s f') : BL s (fun y => f y + f' y) := by
  obtain ⟨⟨C, C0, hC⟩, K, K0, hK⟩ := h
  obtain ⟨⟨C', C0', hC'⟩, K', K0', hK'⟩ := h'
  refine ⟨⟨C + C', by linarith, fun y hy => (abs_add_le _ _).trans (add_le_add (hC y hy) (hC' y hy))⟩,
    K + K', by linarith, fun y hy z hz => ?_⟩
  rw [show f y + f' y - (f z + f' z) = (f y - f z) + (f' y - f' z) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hK y hy z hz) (hK' y hy z hz))

lemma mul (h : BL s f) (h' : BL s f') : BL s (fun y => f y * f' y) := by
  obtain ⟨⟨C, C0, hC⟩, K, K0, hK⟩ := h
  obtain ⟨⟨C', C0', hC'⟩, K', K0', hK'⟩ := h'
  refine ⟨⟨C * C', mul_nonneg C0 C0', fun y hy => by
    rw [abs_mul]; exact mul_le_mul (hC y hy) (hC' y hy) (abs_nonneg _) C0⟩,
    C * K' + C' * K, add_nonneg (mul_nonneg C0 K0') (mul_nonneg C0' K0), fun y hy z hz => ?_⟩
  rw [show f y * f' y - f z * f' z = f y * (f' y - f' z) + f' z * (f y - f z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have p := mul_le_mul (hC y hy) (hK' y hy z hz) (abs_nonneg _) C0
  have q := mul_le_mul (hC' z hz) (hK y hy z hz) (abs_nonneg _) C0'
  linarith

lemma const (c : ℝ) : BL s (fun _ => c) :=
  ⟨⟨|c|, abs_nonneg _, fun _ _ => le_rfl⟩, 0, le_rfl, fun _ _ _ _ => by simp⟩

lemma sub (h : BL s f) (h' : BL s f') : BL s (fun y => f y - f' y) := by
  have := h.add ((const (-1)).mul h')
  simpa only [neg_one_mul, ← sub_eq_add_neg] using this

lemma max0 (h : BL s f) : BL s (fun y => max (f y) 0) := by
  obtain ⟨⟨C, C0, hC⟩, K, K0, hK⟩ := h
  refine ⟨⟨C, C0, fun y hy => ?_⟩, K, K0, fun y hy z hz => ?_⟩
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hC y hy)) C0
  · exact (abs_max_sub_max_le_abs _ _ _).trans (hK y hy z hz)

lemma sum {ι : Type*} (t : Finset ι) {F : ι → E → ℝ} (h : ∀ i ∈ t, BL s (F i)) :
    BL s (fun y => ∑ i ∈ t, F i y) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using const (s := s) 0
  | insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end BL

theorem nash_unique {T : ℝ} {v v' : Fin N → (Fin N → Bool) → ℝ → ℝ}
    (h : NashSys T v) (h' : NashSys T v') : ∀ i x, ∀ t ∈ Icc 0 T, v i x t = v' i x t := by
  set I := Fin N × (Fin N → Bool)
  have bnd : ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys T v →
      ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ‖(fun q : I => v q.1 q.2 t)‖ ≤ B := by
    intro v h
    have c : ContinuousOn (fun t => fun q : I => v q.1 q.2 t) (Icc 0 T) :=
      continuousOn_pi.2 fun q t ht => (h.eq q.1 q.2 t ht).continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn c
    exact ⟨max C 0, le_max_right _ _, fun t ht => (hC t ht).trans (le_max_left _ _)⟩
  obtain ⟨B, B0, hB⟩ := bnd v h
  obtain ⟨B', B0', hB'⟩ := bnd v' h'
  set S : Set (I → ℝ) := Metric.closedBall 0 (B + B') with hS
  set F : (I → ℝ) → (I → ℝ) := fun y q =>
    (-1/2) * (max (y (q.1, q.2) - y (q.1, flip' q.2 q.1)) 0 * max (y (q.1, q.2) - y (q.1, flip' q.2 q.1)) 0)
      + ∑ j ∈ univ.erase q.1, max (y (j, q.2) - y (j, flip' q.2 j)) 0
        * (y (q.1, flip' q.2 j) - y (q.1, q.2)) with hF
  have coord : ∀ p : I, BL S (fun y => y p) := by
    intro p
    refine ⟨⟨B + B', by linarith, fun y hy => ?_⟩, 1, zero_le_one, fun y _ z _ => ?_⟩
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm y p).trans (by simpa [hS] using hy)
    · rw [one_mul, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (y - z) p
  have hBL : ∀ q, BL S (fun y => F y q) := fun q =>
    ((BL.const _).mul (((coord _).sub (coord _)).max0.mul ((coord _).sub (coord _)).max0)).add
      (BL.sum _ fun j _ => ((coord _).sub (coord _)).max0.mul ((coord _).sub (coord _)))
  choose K K0 hK using fun q => (hBL q).2
  have lip : LipschitzOnWith (∑ q, K q).toNNReal F S := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have s0 : 0 ≤ ∑ q, K q := sum_nonneg fun q _ => K0 q
    rw [Real.coe_toNNReal _ s0, dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg s0 (norm_nonneg _))).2 fun q => ?_
    rw [Real.norm_eq_abs]
    refine (hK q y hy z hz).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact single_le_sum (f := K) (fun q _ => K0 q) (mem_univ q)
  have d : ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys T v → (∀ t ∈ Icc 0 T, (fun q : I => v q.1 q.2 t) ∈ S) →
      ContinuousOn (fun t => fun q : I => v q.1 q.2 t) (Icc 0 T) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => fun q : I => v q.1 q.2 t) (F (fun q => v q.1 q.2 t)) (Ici t) t) ∧
      ∀ t ∈ Ico 0 T, (fun q : I => v q.1 q.2 t) ∈ S := by
    intro v h mem
    have h1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => fun q : I => v q.1 q.2 t)
        (F (fun q => v q.1 q.2 t)) (Icc 0 T) t := by
      intro t ht
      refine hasDerivWithinAt_pi.2 fun q => (h.eq q.1 q.2 t ht).congr_deriv ?_
      simp only [hF, rate]; ring
    exact ⟨fun t ht => (h1 t ht).continuousWithinAt,
      fun t ht => (h1 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht),
      fun t ht => mem t (Ico_subset_Icc_self ht)⟩
  have m := d v h fun t ht => by
    simpa [hS] using (hB t ht).trans (by linarith)
  have m' := d v' h' fun t ht => by
    simpa [hS] using (hB' t ht).trans (by linarith)
  have eq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => S) (a := 0) (b := T)
    (fun _ _ => lip) m.1 m.2.1 m.2.2 m'.1 m'.2.1 m'.2.2
    (by funext q; rw [h.init, h'.init])
  intro i x t ht
  exact congrFun (eq ht) (i, x)

/-! ## 9. Integrals -/

/-- the integral of a step function on the grid of mesh 1/N -/
lemma step_int (f : ℕ → ℝ) {N : ℕ} (N0 : 0 < N) :
    IntervalIntegrable (fun n : ℝ => f ⌊n * N⌋₊) volume 0 1 ∧
    ∫ n in (0:ℝ)..1, f ⌊n * N⌋₊ = (∑ k ∈ range N, f k)/N := by
  have Nr : (0:ℝ) < N := by exact_mod_cast N0
  set c : ℕ → ℝ := fun k => (k:ℝ)/N with hc
  have cm : ∀ k, c k ≤ c (k+1) := fun k =>
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) Nr.le
  have ae : ∀ k, ∀ᵐ n : ℝ, n ∈ uIoc (c k) (c (k+1)) → f ⌊n * N⌋₊ = f k := by
    intro k
    have ne : ∀ᵐ n : ℝ, n ≠ c (k+1) := (Set.countable_singleton (c (k+1))).ae_notMem _
    filter_upwards [ne] with n hn hm
    rw [uIoc_of_le (cm k)] at hm
    have lt : n < c (k+1) := lt_of_le_of_ne hm.2 hn
    have l : (k:ℝ) < n * N := by
      have := hm.1; simp only [hc] at this; rwa [div_lt_iff₀ Nr] at this
    have u : n * N < k+1 := by
      simp only [hc] at lt; rw [lt_div_iff₀ Nr] at lt; exact_mod_cast lt
    have e : ⌊n * N⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) l.le)).2 ⟨l.le, u⟩
    rw [e]
  have part : ∀ k, IntervalIntegrable (fun n : ℝ => f ⌊n * N⌋₊) volume (c k) (c (k+1))
      ∧ ∫ n in (c k)..(c (k+1)), f ⌊n * N⌋₊ = f k/N := by
    intro k
    constructor
    · refine (intervalIntegrable_const (c := f k)).congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae k] with n hn hm
      rw [hn hm]
    · rw [intervalIntegral.integral_congr_ae (ae k), intervalIntegral.integral_const, smul_eq_mul]
      simp only [hc]; push_cast; ring
  have c0 : c 0 = 0 := by simp [hc]
  have cN : c N = 1 := by simp only [hc]; exact div_self Nr.ne'
  constructor
  · have := IntervalIntegrable.trans_iterate (a := c) (n := N) fun k _ => (part k).1
    rwa [c0, cN] at this
  · have := intervalIntegral.sum_integral_adjacent_intervals (a := c) (n := N) (μ := volume)
      (f := fun n : ℝ => f ⌊n * N⌋₊) fun k _ => (part k).1
    rw [c0, cN] at this
    rw [← this, sum_div]
    exact sum_congr rfl fun k _ => (part k).2

lemma ux_anti {T : ℝ} (T0 : 0 ≤ T) : Antitone (ux T) := by
  intro x y h
  unfold ux
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt h h1) h2
  · exact (b_lt_a T0).le
  · exact le_rfl

lemma int_ux {T : ℝ} (T0 : 0 ≤ T) (X1 : X T ≤ 1) : ∫ x in (0:ℝ)..1, ux T x = b T + 3/8 := by
  have Xp := X_pos T0
  have e1 : ∀ᵐ x : ℝ, x ∈ uIoc 0 (X T) → ux T x = a T := by
    have ae : ∀ᵐ x : ℝ, x ≠ X T := (Set.countable_singleton (X T)).ae_notMem _
    filter_upwards [ae] with x hx hm
    rw [uIoc_of_le Xp.le] at hm
    rw [ux, if_pos (lt_of_le_of_ne hm.2 hx)]
  have e2 : ∀ᵐ x : ℝ, x ∈ uIoc (X T) 1 → ux T x = b T := by
    refine Eventually.of_forall fun x hm => ?_
    rw [uIoc_of_le X1] at hm
    rw [ux, if_neg (not_lt.2 hm.1.le)]
  have i : ∀ u v : ℝ, IntervalIntegrable (ux T) volume u v := fun u v => (ux_anti T0).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 (X T)) (i (X T) 1),
    intervalIntegral.integral_congr_ae e1, intervalIntegral.integral_congr_ae e2,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  have := a_sub_b T0
  linarith

/-! ## 10. The numbers at T = 3 -/

lemma log_series {x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) :
    |(∑ i ∈ range 6, x^(i+1)/((i:ℝ)+1)) + log (1-x)| ≤ x^7/(1-x) := by
  have h := abs_log_sub_add_sum_range_le (x := x) (by rwa [abs_of_nonneg x0]) 6
  rwa [abs_of_nonneg x0] at h

lemma numbers : b 3 + (a 3 - b 3) * Y 3 + Cst 3/1000 ≤ 23/40 - 59/1000 := by
  have a3 : a 3 = 7/11 := by unfold a; norm_num
  have b3 : b 3 = 1/5 := by unfold b; norm_num
  have l2l := Real.log_two_gt_d9
  have l2u := Real.log_two_lt_d9
  have l7 : 19458/10000 ≤ log 7 ∧ log 7 ≤ 19461/10000 := by
    have e : log 7 = 3 * log 2 + log (1 - 1/8) := by
      rw [show (7:ℝ) = 2^3 * (1 - 1/8) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
      norm_num
    have s := abs_le.1 (log_series (x := 1/8) (by norm_num) (by norm_num))
    simp only [sum_range_succ, sum_range_zero] at s
    norm_num at s
    norm_num at e
    constructor <;> linarith [s.1, s.2]
  have lL : 11573/10000 ≤ log (35/11) ∧ log (35/11) ≤ 11576/10000 := by
    have e : log (35/11) = 2 * log 2 + log (1 - 9/44) := by
      rw [show (35/11:ℝ) = 2^2 * (1 - 9/44) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
      norm_num
    have s := abs_le.1 (log_series (x := 9/44) (by norm_num) (by norm_num))
    simp only [sum_range_succ, sum_range_zero] at s
    norm_num at s
    norm_num at e
    constructor <;> linarith [s.1, s.2]
  have Lg3 : Lg 3 = log (35/11) := by unfold Lg; rw [a3, b3]; norm_num
  have l49 : log 49 = 2 * log 7 := by
    rw [show (49:ℝ) = 7^2 by norm_num, log_pow]; norm_num
  set p := log 7 with hp
  set q := log (35/11) with hq
  have q0 : 0 < q := by linarith [lL.1]
  have p0 : 0 < p := by linarith [l7.1]
  have r : p/q ≤ 16817/10000 := by
    rw [div_le_iff₀ q0]; linarith [lL.1, l7.2]
  have r0 : 0 ≤ p/q := div_nonneg p0.le q0.le
  have r2 : (p/q)^2 ≤ 2.829 := by
    have := pow_le_pow_left₀ r0 r 2
    norm_num at this ⊢; linarith
  have w : (7 + 2*p)/p ≤ 5.598 := by
    rw [div_le_iff₀ p0]; linarith [l7.1]
  have w0 : 0 ≤ (7 + 2*p)/p := div_nonneg (by linarith) p0.le
  have Y3 : Y 3 = (p/q)^2/4 := by unfold Y; rw [Lg3]
  have C3 : Cst 3 = 1/5 + (7/11 - 1/5) * ((p/q)^2 * ((7 + 2*p)/p)) := by
    unfold Cst
    rw [a3, b3, Lg3, l49, ← hp]
    have := p0.ne'
    have := q0.ne'
    field_simp
  have m := mul_le_mul r2 w w0 (by norm_num)
  rw [a3, b3, Y3, C3]
  linarith

/-! ## 11. The theorem -/

/-- V^0 - V^1 of player j at time to go T, read in the configuration cfg n (n others in state 0) -/
def Z (v : Fin N → (Fin N → Bool) → ℝ → ℝ) (T : ℝ) (j : Fin N) (cfg : ℕ → Fin N → Bool) (n : ℕ) : ℝ :=
  v j (Function.update (cfg n) j true) T - v j (Function.update (cfg n) j false) T

/-- there is a configuration with n others in state 0 for every n < N, so the statements are not empty -/
lemma cfg_exists (j : Fin N) : ∃ cfg : ℕ → Fin N → Bool, ∀ k < N, oth (cfg k) j = k := by
  have one : ∀ k, k < N → ∃ x : Fin N → Bool, oth x j = k := by
    intro k hk
    have : k ≤ (univ.erase j).card := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
    obtain ⟨s, hs, c⟩ := exists_subset_card_eq this
    refine ⟨fun l => decide (l ∈ s), ?_⟩
    unfold oth
    rw [← c]
    congr 1
    ext l
    simp only [mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
  refine ⟨fun k => if h : k < N then (one k h).choose else fun _ => false, fun k hk => ?_⟩
  simp only [dif_pos hk]
  exact (one k hk).choose_spec

/-- every solution of the Nash system gives the reduced system -/
lemma Z_eq {M : ℕ} (M0 : 0 < M) {T : ℝ} (T0 : 0 ≤ T) {v : Fin (M+1) → (Fin (M+1) → Bool) → ℝ → ℝ}
    (hv : NashSys T v) (j : Fin (M+1)) (cfg : ℕ → Fin (M+1) → Bool) (hcfg : ∀ k < M+1, oth (cfg k) j = k) :
    ∀ n < M+1, Z v T j cfg n = lv (fun n : ℕ => g ((n:ℝ)/M)) n T := by
  have NM : (((M+1 : ℕ)):ℝ) - 1 = M := by push_cast; ring
  have gp : ∀ n : ℕ, 0 < g ((n:ℝ)/M) := fun n => g_pos _
  have sv : NashSys T (sol (fun n : ℕ => g ((n:ℝ)/M)) : Fin (M+1) → (Fin (M+1) → Bool) → ℝ → ℝ) :=
    sol_nash gp (fun n => by rw [NM]) T
  have TT : T ∈ Icc 0 T := ⟨T0, le_rfl⟩
  intro n hn
  unfold Z
  rw [nash_unique hv sv j _ T TT, nash_unique hv sv j _ T TT]
  unfold sol
  rw [Function.update_self, Function.update_self, oth_update_self, hcfg n hn]
  simp

/-- **The bound on the finite game, for every horizon T >= 1 and every M >= 1** (N = M+1 players). -/
theorem game_bound {M : ℕ} (M0 : 0 < M) {T : ℝ} (T1 : 1 ≤ T) {v : Fin (M+1) → (Fin (M+1) → Bool) → ℝ → ℝ}
    (hv : NashSys T v) (j : Fin (M+1)) (cfg : ℕ → Fin (M+1) → Bool) (hcfg : ∀ k < M+1, oth (cfg k) j = k) :
    (∑ n ∈ range (M+1), Z v T j cfg n)/M ≤ b T + (a T - b T) * Y T + Cst T/M := by
  rw [sum_congr rfl (fun n hn => Z_eq M0 (by linarith) hv j cfg hcfg n (mem_range.1 hn))]
  exact mean_bound M0 T1

/-- **Main theorem**, horizon 3, N = M+1 players with M >= 1000. Z n = V^0 - V^1 with n others in state 0. -/
theorem exit_main (M : ℕ) (hM : 1000 ≤ M) :
    (∃ v : Fin (M+1) → (Fin (M+1) → Bool) → ℝ → ℝ, NashSys 3 v) ∧
    (∀ v v' : Fin (M+1) → (Fin (M+1) → Bool) → ℝ → ℝ, NashSys 3 v → NashSys 3 v' →
      ∀ i x, ∀ t ∈ Icc (0:ℝ) 3, v i x t = v' i x t) ∧
    uval 3 1 - uval 3 0 = 23/40 ∧
    ∀ v : Fin (M+1) → (Fin (M+1) → Bool) → ℝ → ℝ, NashSys 3 v →
      ∀ (j : Fin (M+1)) (cfg : ℕ → Fin (M+1) → Bool), (∀ k < M+1, oth (cfg k) j = k) →
        (∑ n ∈ range (M+1), Z v 3 j cfg n)/M ≤ 23/40 - 59/1000 ∧
        59/1000 ≤ (∑ n ∈ range (M+1), |Z v 3 j cfg n - ux 3 ((n:ℝ)/M)|)/M ∧
        59/1000 ≤ ∫ x in (0:ℝ)..1, |Z v 3 j cfg ⌊x * ((M:ℝ)+1)⌋₊ - deriv (uval 3) x| := by
  have M0 : 0 < M := by omega
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have Nr : (0:ℝ) < (M:ℝ)+1 := by positivity
  have NM : (((M+1 : ℕ)):ℝ) - 1 = M := by push_cast; ring
  have T0 : (0:ℝ) ≤ 3 := by norm_num
  have T1 : (1:ℝ) ≤ 3 := by norm_num
  have gp : ∀ n : ℕ, 0 < g ((n:ℝ)/M) := fun n => g_pos _
  have X1 : X 3 ≤ 1 := by unfold X; norm_num
  have b3 : b 3 = 1/5 := by unfold b; norm_num
  have Iu : ∫ x in (0:ℝ)..1, ux 3 x = 23/40 := by rw [int_ux T0 X1, b3]; norm_num
  have U : uval 3 1 - uval 3 0 = 23/40 := by
    have u1 := (potential T1 zero_le_one le_rfl).csInf_eq
    have u0 := (potential T1 le_rfl zero_le_one).csInf_eq
    have a3 : a 3 = 7/11 := by unfold a; norm_num
    unfold uval
    rw [u1, u0, a3, b3]; norm_num
  refine ⟨⟨_, sol_nash gp (fun n => by rw [NM]) 3⟩, fun v v' h h' => nash_unique h h', U, ?_⟩
  intro v hv j cfg hcfg
  have Zl := Z_eq M0 T0 hv j cfg hcfg
  have Z0 : ∀ n < M+1, 0 ≤ Z v 3 j cfg n := fun n hn => by
    rw [Zl n hn]; exact ((lv_props gp n).2.1 _).le
  have mean : (∑ n ∈ range (M+1), Z v 3 j cfg n)/M ≤ 23/40 - 59/1000 := by
    refine (game_bound M0 T1 hv j cfg hcfg).trans (le_trans ?_ numbers)
    have C0 : 0 ≤ Cst 3 := by
      have bp := b_pos T0
      have ab := b_lt_a T0
      have p : 0 ≤ log 7 := log_nonneg (by norm_num)
      have q : 0 ≤ log 49 := log_nonneg (by norm_num)
      unfold Cst
      exact add_nonneg bp.le (div_nonneg (mul_nonneg (mul_nonneg (by linarith) p) (by linarith)) (sq_nonneg _))
    have : Cst 3/M ≤ Cst 3/1000 :=
      div_le_div_of_nonneg_left C0 (by norm_num) (by exact_mod_cast hM)
    linarith
  have mean' := mean
  rw [div_le_iff₀ Mr] at mean'
  refine ⟨mean, ?_, ?_⟩
  · have low : (M:ℝ) * (23/40) ≤ ∑ n ∈ range (M+1), ux 3 ((n:ℝ)/M) := by
      have h : AntitoneOn (fun u => ux 3 (u/M)) (Icc 0 (0 + (M:ℝ))) := fun x _ y _ xy =>
        ux_anti T0 (div_le_div_of_nonneg_right xy Mr.le)
      have s := h.integral_le_sum
      rw [zero_add, intervalIntegral.integral_comp_div (ux 3) Mr.ne', zero_div, div_self Mr.ne',
        smul_eq_mul, Iu] at s
      simp only [zero_add] at s
      have last : 0 ≤ ux 3 ((M:ℝ)/M) := by
        unfold ux; split
        · exact ((b_pos T0).trans (b_lt_a T0)).le
        · exact (b_pos T0).le
      rw [sum_range_succ]; linarith
    have t : ∑ n ∈ range (M+1), ux 3 ((n:ℝ)/M) - ∑ n ∈ range (M+1), Z v 3 j cfg n
        ≤ ∑ n ∈ range (M+1), |Z v 3 j cfg n - ux 3 ((n:ℝ)/M)| := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun n _ => ?_
      rw [abs_sub_comm]; exact le_abs_self _
    rw [le_div_iff₀ Mr]
    linarith
  · have sa := step_int (fun n => lv (fun n : ℕ => g ((n:ℝ)/M)) n 3) (N := M+1) (by omega)
    have cast : (((M+1 : ℕ)):ℝ) = (M:ℝ)+1 := by push_cast; ring
    rw [cast] at sa
    have ua : IntervalIntegrable (ux 3) volume 0 1 := (ux_anti T0).intervalIntegrable
    have ae : ∀ᵐ x : ℝ, x ∈ uIoc (0:ℝ) 1 → |lv (fun n : ℕ => g ((n:ℝ)/M)) ⌊x * ((M:ℝ)+1)⌋₊ 3 - ux 3 x|
        = |Z v 3 j cfg ⌊x * ((M:ℝ)+1)⌋₊ - deriv (uval 3) x| := by
      have n1 : ∀ᵐ x : ℝ, x ≠ 1 := (Set.countable_singleton (1:ℝ)).ae_notMem _
      have nX : ∀ᵐ x : ℝ, x ≠ X 3 := (Set.countable_singleton (X 3)).ae_notMem _
      filter_upwards [n1, nX] with x h1 hX hm
      rw [uIoc_of_le zero_le_one] at hm
      have x1 : x < 1 := lt_of_le_of_ne hm.2 h1
      have fl : ⌊x * ((M:ℝ)+1)⌋₊ < M+1 := by
        rw [Nat.floor_lt (mul_nonneg hm.1.le Nr.le), cast]
        have := mul_lt_mul_of_pos_right x1 Nr
        linarith
      rw [Zl _ fl, (uval_deriv T1 hm.1 x1 hX).deriv]
    rw [← intervalIntegral.integral_congr_ae ae]
    have mono : ∫ x in (0:ℝ)..1, (ux 3 x - lv (fun n : ℕ => g ((n:ℝ)/M)) ⌊x * ((M:ℝ)+1)⌋₊ 3)
        ≤ ∫ x in (0:ℝ)..1, |lv (fun n : ℕ => g ((n:ℝ)/M)) ⌊x * ((M:ℝ)+1)⌋₊ 3 - ux 3 x| := by
      refine intervalIntegral.integral_mono_on zero_le_one (ua.sub sa.1) (sa.1.sub ua).abs fun x _ => ?_
      rw [abs_sub_comm]; exact le_abs_self _
    refine le_trans ?_ mono
    rw [intervalIntegral.integral_sub ua sa.1, sa.2, Iu]
    have e : ∑ n ∈ range (M+1), lv (fun n : ℕ => g ((n:ℝ)/M)) n 3 = ∑ n ∈ range (M+1), Z v 3 j cfg n :=
      sum_congr rfl fun n hn => (Zl n (mem_range.1 hn)).symm
    have q : (∑ n ∈ range (M+1), lv (fun n : ℕ => g ((n:ℝ)/M)) n 3)/((M:ℝ)+1) ≤ 23/40 - 59/1000 := by
      rw [e, div_le_iff₀ Nr]
      linarith
    linarith

end Exit

#print axioms Exit.potential
#print axioms Exit.uval_deriv
#print axioms Exit.game_bound
#print axioms Exit.exit_main
