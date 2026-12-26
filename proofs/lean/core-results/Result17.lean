/-
Result 17: A mistake can come back with no new cause, if a few believers hold
out longer than what the high price has built.

Source:
  wave218-big-results/core-lean/sources/result-17-mistake-returns-no-new-cause.html
  monograph/how-long/background/what-ends-a-mistake-that-feeds-itself/main.tex
  Theorem 5.1 (en:thm:pause, eq. en:eq:pause, en:eq:FV, en:eq:e) and boundary en:thm:no.

Formalization status:
  Self-contained Lean 4.36 / Mathlib draft.
  Zero `sorry`, zero `admit`, zero `native_decide`.
  Awaits M4 `lean_slot.sh` compilation (Lean is not installed on M5).
  Verified numerically to 60 digits in `check_result17.py` / `check_result17.txt`.
-/

import Mathlib

namespace Result17

open Real Set

/-! ## 1. Model Dynamics and Zero-Error Pause Definitions -/

/-- Model parameters for the two-speed belief / stock system (`en:eq:FV`). -/
structure Params where
  p : ℝ
  beta : ℝ
  kappa : ℝ
  a1 : ℝ
  a2 : ℝ
  omega : ℝ

/-- Price error `e = max(0, F1 + F2 - V - x)` (`en:eq:e`). -/
noncomputable def priceError (F1 F2 V x : ℝ) : ℝ :=
  max 0 (F1 + F2 - V - x)

/-- Pure exponential decay `c * exp (-r * t)`. -/
noncomputable def pauseDecay (c r t : ℝ) : ℝ :=
  c * Real.exp (-r * t)

/-- Net believer push minus stock push during a zero-error pause:
`F(t) - V(t) = F1 * exp(-a1 * t) + F2 * exp(-a2 * t) - V * exp(-omega * t)`. -/
noncomputable def pauseNet (F1 F2 V a1 a2 omega t : ℝ) : ℝ :=
  pauseDecay F1 a1 t + pauseDecay F2 a2 t - pauseDecay V omega t

/-- Exact upper bound on the zero-error pause (`en:eq:pause`):
`T_pause = (1 / (omega - a2)) * ln(V / F2)`. -/
noncomputable def T_pause (omega a2 V F2 : ℝ) : ℝ :=
  (1 / (omega - a2)) * Real.log (V / F2)

/-- Full two-speed ODE system (`en:eq:FV`, `en:eq:e`) with corrector stake `x`. -/
def IsTwoSpeedSolution (par : Params) (x : ℝ → ℝ) (F1 F2 V : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt F1 ((1 - par.p) * par.beta * priceError (F1 t) (F2 t) (V t) (x t) - par.a1 * F1 t) t) ∧
  (∀ t, HasDerivAt F2 (par.p * par.beta * priceError (F1 t) (F2 t) (V t) (x t) - par.a2 * F2 t) t) ∧
  (∀ t, HasDerivAt V (par.kappa * priceError (F1 t) (F2 t) (V t) (x t) - par.omega * V t) t)

/-- Predicate stating that a zero-error pause lasts forever (`e(t) = 0` for all `t ≥ 0`). -/
def EndLasts (F1 F2 V a1 a2 omega : ℝ) : Prop :=
  ∀ t, 0 ≤ t → priceError (pauseDecay F1 a1 t) (pauseDecay F2 a2 t) (pauseDecay V omega t) 0 = 0

/-! ## 2. Exact Zero-Error Evolution and ODE Uniqueness -/

lemma pauseDecay_zero (c r : ℝ) : pauseDecay c r 0 = c := by
  simp [pauseDecay]

lemma pauseNet_zero (F1 F2 V a1 a2 omega : ℝ) :
    pauseNet F1 F2 V a1 a2 omega 0 = F1 + F2 - V := by
  simp [pauseNet, pauseDecay_zero]

lemma pauseDecay_nonneg {c : ℝ} (hc : 0 ≤ c) (r t : ℝ) : 0 ≤ pauseDecay c r t := by
  unfold pauseDecay
  exact mul_nonneg hc (Real.exp_pos _).le

lemma pauseDecay_pos {c : ℝ} (hc : 0 < c) (r t : ℝ) : 0 < pauseDecay c r t := by
  unfold pauseDecay
  exact mul_pos hc (Real.exp_pos _)

lemma hasDerivAt_pauseDecay (c r t : ℝ) :
    HasDerivAt (pauseDecay c r) (-r * pauseDecay c r t) t := by
  unfold pauseDecay
  have hlin : HasDerivAt (fun s : ℝ => -r * s) (-r) t := by
    simpa using (hasDerivAt_id t).const_mul (-r)
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t :=
    (Real.hasDerivAt_exp (-r * t)).comp t hlin
  exact (hexp.const_mul c).congr_deriv (by ring)

lemma continuous_pauseDecay (c r : ℝ) : Continuous (pauseDecay c r) := by
  unfold pauseDecay
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

lemma continuous_pauseNet (F1 F2 V a1 a2 omega : ℝ) :
    Continuous (pauseNet F1 F2 V a1 a2 omega) := by
  unfold pauseNet
  exact ((continuous_pauseDecay F1 a1).add (continuous_pauseDecay F2 a2)).sub
    (continuous_pauseDecay V omega)

/-- Any global solution of `f'(t) = -r * f(t)` equals `f(0) * exp(-r * t)`. -/
theorem linear_decay_unique {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ t, HasDerivAt f (-r * f t) t) (t : ℝ) :
    f t = pauseDecay (f 0) r t := by
  let g : ℝ → ℝ := fun s => f s * Real.exp (r * s)
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ => r * u) r s := by
      simpa using (hasDerivAt_id s).const_mul r
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (r * u)) (Real.exp (r * s) * r) s :=
      (Real.hasDerivAt_exp (r * s)).comp s hlin
    exact ((hf s).mul hexp).congr_deriv (by ring)
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have hgt : f t * Real.exp (r * t) = f 0 := by
    simpa [g] using hconst
  calc
    f t = (f t * Real.exp (r * t)) * Real.exp (-r * t) := by
      rw [mul_assoc, ← Real.exp_add]
      have h0 : r * t + -r * t = 0 := by ring
      rw [h0, Real.exp_zero, mul_one]
    _ = f 0 * Real.exp (-r * t) := by rw [hgt]
    _ = pauseDecay (f 0) r t := rfl

/-- When price error vanishes identically (`e(t) = 0`), any solution to the
two-speed ODE system decays purely exponentially. -/
theorem pause_ode_unique (par : Params) (x F1 F2 V : ℝ → ℝ)
    (hsol : IsTwoSpeedSolution par x F1 F2 V)
    (he : ∀ t, priceError (F1 t) (F2 t) (V t) (x t) = 0) (t : ℝ) :
    F1 t = pauseDecay (F1 0) par.a1 t ∧
    F2 t = pauseDecay (F2 0) par.a2 t ∧
    V t = pauseDecay (V 0) par.omega t := by
  rcases hsol with ⟨h1, h2, h3⟩
  have h1' : ∀ s, HasDerivAt F1 (-par.a1 * F1 s) s := by
    intro s
    have hs := h1 s
    rw [he s] at hs
    exact hs.congr_deriv (by ring)
  have h2' : ∀ s, HasDerivAt F2 (-par.a2 * F2 s) s := by
    intro s
    have hs := h2 s
    rw [he s] at hs
    exact hs.congr_deriv (by ring)
  have h3' : ∀ s, HasDerivAt V (-par.omega * V s) s := by
    intro s
    have hs := h3 s
    rw [he s] at hs
    exact hs.congr_deriv (by ring)
  exact ⟨linear_decay_unique h1' t, linear_decay_unique h2' t, linear_decay_unique h3' t⟩

/-- Exact net-push evolution during a zero-error pause (`e(t) = 0`). -/
theorem pause_ode_net_eq (par : Params) (x F1 F2 V : ℝ → ℝ)
    (hsol : IsTwoSpeedSolution par x F1 F2 V)
    (he : ∀ t, priceError (F1 t) (F2 t) (V t) (x t) = 0) (t : ℝ) :
    F1 t + F2 t - V t = pauseNet (F1 0) (F2 0) (V 0) par.a1 par.a2 par.omega t := by
  obtain ⟨h1, h2, h3⟩ := pause_ode_unique par x F1 F2 V hsol he t
  rw [h1, h2, h3]
  rfl

/-- Conversely, the exponential decay tuple solves the two-speed ODE whenever
the net push stays nonpositive and `x = 0`. -/
theorem pause_solution_satisfies_ode (par : Params) (F10 F20 V0 : ℝ)
    (hnonpos : ∀ t, pauseNet F10 F20 V0 par.a1 par.a2 par.omega t ≤ 0) :
    IsTwoSpeedSolution par (fun _ => 0)
      (pauseDecay F10 par.a1) (pauseDecay F20 par.a2) (pauseDecay V0 par.omega) := by
  have he : ∀ t,
      priceError (pauseDecay F10 par.a1 t) (pauseDecay F20 par.a2 t) (pauseDecay V0 par.omega t) 0 = 0 := by
    intro t
    unfold priceError
    apply max_eq_left
    have ht := hnonpos t
    unfold pauseNet at ht
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [he t]
    exact (hasDerivAt_pauseDecay F10 par.a1 t).congr_deriv (by ring)
  · intro t
    rw [he t]
    exact (hasDerivAt_pauseDecay F20 par.a2 t).congr_deriv (by ring)
  · intro t
    rw [he t]
    exact (hasDerivAt_pauseDecay V0 par.omega t).congr_deriv (by ring)

/-! ## 3. Pause Bound Properties and Exact Cancellation -/

theorem T_pause_nonneg {omega a2 V F2 : ℝ}
    (ha : a2 < omega) (hF2 : 0 < F2) (hVF : F2 ≤ V) :
    0 ≤ T_pause omega a2 V F2 := by
  unfold T_pause
  have hgap : 0 < omega - a2 := sub_pos.mpr ha
  have hratio : 1 ≤ V / F2 := (one_le_div hF2).mpr hVF
  exact mul_nonneg (div_nonneg (by norm_num) hgap.le) (Real.log_nonneg hratio)

theorem T_pause_pos {omega a2 V F2 : ℝ}
    (ha : a2 < omega) (hF2 : 0 < F2) (hVF : F2 < V) :
    0 < T_pause omega a2 V F2 := by
  unfold T_pause
  have hgap : 0 < omega - a2 := sub_pos.mpr ha
  have hratio : 1 < V / F2 := (one_lt_div hF2).mpr hVF
  exact mul_pos (div_pos (by norm_num) hgap) (Real.log_pos hratio)

/-- `exp ((omega - a2) * T_pause) = V / F2`. -/
theorem exp_gap_mul_T_pause {omega a2 V F2 : ℝ}
    (ha : a2 < omega) (hF2 : 0 < F2) (hV : 0 < V) :
    Real.exp ((omega - a2) * T_pause omega a2 V F2) = V / F2 := by
  unfold T_pause
  have hgap_ne : omega - a2 ≠ 0 := ne_of_gt (sub_pos.mpr ha)
  have harg : (omega - a2) * ((1 / (omega - a2)) * Real.log (V / F2)) = Real.log (V / F2) := by
    field_simp [hgap_ne]
  rw [harg, Real.exp_log (div_pos hV hF2)]

/-- Key cancellation at `T_pause`: `F2 * exp(-a2 * T_pause) = V * exp(-omega * T_pause)`. -/
theorem slow_eq_stock_at_T_pause {omega a2 V F2 : ℝ}
    (ha : a2 < omega) (hF2 : 0 < F2) (hV : 0 < V) :
    pauseDecay F2 a2 (T_pause omega a2 V F2) = pauseDecay V omega (T_pause omega a2 V F2) := by
  set T := T_pause omega a2 V F2
  have hexp : Real.exp ((omega - a2) * T) = V / F2 := exp_gap_mul_T_pause ha hF2 hV
  have hF2_ne : F2 ≠ 0 := ne_of_gt hF2
  have hmul : F2 * Real.exp ((omega - a2) * T) = V := by
    rw [hexp]
    field_simp [hF2_ne]
  unfold pauseDecay
  calc
    F2 * Real.exp (-a2 * T)
        = (F2 * Real.exp ((omega - a2) * T)) * Real.exp (-omega * T) := by
            rw [mul_assoc, ← Real.exp_add]
            have harg : (omega - a2) * T + -omega * T = -a2 * T := by ring
            rw [harg]
    _ = V * Real.exp (-omega * T) := by rw [hmul]

/-- Exact value of the net push at `T_pause`: the slow and stock terms cancel. -/
theorem pauseNet_at_T_pause {F1 F2 V a1 a2 omega : ℝ}
    (ha : a2 < omega) (hF2 : 0 < F2) (hV : 0 < V) :
    pauseNet F1 F2 V a1 a2 omega (T_pause omega a2 V F2) =
      pauseDecay F1 a1 (T_pause omega a2 V F2) := by
  unfold pauseNet
  rw [slow_eq_stock_at_T_pause ha hF2 hV]
  ring

/-! ## 4. Main Theorem (Result 17 / Theorem 5.1 `en:thm:pause`) and Sharpness -/

/-- At `T_pause`, the net push is nonnegative whenever `F1 ≥ 0`. -/
theorem pauseNet_nonneg_at_T_pause {F1 F2 V a1 a2 omega : ℝ}
    (ha : a2 < omega) (hF1 : 0 ≤ F1) (hF2 : 0 < F2) (hV : 0 < V) :
    0 ≤ pauseNet F1 F2 V a1 a2 omega (T_pause omega a2 V F2) := by
  rw [pauseNet_at_T_pause ha hF2 hV]
  exact pauseDecay_nonneg hF1 a1 _

/-- At `T_pause`, the net push is strictly positive whenever `F1 > 0`. -/
theorem pauseNet_pos_at_T_pause {F1 F2 V a1 a2 omega : ℝ}
    (ha : a2 < omega) (hF1 : 0 < F1) (hF2 : 0 < F2) (hV : 0 < V) :
    0 < pauseNet F1 F2 V a1 a2 omega (T_pause omega a2 V F2) := by
  rw [pauseNet_at_T_pause ha hF2 hV]
  exact pauseDecay_pos hF1 a1 _

/-- Strictly after `T_pause`, the slow believers strictly exceed the stock push. -/
theorem slow_gt_stock_after_T_pause {omega a2 V F2 t : ℝ}
    (ha : a2 < omega) (hF2 : 0 < F2) (hV : 0 < V)
    (ht : T_pause omega a2 V F2 < t) :
    pauseDecay V omega t < pauseDecay F2 a2 t := by
  have hgap : 0 < omega - a2 := sub_pos.mpr ha
  have hmul_lt : (omega - a2) * T_pause omega a2 V F2 < (omega - a2) * t :=
    mul_lt_mul_of_pos_left ht hgap
  have hexp_lt : V / F2 < Real.exp ((omega - a2) * t) := by
    rw [← exp_gap_mul_T_pause ha hF2 hV]
    exact Real.exp_lt_exp.mpr hmul_lt
  have hV_lt : V < F2 * Real.exp ((omega - a2) * t) := by
    rwa [div_lt_iff₀ hF2, mul_comm] at hexp_lt
  have hpos_exp : 0 < Real.exp (-omega * t) := Real.exp_pos _
  unfold pauseDecay
  calc
    V * Real.exp (-omega * t)
        < (F2 * Real.exp ((omega - a2) * t)) * Real.exp (-omega * t) :=
            mul_lt_mul_of_pos_right hV_lt hpos_exp
    _ = F2 * Real.exp (-a2 * t) := by
            rw [mul_assoc, ← Real.exp_add]
            have harg : (omega - a2) * t + -omega * t = -a2 * t := by ring
            rw [harg]

/-- Strictly before `T_pause`, the slow believers remain strictly below the stock push. -/
theorem slow_lt_stock_before_T_pause {omega a2 V F2 t : ℝ}
    (ha : a2 < omega) (hF2 : 0 < F2) (hV : 0 < V)
    (ht : t < T_pause omega a2 V F2) :
    pauseDecay F2 a2 t < pauseDecay V omega t := by
  have hgap : 0 < omega - a2 := sub_pos.mpr ha
  have hmul_lt : (omega - a2) * t < (omega - a2) * T_pause omega a2 V F2 :=
    mul_lt_mul_of_pos_left ht hgap
  have hexp_lt : Real.exp ((omega - a2) * t) < V / F2 := by
    rw [← exp_gap_mul_T_pause ha hF2 hV]
    exact Real.exp_lt_exp.mpr hmul_lt
  have hF2_lt : F2 * Real.exp ((omega - a2) * t) < V := by
    rwa [lt_div_iff₀ hF2, mul_comm] at hexp_lt
  have hpos_exp : 0 < Real.exp (-omega * t) := Real.exp_pos _
  unfold pauseDecay
  calc
    F2 * Real.exp (-a2 * t)
        = (F2 * Real.exp ((omega - a2) * t)) * Real.exp (-omega * t) := by
            rw [mul_assoc, ← Real.exp_add]
            have harg : (omega - a2) * t + -omega * t = -a2 * t := by ring
            rw [harg]
    _ < V * Real.exp (-omega * t) := mul_lt_mul_of_pos_right hF2_lt hpos_exp

/-- Strictly after `T_pause`, `F(t) - V(t) > 0` even when `F1 = 0`. -/
theorem pauseNet_pos_after_T_pause {F1 F2 V a1 a2 omega t : ℝ}
    (ha : a2 < omega) (hF1 : 0 ≤ F1) (hF2 : 0 < F2) (hV : 0 < V)
    (ht : T_pause omega a2 V F2 < t) :
    0 < pauseNet F1 F2 V a1 a2 omega t := by
  unfold pauseNet
  have h1 : 0 ≤ pauseDecay F1 a1 t := pauseDecay_nonneg hF1 a1 t
  have h2 : pauseDecay V omega t < pauseDecay F2 a2 t :=
    slow_gt_stock_after_T_pause ha hF2 hV ht
  linarith

/-- Main theorem (Result 17, Theorem 5.1 `en:thm:pause`):
If `a2 < omega`, `F1 ≥ 0`, `F2 > 0`, and `F1 + F2 ≤ V`, then no zero-error end
lasts: the price error is strictly positive for all `t > T_pause`, and already
at `T_pause` whenever `F1 > 0`. -/
theorem result17_no_end_lasts {F1 F2 V a1 a2 omega : ℝ}
    (ha : a2 < omega) (hF1 : 0 ≤ F1) (hF2 : 0 < F2) (hVF : F2 ≤ V) :
    (0 ≤ T_pause omega a2 V F2) ∧
    (∀ t, T_pause omega a2 V F2 < t →
      0 < priceError (pauseDecay F1 a1 t) (pauseDecay F2 a2 t) (pauseDecay V omega t) 0) ∧
    (0 < F1 →
      0 < priceError (pauseDecay F1 a1 (T_pause omega a2 V F2))
                     (pauseDecay F2 a2 (T_pause omega a2 V F2))
                     (pauseDecay V omega (T_pause omega a2 V F2)) 0) := by
  have hV : 0 < V := lt_of_lt_of_le hF2 hVF
  refine ⟨T_pause_nonneg ha hF2 hVF, ?_, ?_⟩
  · intro t ht
    unfold priceError
    have hpos := pauseNet_pos_after_T_pause (F1 := F1) (a1 := a1) ha hF1 hF2 hV ht
    unfold pauseNet at hpos
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  · intro hF1pos
    unfold priceError
    have hpos := pauseNet_pos_at_T_pause (a1 := a1) ha hF1pos hF2 hV
    unfold pauseNet at hpos
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- Sharpness when `F1 = 0`: `T_pause` is the exact return date. -/
theorem result17_sharpness_no_quick {F2 V a1 a2 omega : ℝ}
    (ha : a2 < omega) (hF2 : 0 < F2) (hV : 0 < V) :
    (∀ t, t < T_pause omega a2 V F2 → pauseNet 0 F2 V a1 a2 omega t < 0) ∧
    pauseNet 0 F2 V a1 a2 omega (T_pause omega a2 V F2) = 0 ∧
    (∀ t, T_pause omega a2 V F2 < t → 0 < pauseNet 0 F2 V a1 a2 omega t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    unfold pauseNet pauseDecay
    simp only [zero_mul, zero_add]
    have h := slow_lt_stock_before_T_pause ha hF2 hV ht
    unfold pauseDecay at h
    linarith
  · rw [pauseNet_at_T_pause ha hF2 hV]
    simp [pauseDecay]
  · intro t ht
    exact pauseNet_pos_after_T_pause ha le_rfl hF2 hV ht

/-- When `F1 > 0` and the pause starts strictly below value (`F1 + F2 < V`),
by the Intermediate Value Theorem there exists a crossing time `t* ∈ (0, T_pause)`
at which remaining belief first catches back up to the stock. -/
theorem result17_crossing_time {F1 F2 V a1 a2 omega : ℝ}
    (ha : a2 < omega) (hF1 : 0 < F1) (hF2 : 0 < F2) (hinit : F1 + F2 < V) :
    ∃ tstar, 0 < tstar ∧ tstar < T_pause omega a2 V F2 ∧
      pauseNet F1 F2 V a1 a2 omega tstar = 0 := by
  set T := T_pause omega a2 V F2
  have hVF : F2 < V := by linarith
  have hV : 0 < V := lt_trans hF2 hVF
  have hTpos : 0 < T := T_pause_pos ha hF2 hVF
  have h0 : pauseNet F1 F2 V a1 a2 omega 0 < 0 := by
    rw [pauseNet_zero]
    linarith
  have hT : 0 < pauseNet F1 F2 V a1 a2 omega T :=
    pauseNet_pos_at_T_pause ha hF1 hF2 hV
  have hcont : ContinuousOn (pauseNet F1 F2 V a1 a2 omega) (Set.Icc 0 T) :=
    (continuous_pauseNet F1 F2 V a1 a2 omega).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (pauseNet F1 F2 V a1 a2 omega 0)
                                 (pauseNet F1 F2 V a1 a2 omega T) :=
    ⟨h0.le, hT.le⟩
  obtain ⟨tstar, htmem, htz⟩ := intermediate_value_Icc hTpos.le hcont hmem
  have hne0 : tstar ≠ 0 := by
    intro h
    rw [h] at htz
    linarith
  have hneT : tstar ≠ T := by
    intro h
    rw [h] at htz
    linarith
  exact ⟨tstar, lt_of_le_of_ne htmem.1 (Ne.symm hne0), lt_of_le_of_ne htmem.2 hneT, htz⟩

/-! ## 5. Exact If-and-Only-If Characterization and Permanence Boundary -/

/-- An end lasts if and only if remaining belief never exceeds remaining stock. -/
theorem end_lasts_iff (F1 F2 V a1 a2 omega : ℝ) :
    EndLasts F1 F2 V a1 a2 omega ↔ ∀ t, 0 ≤ t → pauseNet F1 F2 V a1 a2 omega t ≤ 0 := by
  unfold EndLasts priceError pauseNet
  constructor
  · intro h t ht
    have hmax := h t ht
    have hle : pauseDecay F1 a1 t + pauseDecay F2 a2 t - pauseDecay V omega t - 0 ≤ 0 :=
      (max_eq_left_iff.mp hmax)
    linarith
  · intro h t ht
    apply max_eq_left
    have hle := h t ht
    linarith

/-- Permanence boundary (`en:thm:no`): if all believers give up at least as fast
as the stock wears out (`omega ≤ a1` and `omega ≤ a2`), an end starting with
`F1 + F2 ≤ V` lasts forever. -/
theorem permanence_when_all_fast {F1 F2 V a1 a2 omega : ℝ}
    (ha1 : omega ≤ a1) (ha2 : omega ≤ a2)
    (hF1 : 0 ≤ F1) (hF2 : 0 ≤ F2) (hinit : F1 + F2 ≤ V) :
    EndLasts F1 F2 V a1 a2 omega := by
  rw [end_lasts_iff]
  intro t ht
  have h1 : Real.exp (-a1 * t) ≤ Real.exp (-omega * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-a2 * t) ≤ Real.exp (-omega * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp_pos : 0 ≤ Real.exp (-omega * t) := (Real.exp_pos _).le
  unfold pauseNet pauseDecay
  calc
    F1 * Real.exp (-a1 * t) + F2 * Real.exp (-a2 * t) - V * Real.exp (-omega * t)
        ≤ F1 * Real.exp (-omega * t) + F2 * Real.exp (-omega * t) - V * Real.exp (-omega * t) := by
            nlinarith
    _ = (F1 + F2 - V) * Real.exp (-omega * t) := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hexp_pos

/-- Exact threshold characterization in the two-speed model (`omega ≤ a1`,
`0 ≤ F1`, `0 < F2`, `F1 + F2 ≤ V`): the end lasts iff `omega ≤ a2`. -/
theorem result17_iff_slow_tail {F1 F2 V a1 a2 omega : ℝ}
    (ha1 : omega ≤ a1) (hF1 : 0 ≤ F1) (hF2 : 0 < F2) (hinit : F1 + F2 ≤ V) :
    EndLasts F1 F2 V a1 a2 omega ↔ omega ≤ a2 := by
  constructor
  · intro hlast
    by_contra hlt
    push Not at hlt
    have hVF : F2 ≤ V := by linarith
    have hTnn : 0 ≤ T_pause omega a2 V F2 := T_pause_nonneg hlt hF2 hVF
    have hgt : 0 ≤ T_pause omega a2 V F2 + 1 := by linarith
    have hzero := hlast (T_pause omega a2 V F2 + 1) hgt
    have hpos := (result17_no_end_lasts (F1 := F1) (a1 := a1) hlt hF1 hF2 hVF).2.1
      (T_pause omega a2 V F2 + 1) (by linarith)
    linarith
  · intro ha2
    exact permanence_when_all_fast ha1 ha2 hF1 hF2.le hinit

/-! ## 6. Algebraic Scaling and Monotonicity of `T_pause` -/

/-- Logarithmic additivity in the ratio `V / F2` (verified on table rows: `T(2) + T(5) = T(10)`). -/
theorem T_pause_mul_ratio {omega a2 r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) :
    T_pause omega a2 (r1 * r2) 1 = T_pause omega a2 r1 1 + T_pause omega a2 r2 1 := by
  unfold T_pause
  simp only [div_one]
  rw [Real.log_mul (ne_of_gt hr1) (ne_of_gt hr2)]
  ring

/-- Moving `a2` closer to `omega` strictly stretches the pause bound when `F2 < V`. -/
theorem T_pause_strictMono_a2 {omega a2 a2' V F2 : ℝ}
    (ha : a2 < a2') (ha' : a2' < omega) (hF2 : 0 < F2) (hVF : F2 < V) :
    T_pause omega a2 V F2 < T_pause omega a2' V F2 := by
  unfold T_pause
  have hgap' : 0 < omega - a2' := sub_pos.mpr ha'
  have hgap_lt : omega - a2' < omega - a2 := by linarith
  have hinv_lt : 1 / (omega - a2) < 1 / (omega - a2') :=
    one_div_lt_one_div_of_lt hgap' hgap_lt
  have hlog_pos : 0 < Real.log (V / F2) := Real.log_pos ((one_lt_div hF2).mpr hVF)
  exact mul_lt_mul_of_pos_right hinv_lt hlog_pos

/-- Larger initial stock-to-slow-believer ratio `V / F2` strictly stretches `T_pause`. -/
theorem T_pause_strictMono_ratio {omega a2 V V' F2 : ℝ}
    (ha : a2 < omega) (hF2 : 0 < F2) (hV : 0 < V) (hVV' : V < V') :
    T_pause omega a2 V F2 < T_pause omega a2 V' F2 := by
  unfold T_pause
  have hgap : 0 < omega - a2 := sub_pos.mpr ha
  have hinv_pos : 0 < 1 / (omega - a2) := div_pos (by norm_num) hgap
  have hlog_lt : Real.log (V / F2) < Real.log (V' / F2) :=
    Real.log_lt_log (div_pos hV hF2) (div_lt_div_of_pos_right hVV' hF2)
  exact mul_lt_mul_of_pos_left hlog_lt hinv_pos

/-! ## 7. Zero-Error Corrector Stake Pays Negative Net Return -/

/-- Holding a positive stake `x > 0` at `e = 0` with positive holding cost `c > 0`
earns strictly negative net payoff `x * e - c * x = -c * x < 0`. -/
theorem zero_error_stake_negative_payoff {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    x * 0 - c * x < 0 := by
  nlinarith

/-! ## 8. Concrete Nonvacuous Witnesses -/

/-- Witness 1 (strictly in pause at `t = 0`, `F1 > 0`):
`F1 = 1, F2 = 1, V = 3, a1 = 3, a2 = 1, omega = 2`.
Starts at `net(0) = -1 < 0`, has `T_pause = log 3`, `net(log 3) = 1 / 27 > 0`,
and crosses zero at some `t* ∈ (0, log 3)`. -/
theorem witness1_return :
    T_pause 2 1 3 1 = Real.log 3 ∧
    pauseNet 1 1 3 3 1 2 0 = -1 ∧
    pauseNet 1 1 3 3 1 2 (Real.log 3) = 1 / 27 ∧
    (∃ tstar, 0 < tstar ∧ tstar < Real.log 3 ∧ pauseNet 1 1 3 3 1 2 tstar = 0) := by
  have hT : T_pause 2 1 3 1 = Real.log 3 := by
    unfold T_pause
    norm_num
  have h0 : pauseNet 1 1 3 3 1 2 0 = -1 := by
    rw [pauseNet_zero]
    norm_num
  have hTval : pauseNet 1 1 3 3 1 2 (Real.log 3) = 1 / 27 := by
    rw [← hT, pauseNet_at_T_pause (by norm_num) (by norm_num) (by norm_num), hT]
    unfold pauseDecay
    have hexp : Real.exp (-(3 : ℝ) * Real.log 3) = (3 : ℝ)⁻¹ ^ 3 := by
      have harg : -(3 : ℝ) * Real.log 3 = -(Real.log 3 + Real.log 3 + Real.log 3) := by ring
      rw [harg, Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
      norm_num
    rw [hexp]
    norm_num
  have hcross : ∃ tstar, 0 < tstar ∧ tstar < Real.log 3 ∧ pauseNet 1 1 3 3 1 2 tstar = 0 := by
    rw [← hT]
    exact result17_crossing_time (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hT, h0, hTval, hcross⟩

/-- Witness 2 (sharpness when `F1 = 0`):
`F1 = 0, F2 = 1, V = 2, a1 = 3, a2 = 1, omega = 2`, `T_pause = log 2`. -/
theorem witness2_sharpness :
    T_pause 2 1 2 1 = Real.log 2 ∧
    (∀ t, t < Real.log 2 → pauseNet 0 1 2 3 1 2 t < 0) ∧
    pauseNet 0 1 2 3 1 2 (Real.log 2) = 0 ∧
    (∀ t, Real.log 2 < t → 0 < pauseNet 0 1 2 3 1 2 t) := by
  have hT : T_pause 2 1 2 1 = Real.log 2 := by
    unfold T_pause
    norm_num
  have h := result17_sharpness_no_quick (F2 := 1) (V := 2) (a1 := 3) (a2 := 1) (omega := 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hT] at h
  exact ⟨hT, h⟩

/-- Witness 3 (permanence boundary, `a2 = omega = 2`):
`F1 = 1, F2 = 1, V = 3, a1 = 3, a2 = 2, omega = 2`. -/
theorem witness3_permanence : EndLasts 1 1 3 3 2 2 :=
  permanence_when_all_fast (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## 9. Axiom Audits -/

#print axioms linear_decay_unique
#print axioms pause_ode_unique
#print axioms pause_ode_net_eq
#print axioms pause_solution_satisfies_ode
#print axioms T_pause_nonneg
#print axioms T_pause_pos
#print axioms exp_gap_mul_T_pause
#print axioms slow_eq_stock_at_T_pause
#print axioms pauseNet_at_T_pause
#print axioms pauseNet_nonneg_at_T_pause
#print axioms pauseNet_pos_at_T_pause
#print axioms slow_gt_stock_after_T_pause
#print axioms slow_lt_stock_before_T_pause
#print axioms pauseNet_pos_after_T_pause
#print axioms result17_no_end_lasts
#print axioms result17_sharpness_no_quick
#print axioms result17_crossing_time
#print axioms end_lasts_iff
#print axioms permanence_when_all_fast
#print axioms result17_iff_slow_tail
#print axioms T_pause_mul_ratio
#print axioms T_pause_strictMono_a2
#print axioms T_pause_strictMono_ratio
#print axioms zero_error_stake_negative_payoff
#print axioms witness1_return
#print axioms witness2_sharpness
#print axioms witness3_permanence

end Result17
