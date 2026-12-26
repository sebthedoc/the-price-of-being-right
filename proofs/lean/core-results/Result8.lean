import Mathlib

/-!
# Result 8: More money against a mistake can make the gap take longer to halve

Lean 4 formalization draft (Lean 4.36 / Mathlib style) of the core mathematical
content of Result 8 (`vi:thm:scarce` and `vi:thm:cap` from *How long can a mistake
last that everybody sees?*, ledger record V-03239).

**Status:** Upgraded draft prepared on M5 (Lean is not installed here), preserving
every proved theorem from `Result8.lean` (which compiled cleanly on M4 per
`REPORT.md`). Adds ODE uniqueness, IVT existence and uniqueness for halving and
threshold times, strengthened borrowing-cap border theorems, and full witness
wiring; awaits compilation and checking via M4 `lean_slot.sh`.

## Contents

1. Core parameters (`thresholdFall`, `dimWealth`, `ampleThreshold`) and the unique
   transition point `transition a ha > 1` solving `x₁ - 1 - log x₁ = a`.
2. Ample-wealth branch `yAmple x = 1 + log x` and `rAmple x = 1 / (1 + log x)`.
3. Short-wealth closed form (`vi:eq:scarceshort`):
   `yShort a x₁ x = (x + a * log x₁ * (x₁ / x) ^ (1 / a)) / (1 + a)`,
   its derivative (verifying the leading-order ODE `dy/dT = max(1, (x - y)/a)`),
   its relative closing rate `rShort`, the Riccati ODE `dr/dT = (1 - r)(1/a + r)`,
   strict monotonicity of `rShort`, and high-mistake limits `r → 1`, `y/x → 1/(1+a)`.
4. Global piecewise solution `gapY` and `relRate` solving the exact `C¹` leading-order
   ODE for all `x > 0` (`T = log x ∈ ℝ`), plus ample-wealth invariance.
5. Core comparison theorems for `0 < a₁ < a₂`:
   - `relRate_lt_of_wealth_lt`: `r₂(x) < r₁(x)` for all `x > x₁(a₁)` (via Riccati
     single-crossing lemma `riccati_no_crossing`).
   - `gapY_lt_of_wealth_lt`: `y₂(x) < y₁(x)` for all `x > x₁(a₁)`.
   - `log_ratio_lt_of_wealth_lt` & `halfLife_lt_of_wealth_lt`: strictly longer
     half-life under more wealth when wealth is short.
   - `threshold_time_le_of_wealth_lt`: any fixed absolute gap threshold is reached
     no later.
6. Borrowing-cap contrast (`vi:thm:cap`): `yCap a c x = x - a*c`,
   `rCap a c x = x / (x - a*c) > 1`, reversing both the level-rate sign and the
   wealth-on-rate sign, with a downward jump across the border.
7. Nonvacuous concrete witnesses from the worked numerical table and exact analytic
   evaluation at `x₀ = exp 2`, `a₂ = exp 1 - 2` (`x₂ = exp 1`).
-/

namespace Result8

open Filter Set Topology

/-! ### 1. Core Parameters and Transition Point `x₁(a)` -/

/-- Threshold yearly fall rate `h = w √(2γχ)` required by indifferent correctors. -/
noncomputable def thresholdFall (w γ χ : ℝ) : ℝ :=
  w * Real.sqrt (2 * γ * χ)

/-- Dimensionless corrector wealth `a = ν K / (γ A w²)`. -/
noncomputable def dimWealth (ν K γ A w : ℝ) : ℝ :=
  ν * K / (γ * A * w ^ 2)

/-- Ample-wealth threshold function `g(x) = x - 1 - ln x`. -/
noncomputable def ampleThreshold (x : ℝ) : ℝ :=
  x - 1 - Real.log x

lemma ampleThreshold_one : ampleThreshold 1 = 0 := by
  simp [ampleThreshold]

lemma hasDerivAt_ampleThreshold {x : ℝ} (hx : 0 < x) :
    HasDerivAt ampleThreshold (1 - x⁻¹) x := by
  unfold ampleThreshold
  have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  exact h1.sub h2

lemma continuousOn_ampleThreshold : ContinuousOn ampleThreshold (Ici 1) := by
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  exact (hasDerivAt_ampleThreshold hxpos).continuousAt.continuousWithinAt

lemma strictMonoOn_ampleThreshold : StrictMonoOn ampleThreshold (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1) continuousOn_ampleThreshold
  intro x hx
  rw [interior_Ici] at hx
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  rw [(hasDerivAt_ampleThreshold hxpos).deriv]
  have hinv : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  linarith

lemma ampleThreshold_pos {x : ℝ} (hx : 1 < x) : 0 < ampleThreshold x := by
  rw [← ampleThreshold_one]
  exact strictMonoOn_ampleThreshold (Set.mem_Ici.mpr le_rfl) hx.le hx

/-- Elementary upper bound `ln x ≤ x / 2 - 1 + ln 2` for `x > 0`. -/
lemma log_le_half_add_const {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x / 2 - 1 + Real.log 2 := by
  have h : Real.log (x / 2) ≤ x / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h
  linarith

/-- For every `a > 0`, there is a unique `x₁ > 1` with `x₁ - 1 - ln x₁ = a`. -/
theorem existsUnique_transition {a : ℝ} (ha : 0 < a) :
    ∃! x₁ : ℝ, 1 < x₁ ∧ ampleThreshold x₁ = a := by
  let b : ℝ := 2 * (a + 2)
  have hb_ge : 1 ≤ b := by dsimp [b]; linarith
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hfb : a ≤ ampleThreshold b := by
    unfold ampleThreshold
    have hlb := log_le_half_add_const hb_pos
    dsimp [b] at hlb ⊢
    linarith
  have hcont : ContinuousOn ampleThreshold (Icc 1 b) :=
    continuousOn_ampleThreshold.mono Icc_subset_Ici_self
  have hmem : a ∈ Icc (ampleThreshold 1) (ampleThreshold b) := by
    rw [ampleThreshold_one]
    exact ⟨ha.le, hfb⟩
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc hb_ge hcont hmem
  have hx₁_gt : 1 < x₁ := by
    by_contra h
    have hx₁_eq1 : x₁ = 1 := le_antisymm (not_lt.mp h) hx₁_mem.1
    rw [hx₁_eq1, ampleThreshold_one] at hx₁_eq
    linarith
  refine ⟨x₁, ⟨hx₁_gt, hx₁_eq⟩, ?_⟩
  rintro x₂ ⟨hx₂_gt, hx₂_eq⟩
  exact strictMonoOn_ampleThreshold.injOn hx₂_gt.le hx₁_gt.le (hx₂_eq.trans hx₁_eq.symm)

/-- The unique transition point `x₁(a) > 1` where wealth stops being ample. -/
noncomputable def transition (a : ℝ) (ha : 0 < a) : ℝ :=
  (existsUnique_transition ha).choose

lemma transition_gt_one {a : ℝ} (ha : 0 < a) : 1 < transition a ha :=
  (existsUnique_transition ha).choose_spec.1.1

lemma transition_pos {a : ℝ} (ha : 0 < a) : 0 < transition a ha :=
  lt_trans zero_lt_one (transition_gt_one ha)

lemma transition_spec {a : ℝ} (ha : 0 < a) :
    ampleThreshold (transition a ha) = a :=
  (existsUnique_transition ha).choose_spec.1.2

lemma transition_eq_of_spec {a x : ℝ} (ha : 0 < a) (hx : 1 < x)
    (heq : ampleThreshold x = a) : transition a ha = x :=
  ((existsUnique_transition ha).choose_spec.2 x ⟨hx, heq⟩).symm

lemma transition_strictMono {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    transition a₁ ha₁ < transition a₂ (ha₁.trans ha) := by
  have ha₂ : 0 < a₂ := ha₁.trans ha
  by_contra h
  have hle : transition a₂ ha₂ ≤ transition a₁ ha₁ := not_lt.mp h
  have hmono : ampleThreshold (transition a₂ ha₂) ≤ ampleThreshold (transition a₁ ha₁) :=
    strictMonoOn_ampleThreshold.monotoneOn (transition_gt_one ha₂).le (transition_gt_one ha₁).le hle
  rw [transition_spec ha₁, transition_spec ha₂] at hmono
  linarith

lemma log_transition_pos {a : ℝ} (ha : 0 < a) : 0 < Real.log (transition a ha) :=
  Real.log_pos (transition_gt_one ha)

lemma transition_eq_add_log {a : ℝ} (ha : 0 < a) :
    transition a ha = 1 + a + Real.log (transition a ha) := by
  have h := transition_spec ha
  unfold ampleThreshold at h
  linarith

/-! ### 2. Ample-Wealth Branch -/

/-- Dimensionless gap on the ample-wealth branch: `y(x) = 1 + ln x`. -/
noncomputable def yAmple (x : ℝ) : ℝ := 1 + Real.log x

/-- Relative closing rate on the ample-wealth branch: `r(x) = 1 / (1 + ln x)`. -/
noncomputable def rAmple (x : ℝ) : ℝ := (1 + Real.log x)⁻¹

lemma yAmple_pos {x : ℝ} (hx : 1 ≤ x) : 0 < yAmple x := by
  unfold yAmple
  have := Real.log_nonneg hx
  linarith

lemma rAmple_pos {x : ℝ} (hx : 1 ≤ x) : 0 < rAmple x :=
  inv_pos.mpr (yAmple_pos hx)

lemma rAmple_lt_one {x : ℝ} (hx : 1 < x) : rAmple x < 1 := by
  unfold rAmple
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.log_pos hx])

lemma strictAntiOn_rAmple : StrictAntiOn rAmple (Ici 1) := by
  intro x hx y hy hxy
  unfold rAmple
  have hxpos : 0 < 1 + Real.log x := yAmple_pos hx
  have hlt : 1 + Real.log x < 1 + Real.log y := by
    have := Real.log_lt_log (lt_of_lt_of_le zero_lt_one hx) hxy
    linarith
  rw [← one_div, ← one_div]
  exact one_div_lt_one_div_of_lt hxpos hlt

lemma hasDerivAt_yAmple_T (T : ℝ) :
    HasDerivAt (fun s => yAmple (Real.exp s)) 1 T := by
  have heq : (fun s => yAmple (Real.exp s)) = fun s => 1 + s := by
    ext s
    simp [yAmple, Real.log_exp]
  rw [heq]
  simpa using (hasDerivAt_id T).const_add 1

lemma ample_feasibility_iff {a x : ℝ} (ha : 0 < a) :
    (x - yAmple x) / a ≤ 1 ↔ ampleThreshold x ≤ a := by
  rw [div_le_one ha]
  unfold yAmple ampleThreshold
  constructor <;> intro h <;> linarith

/-! ### 3. Short-Wealth Closed Form (`vi:eq:scarceshort`) -/

/-- Exact dimensionless gap in the short-wealth regime (`x ≥ x₁`), written with
`exp(log(x₁/x)/a)` for direct differentiation; equal to `rpow` by `yShort_eq_rpow`. -/
noncomputable def yShort (a x₁ x : ℝ) : ℝ :=
  (x + a * Real.log x₁ * Real.exp (Real.log (x₁ / x) / a)) / (1 + a)

/-- Auxiliary decaying factor `φ(x) = (ln x₁ / x) · (x₁ / x)^{1/a}`. -/
noncomputable def phiShort (a x₁ x : ℝ) : ℝ :=
  (Real.log x₁ / x) * Real.exp (Real.log (x₁ / x) / a)

/-- Exact relative closing rate in the short-wealth regime: `r = (1 - φ) / (1 + a φ)`. -/
noncomputable def rShort (a x₁ x : ℝ) : ℝ :=
  (1 - phiShort a x₁ x) / (1 + a * phiShort a x₁ x)

lemma exp_log_div_eq_rpow {a x₁ x : ℝ} (hx₁ : 0 < x₁) (hx : 0 < x) :
    Real.exp (Real.log (x₁ / x) / a) = (x₁ / x) ^ (1 / a) := by
  rw [Real.rpow_def_of_pos (div_pos hx₁ hx)]
  congr 1
  ring

lemma yShort_eq_rpow {a x₁ x : ℝ} (hx₁ : 0 < x₁) (hx : 0 < x) :
    yShort a x₁ x = (x + a * Real.log x₁ * (x₁ / x) ^ (1 / a)) / (1 + a) := by
  unfold yShort
  rw [exp_log_div_eq_rpow hx₁ hx]

lemma yShort_at_transition {a : ℝ} (ha : 0 < a) :
    yShort a (transition a ha) (transition a ha) = yAmple (transition a ha) := by
  set x₁ := transition a ha
  have hx₁_pos : 0 < x₁ := transition_pos ha
  have hspec : x₁ = 1 + a + Real.log x₁ := transition_eq_add_log ha
  have ha1 : (1 + a : ℝ) ≠ 0 := by linarith
  unfold yShort yAmple
  rw [div_self hx₁_pos.ne', Real.log_one, zero_div, Real.exp_zero, mul_one]
  field_simp [ha1]
  linarith

lemma phiShort_pos {a x₁ x : ℝ} (hx₁ : 1 < x₁) (hx : 0 < x) :
    0 < phiShort a x₁ x := by
  unfold phiShort
  exact mul_pos (div_pos (Real.log_pos hx₁) hx) (Real.exp_pos _)

lemma yShort_pos {a x₁ x : ℝ} (ha : 0 < a) (hx₁ : 1 < x₁) (hx : 0 < x) :
    0 < yShort a x₁ x := by
  unfold yShort
  have h1 : 0 < a * Real.log x₁ * Real.exp (Real.log (x₁ / x) / a) :=
    mul_pos (mul_pos ha (Real.log_pos hx₁)) (Real.exp_pos _)
  exact div_pos (by linarith) (by linarith)

lemma rShort_pos {a x₁ x : ℝ} (ha : 0 < a) (hx₁ : 1 < x₁) (hx : x₁ ≤ x)
    (hspec : ampleThreshold x₁ = a) : 0 < rShort a x₁ x := by
  unfold rShort
  have hx₁_pos : 0 < x₁ := lt_trans zero_lt_one hx₁
  have hx_pos : 0 < x := lt_of_lt_of_le hx₁_pos hx
  have hphi_pos : 0 < phiShort a x₁ x := phiShort_pos hx₁ hx_pos
  have hden : 0 < 1 + a * phiShort a x₁ x := by positivity
  have hnum : 0 < 1 - phiShort a x₁ x := by
    have hlog_le : Real.log (x₁ / x) ≤ 0 :=
      Real.log_nonpos (div_pos hx₁_pos hx_pos).le (div_le_one hx_pos |>.mpr hx)
    have hexp_le : Real.exp (Real.log (x₁ / x) / a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hlog_le ha.le)
    have hlog_lt_x : Real.log x₁ < x := by
      unfold ampleThreshold at hspec
      linarith
    have hdiv_lt : Real.log x₁ / x < 1 := (div_lt_one hx_pos).mpr hlog_lt_x
    have hphi_lt : phiShort a x₁ x < 1 := by
      unfold phiShort
      calc (Real.log x₁ / x) * Real.exp (Real.log (x₁ / x) / a)
          ≤ (Real.log x₁ / x) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (div_pos (Real.log_pos hx₁) hx_pos).le
        _ = Real.log x₁ / x := mul_one _
        _ < 1 := hdiv_lt
    linarith
  exact div_pos hnum hden

lemma rShort_lt_one {a x₁ x : ℝ} (ha : 0 < a) (hx₁ : 1 < x₁) (hx : 0 < x) :
    rShort a x₁ x < 1 := by
  unfold rShort
  have hphi_pos : 0 < phiShort a x₁ x := phiShort_pos hx₁ hx
  have hden : 0 < 1 + a * phiShort a x₁ x := by positivity
  rw [div_lt_one hden]
  nlinarith

lemma rShort_at_transition {a : ℝ} (ha : 0 < a) :
    rShort a (transition a ha) (transition a ha) = rAmple (transition a ha) := by
  set x₁ := transition a ha
  have hx₁_pos : 0 < x₁ := transition_pos ha
  have hspec : x₁ = 1 + a + Real.log x₁ := transition_eq_add_log ha
  have hden_ample : (1 + Real.log x₁ : ℝ) ≠ 0 := by
    linarith [log_transition_pos ha]
  have hden_short : x₁ + a * Real.log x₁ ≠ 0 := by
    linarith [log_transition_pos ha, mul_pos ha (log_transition_pos ha)]
  unfold rShort phiShort rAmple
  rw [div_self hx₁_pos.ne', Real.log_one, zero_div, Real.exp_zero, mul_one]
  field_simp [hx₁_pos.ne', hden_ample, hden_short]
  generalize Real.log x₁ = L at hspec hden_ample hden_short ⊢
  rw [hspec]
  have hden2 : (1 + a + L + L * a : ℝ) ≠ 0 := by
    intro h
    apply hden_short
    linarith
  rw [show (1 + a + L - L) * (1 + L) = 1 + a + L + L * a by ring]
  exact div_self hden2

lemma uShort_formula {a x₁ x : ℝ} (ha : 0 < a) :
    (x - yShort a x₁ x) / a =
      (x - Real.log x₁ * Real.exp (Real.log (x₁ / x) / a)) / (1 + a) := by
  unfold yShort
  have ha1 : (1 + a : ℝ) ≠ 0 := by linarith
  field_simp [ha.ne', ha1]
  ring

lemma uShort_gt_one {a x₁ x : ℝ} (ha : 0 < a) (hx₁ : 1 < x₁) (hx : x₁ < x)
    (hspec : ampleThreshold x₁ = a) :
    1 < (x - yShort a x₁ x) / a := by
  rw [uShort_formula ha]
  have hx₁_pos : 0 < x₁ := lt_trans zero_lt_one hx₁
  have hx_pos : 0 < x := lt_trans hx₁_pos hx
  have hlog_le : Real.log (x₁ / x) ≤ 0 :=
    Real.log_nonpos (div_pos hx₁_pos hx_pos).le (div_le_one hx_pos |>.mpr hx.le)
  have hexp_le : Real.exp (Real.log (x₁ / x) / a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hlog_le ha.le)
  have hlog_pos : 0 < Real.log x₁ := Real.log_pos hx₁
  have h1a : 0 < 1 + a := by linarith
  rw [one_lt_div h1a]
  unfold ampleThreshold at hspec
  nlinarith

lemma uShort_eq_one_at_transition {a : ℝ} (ha : 0 < a) :
    (transition a ha - yShort a (transition a ha) (transition a ha)) / a = 1 := by
  rw [yShort_at_transition ha]
  have hspec := transition_spec ha
  unfold ampleThreshold at hspec
  unfold yAmple
  rw [div_eq_one_iff_eq ha.ne']
  linarith

lemma uShort_lt_x {a x₁ x : ℝ} (ha : 0 < a) (hx₁ : 1 < x₁) (hx : 0 < x) :
    (x - yShort a x₁ x) / a < x := by
  rw [uShort_formula ha]
  have h1a : 0 < 1 + a := by linarith
  rw [div_lt_iff₀ h1a]
  have hpos : 0 < Real.log x₁ * Real.exp (Real.log (x₁ / x) / a) :=
    mul_pos (Real.log_pos hx₁) (Real.exp_pos _)
  nlinarith

/-- In coordinates `T = ln x`, `yShort` satisfies the exact ODE `dy/dT = (x - y)/a`. -/
lemma hasDerivAt_yShort_T {a x₁ T : ℝ} (ha : 0 < a) (hx₁ : 0 < x₁) :
    HasDerivAt (fun s => yShort a x₁ (Real.exp s))
      ((Real.exp T - yShort a x₁ (Real.exp T)) / a) T := by
  have heq : (fun s => yShort a x₁ (Real.exp s)) =
      fun s => (Real.exp s + a * Real.log x₁ * Real.exp ((Real.log x₁ - s) / a)) / (1 + a) := by
    ext s
    unfold yShort
    rw [Real.log_div hx₁.ne' (Real.exp_pos s).ne', Real.log_exp]
  rw [heq, uShort_formula ha]
  have h1 : HasDerivAt Real.exp (Real.exp T) T := Real.hasDerivAt_exp T
  have hlin : HasDerivAt (fun s => (Real.log x₁ - s) / a) (-1 / a) T := by
    simpa [sub_eq_add_neg, neg_div] using ((hasDerivAt_id T).const_sub (Real.log x₁)).div_const a
  have hexp : HasDerivAt (fun s => Real.exp ((Real.log x₁ - s) / a))
      (Real.exp ((Real.log x₁ - T) / a) * (-1 / a)) T :=
    (Real.hasDerivAt_exp _).comp T hlin
  have h2 : HasDerivAt (fun s => a * Real.log x₁ * Real.exp ((Real.log x₁ - s) / a))
      (a * Real.log x₁ * (Real.exp ((Real.log x₁ - T) / a) * (-1 / a))) T :=
    hexp.const_mul (a * Real.log x₁)
  have hsum := (h1.add h2).div_const (1 + a)
  convert hsum using 1
  rw [Real.log_div hx₁.ne' (Real.exp_pos T).ne', Real.log_exp]
  field_simp [ha.ne', show (1 + a : ℝ) ≠ 0 by linarith]
  ring

/-- On the short-wealth branch `x ≥ x₁`, `rShort = ((x - yShort) / a) / yShort`. -/
lemma rShort_eq_u_div_y {a x₁ x : ℝ} (ha : 0 < a) (hx₁ : 1 < x₁) (hx : 0 < x) :
    rShort a x₁ x = ((x - yShort a x₁ x) / a) / yShort a x₁ x := by
  have hy_pos : 0 < yShort a x₁ x := yShort_pos ha hx₁ hx
  have h1a : (1 + a : ℝ) ≠ 0 := by linarith
  have hphi_pos : 0 < phiShort a x₁ x := phiShort_pos hx₁ hx
  have hphi_den : (1 + a * phiShort a x₁ x : ℝ) ≠ 0 :=
    (by positivity : 0 < 1 + a * phiShort a x₁ x).ne'
  rw [uShort_formula ha]
  unfold rShort phiShort yShort
  field_simp [hx.ne', h1a, hy_pos.ne', hphi_den]

/-- Exact algebraic identity `1 + a · rShort = x / yShort`. -/
lemma one_add_a_mul_rShort {a x₁ x : ℝ} (ha : 0 < a) (hx₁ : 1 < x₁) (hx : 0 < x) :
    1 + a * rShort a x₁ x = x / yShort a x₁ x := by
  rw [rShort_eq_u_div_y ha hx₁ hx]
  have hy_pos : 0 < yShort a x₁ x := yShort_pos ha hx₁ hx
  field_simp [ha.ne', hy_pos.ne']
  ring

/-- Exact Riccati ODE in `T = ln x`: `dr/dT = (1 - r)(1/a + r)`. -/
lemma hasDerivAt_rShort_riccati {a x₁ T : ℝ} (ha : 0 < a) (hx₁ : 1 < x₁) :
    HasDerivAt (fun s => rShort a x₁ (Real.exp s))
      ((1 - rShort a x₁ (Real.exp T)) * (1 / a + rShort a x₁ (Real.exp T))) T := by
  have hx₁_pos : 0 < x₁ := lt_trans zero_lt_one hx₁
  have hphi_eq : (fun s => phiShort a x₁ (Real.exp s)) =
      fun s => Real.log x₁ * Real.exp ((Real.log x₁ - (1 + a) * s) / a) := by
    ext s
    unfold phiShort
    rw [Real.log_div hx₁_pos.ne' (Real.exp_pos s).ne', Real.log_exp]
    rw [div_eq_mul_inv (Real.log x₁), ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp [ha.ne']
    ring
  set p := phiShort a x₁ (Real.exp T)
  have hphi_pos : 0 < p := phiShort_pos hx₁ (Real.exp_pos T)
  have hden_pos : 0 < 1 + a * p := by positivity
  have hlin : HasDerivAt (fun s => (Real.log x₁ - (1 + a) * s) / a) (-(1 + a) / a) T := by
    have hmul : HasDerivAt (fun s => (1 + a) * s) (1 + a) T := by
      simpa using (hasDerivAt_id T).const_mul (1 + a)
    simpa [sub_eq_add_neg, neg_div] using (hmul.const_sub (Real.log x₁)).div_const a
  have hphi_d : HasDerivAt (fun s => phiShort a x₁ (Real.exp s)) (-(1 + a) / a * p) T := by
    rw [hphi_eq]
    have hexp := (Real.hasDerivAt_exp ((Real.log x₁ - (1 + a) * T) / a)).comp T hlin
    have hcm := hexp.const_mul (Real.log x₁)
    have hcm' : HasDerivAt (fun s => Real.log x₁ * Real.exp ((Real.log x₁ - (1 + a) * s) / a))
        (Real.log x₁ * (Real.exp ((Real.log x₁ - (1 + a) * T) / a) * (-(1 + a) / a))) T := hcm
    convert hcm' using 1
    have hp_rw : p = Real.log x₁ * Real.exp ((Real.log x₁ - (1 + a) * T) / a) := by
      dsimp [p]; rw [congrFun hphi_eq T]
    rw [hp_rw]; ring
  have hnum_d : HasDerivAt (fun s => 1 - phiShort a x₁ (Real.exp s)) ((1 + a) / a * p) T := by
    convert hphi_d.const_sub 1 using 1
    ring
  have hden_d : HasDerivAt (fun s => 1 + a * phiShort a x₁ (Real.exp s))
      (-(1 + a) * p) T := by
    have hm := hphi_d.const_mul a
    have ha_add := hm.const_add 1
    convert ha_add using 1
    field_simp [ha.ne']
  have hq : HasDerivAt (fun s => (1 - phiShort a x₁ (Real.exp s)) / (1 + a * phiShort a x₁ (Real.exp s)))
      (((1 + a) / a * p * (1 + a * p) - (1 - p) * (-(1 + a) * p)) / (1 + a * p) ^ 2) T :=
    hnum_d.div hden_d hden_pos.ne'
  refine hq.congr_deriv ?_
  dsimp only [rShort]
  change _ = (1 - (1 - p) / (1 + a * p)) * (1 / a + (1 - p) / (1 + a * p))
  field_simp [ha.ne', hden_pos.ne']
  ring

/-- `rShort` is strictly increasing on `[x₁, ∞)` (since `dr/dT = (1 - r)(1/a + r) > 0`). -/
lemma strictMonoOn_rShort {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (rShort a (transition a ha)) (Ici (transition a ha)) := by
  set x₁ := transition a ha
  have hx₁ : 1 < x₁ := transition_gt_one ha
  have hT_mono : StrictMonoOn (fun s => rShort a x₁ (Real.exp s)) (Ici (Real.log x₁)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (Real.log x₁))
    · intro s _
      exact (hasDerivAt_rShort_riccati ha hx₁).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hasDerivAt_rShort_riccati ha hx₁).deriv]
      have hr_pos : 0 < rShort a x₁ (Real.exp s) := by
        refine rShort_pos ha hx₁ ?_ (transition_spec ha)
        rw [← Real.exp_log (lt_trans zero_lt_one hx₁)]
        exact Real.exp_le_exp.mpr hs.le
      have hr_lt : rShort a x₁ (Real.exp s) < 1 := rShort_lt_one ha hx₁ (Real.exp_pos s)
      exact mul_pos (by linarith) (by positivity)
  intro x hx y hy hxy
  have hx_pos : 0 < x := lt_of_lt_of_le (transition_pos ha) hx
  have hy_pos : 0 < y := lt_of_lt_of_le (transition_pos ha) hy
  have h1 : Real.log x₁ ≤ Real.log x := Real.log_le_log (transition_pos ha) hx
  have h2 : Real.log x₁ ≤ Real.log y := Real.log_le_log (transition_pos ha) hy
  have hlt : Real.log x < Real.log y := Real.log_lt_log hx_pos hxy
  simpa [Real.exp_log hx_pos, Real.exp_log hy_pos] using hT_mono h1 h2 hlt

/-- High-mistake limit: `φ(x) → 0` as `x → +∞`. -/
lemma tendsto_phiShort_atTop {a x₁ : ℝ} (ha : 0 < a) (hx₁ : 1 < x₁) :
    Tendsto (phiShort a x₁) atTop (𝓝 0) := by
  have hx₁_pos : 0 < x₁ := lt_trans zero_lt_one hx₁
  have h1 : Tendsto (fun x : ℝ => Real.log x₁ / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (phiShort_pos hx₁ hx).le
  · filter_upwards [eventually_ge_atTop x₁] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hx₁_pos hx
    unfold phiShort
    have hexp_le : Real.exp (Real.log (x₁ / x) / a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (div_pos hx₁_pos hx_pos).le ((div_le_one hx_pos).mpr hx)) ha.le)
    calc (Real.log x₁ / x) * Real.exp (Real.log (x₁ / x) / a)
        ≤ (Real.log x₁ / x) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (div_pos (Real.log_pos hx₁) hx_pos).le
      _ = Real.log x₁ / x := mul_one _

/-- High-mistake limit: `rShort a x₁ x → 1` as `x → +∞`. -/
lemma tendsto_rShort_atTop {a x₁ : ℝ} (ha : 0 < a) (hx₁ : 1 < x₁) :
    Tendsto (rShort a x₁) atTop (𝓝 1) := by
  have hp := tendsto_phiShort_atTop ha hx₁
  unfold rShort
  have hnum : Tendsto (fun x => 1 - phiShort a x₁ x) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hp
  have hden : Tendsto (fun x => 1 + a * phiShort a x₁ x) atTop (𝓝 (1 + a * 0)) :=
    tendsto_const_nhds.add (hp.const_mul a)
  have hdiv := hnum.div hden (by norm_num)
  have hdiv' : Tendsto (fun x => (1 - phiShort a x₁ x) / (1 + a * phiShort a x₁ x)) atTop
      (𝓝 ((1 - 0) / (1 + a * 0))) := hdiv
  simpa using hdiv'

lemma tendsto_yShort_div_x_atTop {a x₁ : ℝ} (ha : 0 < a) (hx₁ : 1 < x₁) :
    Tendsto (fun x => yShort a x₁ x / x) atTop (𝓝 (1 / (1 + a))) := by
  have heq : ∀ᶠ x : ℝ in atTop, yShort a x₁ x / x = (1 + a * phiShort a x₁ x) / (1 + a) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    unfold yShort phiShort
    field_simp [hx.ne', show (1 + a : ℝ) ≠ 0 by linarith]
  have hp := tendsto_phiShort_atTop ha hx₁
  have hlim : Tendsto (fun x => (1 + a * phiShort a x₁ x) / (1 + a)) atTop (𝓝 ((1 + a * 0) / (1 + a))) :=
    (tendsto_const_nhds.add (hp.const_mul a)).div_const (1 + a)
  rw [show (1 + a * 0) / (1 + a) = 1 / (1 + a) by ring] at hlim
  exact hlim.congr' (heq.mono fun _ h => h.symm)

/-! ### 4. Global Piecewise Solution `gapY` and `relRate` -/

/-- Exact global dimensionless gap `y(x; a)` solving the leading-order ODE
`dy/dT = max(1, (x - y)/a)` for `x > 1`, `y = x` for `x ≤ 1`. -/
noncomputable def gapY (a : ℝ) (ha : 0 < a) (x : ℝ) : ℝ :=
  if x ≤ 1 then x
  else if x ≤ transition a ha then yAmple x
  else yShort a (transition a ha) x

/-- Exact global relative closing rate `r(x; a) = (dy/dT) / y`. -/
noncomputable def relRate (a : ℝ) (ha : 0 < a) (x : ℝ) : ℝ :=
  if x ≤ 1 then 1
  else if x ≤ transition a ha then rAmple x
  else rShort a (transition a ha) x

lemma gapY_pos {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) : 0 < gapY a ha x := by
  unfold gapY
  split_ifs with h1 h2
  · exact hx
  · exact yAmple_pos (le_of_not_ge h1)
  · exact yShort_pos ha (transition_gt_one ha) hx

lemma relRate_pos {a : ℝ} (ha : 0 < a) {x : ℝ} (_hx : 0 < x) : 0 < relRate a ha x := by
  unfold relRate
  split_ifs with h1 h2
  · norm_num
  · exact rAmple_pos (le_of_not_ge h1)
  · exact rShort_pos ha (transition_gt_one ha) (le_of_not_ge h2) (transition_spec ha)

lemma relRate_le_one {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) : relRate a ha x ≤ 1 := by
  unfold relRate
  split_ifs with h1 h2
  · exact le_rfl
  · exact (rAmple_lt_one (lt_of_not_ge h1)).le
  · exact (rShort_lt_one ha (transition_gt_one ha) hx).le

/-- Ample-wealth invariance: once `a ≥ x - 1 - ln x`, extra wealth changes neither
the gap `gapY` nor its relative closing rate `relRate`. -/
theorem gapY_ample_invariant {a₁ a₂ x : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hx : 1 < x) (h₁ : ampleThreshold x ≤ a₁) (h₂ : ampleThreshold x ≤ a₂) :
    gapY a₁ ha₁ x = gapY a₂ ha₂ x := by
  have hx1 : x ≤ transition a₁ ha₁ := by
    by_contra h
    have hlt := strictMonoOn_ampleThreshold (transition_gt_one ha₁).le hx.le (lt_of_not_ge h)
    rw [transition_spec ha₁] at hlt
    linarith
  have hx2 : x ≤ transition a₂ ha₂ := by
    by_contra h
    have hlt := strictMonoOn_ampleThreshold (transition_gt_one ha₂).le hx.le (lt_of_not_ge h)
    rw [transition_spec ha₂] at hlt
    linarith
  unfold gapY
  simp [not_le.mpr hx, hx1, hx2]

theorem relRate_ample_invariant {a₁ a₂ x : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hx : 1 < x) (h₁ : ampleThreshold x ≤ a₁) (h₂ : ampleThreshold x ≤ a₂) :
    relRate a₁ ha₁ x = relRate a₂ ha₂ x := by
  have hx1 : x ≤ transition a₁ ha₁ := by
    by_contra h
    have hlt := strictMonoOn_ampleThreshold (transition_gt_one ha₁).le hx.le (lt_of_not_ge h)
    rw [transition_spec ha₁] at hlt
    linarith
  have hx2 : x ≤ transition a₂ ha₂ := by
    by_contra h
    have hlt := strictMonoOn_ampleThreshold (transition_gt_one ha₂).le hx.le (lt_of_not_ge h)
    rw [transition_spec ha₂] at hlt
    linarith
  unfold relRate
  simp [not_le.mpr hx, hx1, hx2]

/-- Global `C¹` derivative of `T ↦ gapY a ha (exp T)` on all of `ℝ`. -/
lemma hasDerivAt_gapY_T {a : ℝ} (ha : 0 < a) (T : ℝ) :
    HasDerivAt (fun s => gapY a ha (Real.exp s))
      (relRate a ha (Real.exp T) * gapY a ha (Real.exp T)) T := by
  set x₁ := transition a ha
  have hx₁_gt : 1 < x₁ := transition_gt_one ha
  have hT1_pos : 0 < Real.log x₁ := Real.log_pos hx₁_gt
  by_cases hlt0 : T < 0
  · have hxe : Real.exp T < 1 := Real.exp_lt_one_iff.mpr hlt0
    have heq : (fun s => gapY a ha (Real.exp s)) =ᶠ[𝓝 T] Real.exp := by
      filter_upwards [Iio_mem_nhds hlt0] with s hs
      unfold gapY
      simp [(Real.exp_lt_one_iff.mpr hs).le]
    have hd := (Real.hasDerivAt_exp T).congr_of_eventuallyEq heq
    convert hd using 1
    unfold relRate gapY
    simp [hxe.le]
  · by_cases heq0 : T = 0
    · subst heq0
      have hderiv_val : relRate a ha (Real.exp 0) * gapY a ha (Real.exp 0) = 1 := by
        simp [relRate, gapY]
      rw [hderiv_val, hasDerivAt_iff_tendsto_slope]
      have hL : Tendsto (slope (fun s => gapY a ha (Real.exp s)) 0) (𝓝[<] 0) (𝓝 1) := by
        have h1 : Tendsto (slope Real.exp 0) (𝓝[<] 0) (𝓝 1) := by
          simpa [Real.exp_zero] using
            (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)).mono_left
              (nhdsWithin_mono 0 (fun _ hx => ne_of_lt (Set.mem_Iio.mp hx)))
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [slope_def_field, slope_def_field]
        unfold gapY
        rw [Real.exp_zero, ite_eq_left le_rfl, ite_eq_left (Real.exp_lt_one_iff.mpr hs).le]
      have hR : Tendsto (slope (fun s => gapY a ha (Real.exp s)) 0) (𝓝[>] 0) (𝓝 1) := by
        have h1 := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_yAmple_T 0)).mono_left
          (nhdsWithin_mono 0 (fun _ hx => ne_of_gt (Set.mem_Ioi.mp hx)))
        refine h1.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hT1_pos] with s ⟨hs0, hs1⟩
        have hs_gt1 : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs0
        have hs_le : Real.exp s ≤ transition a ha := by
          rw [← Real.exp_log (transition_pos ha)]
          exact Real.exp_le_exp.mpr hs1.le
        rw [slope_def_field, slope_def_field]
        unfold gapY
        rw [Real.exp_zero, ite_eq_left le_rfl, ite_eq_right (not_le.mpr hs_gt1), ite_eq_left hs_le,
            yAmple, yAmple, Real.log_one, add_zero]
      have hunion : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
        rw [← nhdsWithin_union]
        congr 1; ext x; exact ne_iff_lt_or_gt
      rw [hunion]
      exact hL.sup hR
    · have hT_pos : 0 < T := lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm heq0)
      have hx_gt1 : 1 < Real.exp T := Real.one_lt_exp_iff.mpr hT_pos
      have hx₁_pos : 0 < x₁ := transition_pos ha
      by_cases hlt1 : T < Real.log x₁
      · have hx_lt : Real.exp T < x₁ := by
          rw [← Real.exp_log hx₁_pos]
          exact Real.exp_lt_exp.mpr hlt1
        have heq : (fun s => gapY a ha (Real.exp s)) =ᶠ[𝓝 T] fun s => yAmple (Real.exp s) := by
          filter_upwards [Ioo_mem_nhds hT_pos hlt1] with s ⟨hs0, hs1⟩
          have hs_gt1 : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs0
          have hs_lt : Real.exp s < x₁ := by
            rw [← Real.exp_log hx₁_pos]
            exact Real.exp_lt_exp.mpr hs1
          unfold gapY
          rw [ite_eq_right (not_le.mpr hs_gt1), ite_eq_left hs_lt.le]
        have hd := (hasDerivAt_yAmple_T T).congr_of_eventuallyEq heq
        convert hd using 1
        unfold relRate gapY rAmple yAmple
        rw [ite_eq_right (not_le.mpr hx_gt1), ite_eq_left hx_lt.le,
            ite_eq_right (not_le.mpr hx_gt1), ite_eq_left hx_lt.le]
        have hpos : (1 + Real.log (Real.exp T) : ℝ) ≠ 0 := by
          rw [Real.log_exp]; linarith
        exact inv_mul_cancel₀ hpos
      · by_cases heq1 : T = Real.log x₁
        · subst heq1
          have hx_eq : Real.exp (Real.log x₁) = x₁ := Real.exp_log hx₁_pos
          have hval : relRate a ha (Real.exp (Real.log x₁)) * gapY a ha (Real.exp (Real.log x₁)) = 1 := by
            rw [hx_eq]
            unfold relRate gapY rAmple yAmple
            rw [ite_eq_right (not_le.mpr hx₁_gt), ite_eq_left le_rfl,
                ite_eq_right (not_le.mpr hx₁_gt), ite_eq_left le_rfl]
            have hpos : (1 + Real.log x₁ : ℝ) ≠ 0 := by linarith [log_transition_pos ha]
            exact inv_mul_cancel₀ hpos
          rw [hval, hasDerivAt_iff_tendsto_slope]
          have hL : Tendsto (slope (fun s => gapY a ha (Real.exp s)) (Real.log x₁))
              (𝓝[<] (Real.log x₁)) (𝓝 1) := by
            have h1 := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_yAmple_T (Real.log x₁))).mono_left
              (nhdsWithin_mono (Real.log x₁) (fun _ hx => ne_of_lt (Set.mem_Iio.mp hx)))
            refine h1.congr' ?_
            filter_upwards [Ioo_mem_nhdsLT hT1_pos] with s ⟨hs0, hs1⟩
            have hs_gt1 : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs0
            have hs_le : Real.exp s ≤ x₁ := by
              rw [← Real.exp_log hx₁_pos]
              exact Real.exp_le_exp.mpr hs1.le
            rw [slope_def_field, slope_def_field]
            unfold gapY
            rw [hx_eq, ite_eq_right (not_le.mpr hs_gt1), ite_eq_left hs_le,
                ite_eq_right (not_le.mpr hx₁_gt), ite_eq_left le_rfl]
          have hR : Tendsto (slope (fun s => gapY a ha (Real.exp s)) (Real.log x₁))
              (𝓝[>] (Real.log x₁)) (𝓝 1) := by
            have hds := hasDerivAt_yShort_T (a := a) (x₁ := x₁) (T := Real.log x₁) ha hx₁_pos
            rw [hx_eq, uShort_eq_one_at_transition ha] at hds
            have h1 := (hasDerivAt_iff_tendsto_slope.mp hds).mono_left
              (nhdsWithin_mono (Real.log x₁) (fun _ hx => ne_of_gt (Set.mem_Ioi.mp hx)))
            refine h1.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with s hs
            have hs_gt : x₁ < Real.exp s := by
              rw [← Real.exp_log hx₁_pos]
              exact Real.exp_lt_exp.mpr hs
            have hs_gt1 : 1 < Real.exp s := lt_trans hx₁_gt hs_gt
            rw [slope_def_field, slope_def_field]
            unfold gapY
            rw [hx_eq, ite_eq_right (not_le.mpr hs_gt1), ite_eq_right (not_le.mpr hs_gt),
                ite_eq_right (not_le.mpr hx₁_gt), ite_eq_left le_rfl, yShort_at_transition ha]
          have hunion : 𝓝[≠] (Real.log x₁) = 𝓝[<] (Real.log x₁) ⊔ 𝓝[>] (Real.log x₁) := by
            rw [← nhdsWithin_union]
            congr 1; ext x; exact ne_iff_lt_or_gt
          rw [hunion]
          exact hL.sup hR
        · have hgt1 : Real.log x₁ < T := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm heq1)
          have hx_gt : x₁ < Real.exp T := by
            rw [← Real.exp_log hx₁_pos]
            exact Real.exp_lt_exp.mpr hgt1
          have heq : (fun s => gapY a ha (Real.exp s)) =ᶠ[𝓝 T] fun s => yShort a x₁ (Real.exp s) := by
            filter_upwards [Ioi_mem_nhds hgt1] with s hs
            have hs_gt : x₁ < Real.exp s := by
              rw [← Real.exp_log hx₁_pos]
              exact Real.exp_lt_exp.mpr hs
            have hs_gt1 : 1 < Real.exp s := lt_trans hx₁_gt hs_gt
            unfold gapY
            rw [ite_eq_right (not_le.mpr hs_gt1), ite_eq_right (not_le.mpr hs_gt)]
          have hd := (hasDerivAt_yShort_T ha hx₁_pos).congr_of_eventuallyEq heq
          convert hd using 1
          unfold relRate gapY
          rw [ite_eq_right (not_le.mpr hx_gt1), ite_eq_right (not_le.mpr hx_gt),
              ite_eq_right (not_le.mpr hx_gt1), ite_eq_right (not_le.mpr hx_gt)]
          rw [rShort_eq_u_div_y ha hx₁_gt (Real.exp_pos T)]
          exact div_mul_cancel₀ _ (yShort_pos ha hx₁_gt (Real.exp_pos T)).ne'

/-- Exact verification that `gapY` solves the leading-order ODE
`dy/dT = max(1, (x - y)/a)` for all `x = exp T > 1` (`T > 0`). -/
theorem hasDerivAt_gapY_lead_ode {a : ℝ} (ha : 0 < a) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun s => gapY a ha (Real.exp s))
      (max 1 ((Real.exp T - gapY a ha (Real.exp T)) / a)) T := by
  have hd := hasDerivAt_gapY_T ha T
  convert hd using 1
  set x := Real.exp T
  set x₁ := transition a ha
  have hx_gt1 : 1 < x := Real.one_lt_exp_iff.mpr hT
  by_cases hle : x ≤ x₁
  · have hfeas : (x - yAmple x) / a ≤ 1 := by
      rw [ample_feasibility_iff ha]
      calc ampleThreshold x ≤ ampleThreshold x₁ :=
            strictMonoOn_ampleThreshold.monotoneOn hx_gt1.le (transition_gt_one ha).le hle
        _ = a := transition_spec ha
    unfold gapY relRate rAmple
    rw [ite_eq_right (not_le.mpr hx_gt1), ite_eq_left hle,
        ite_eq_right (not_le.mpr hx_gt1), ite_eq_left hle, max_eq_left hfeas]
    unfold yAmple
    have hpos : (1 + Real.log x : ℝ) ≠ 0 := (yAmple_pos hx_gt1.le).ne'
    exact (inv_mul_cancel₀ hpos).symm
  · have hx_gt : x₁ < x := lt_of_not_ge hle
    have hu_gt : 1 < (x - yShort a x₁ x) / a :=
      uShort_gt_one ha (transition_gt_one ha) hx_gt (transition_spec ha)
    unfold gapY relRate
    rw [ite_eq_right (not_le.mpr hx_gt1), ite_eq_right hle,
        ite_eq_right (not_le.mpr hx_gt1), ite_eq_right hle, max_eq_right hu_gt.le]
    rw [rShort_eq_u_div_y ha (transition_gt_one ha) (Real.exp_pos T)]
    exact (div_mul_cancel₀ _ (yShort_pos ha (transition_gt_one ha) (Real.exp_pos T)).ne').symm

/-- Exact logarithmic derivative: `d/dT ln(gapY(exp T)) = relRate(exp T)`. -/
lemma hasDerivAt_log_gapY_T {a : ℝ} (ha : 0 < a) (T : ℝ) :
    HasDerivAt (fun s => Real.log (gapY a ha (Real.exp s))) (relRate a ha (Real.exp T)) T := by
  have hy_pos : 0 < gapY a ha (Real.exp T) := gapY_pos ha (Real.exp_pos T)
  have hd := (hasDerivAt_gapY_T ha T).log hy_pos.ne'
  refine hd.congr_deriv ?_
  exact mul_div_cancel_right₀ (relRate a ha (Real.exp T)) hy_pos.ne'

lemma strictMono_gapY_T {a : ℝ} (ha : 0 < a) :
    StrictMono (fun s => gapY a ha (Real.exp s)) := by
  apply strictMono_of_deriv_pos
  intro T
  rw [(hasDerivAt_gapY_T ha T).deriv]
  exact mul_pos (relRate_pos ha (Real.exp_pos T)) (gapY_pos ha (Real.exp_pos T))

lemma strictMonoOn_gapY {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (gapY a ha) (Ioi 0) := by
  intro x hx y hy hxy
  have hlt : Real.log x < Real.log y := Real.log_lt_log hx hxy
  simpa [Real.exp_log hx, Real.exp_log hy] using strictMono_gapY_T ha hlt

/-- Continuity of `gapY a ha` on `(0, ∞)`. -/
lemma continuousOn_gapY {a : ℝ} (ha : 0 < a) : ContinuousOn (gapY a ha) (Ioi 0) := by
  intro x hx
  have hcomp : ContinuousAt (fun y : ℝ => gapY a ha (Real.exp (Real.log y))) x :=
    (hasDerivAt_gapY_T ha (Real.log x)).continuousAt.comp (Real.continuousAt_log hx.ne')
  have heq : (fun y : ℝ => gapY a ha (Real.exp (Real.log y))) =ᶠ[𝓝 x] gapY a ha := by
    filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp hx)] with y hy
    rw [Real.exp_log hy]
  exact (hcomp.congr heq).continuousWithinAt

/-- Extension of `hasDerivAt_gapY_lead_ode` to `T = 0` (`0 ≤ T`). -/
theorem hasDerivAt_gapY_lead_ode_nonneg {a : ℝ} (ha : 0 < a) {T : ℝ} (hT : 0 ≤ T) :
    HasDerivAt (fun s => gapY a ha (Real.exp s))
      (max 1 ((Real.exp T - gapY a ha (Real.exp T)) / a)) T := by
  rcases eq_or_lt_of_le hT with rfl | hpos
  · have hd := hasDerivAt_gapY_T ha 0
    convert hd using 1
    simp [relRate, gapY]
  · exact hasDerivAt_gapY_lead_ode ha hpos

/-- One-sided comparison principle for the leading-order ODE
`dy/dT = max(1, (e^T - y)/a)` on `[0, T]`. Since the right-hand side is
non-increasing in `y`, any two solutions ordered at `0` stay ordered on `[0, T]`. -/
lemma ode_lead_comparison {a T : ℝ} {y₁ y₂ : ℝ → ℝ}
    (ha : 0 < a) (hT : 0 ≤ T)
    (hcont₁ : ContinuousOn y₁ (Icc 0 T))
    (hcont₂ : ContinuousOn y₂ (Icc 0 T))
    (hd₁ : ∀ s ∈ Ioo 0 T, HasDerivAt y₁ (max 1 ((Real.exp s - y₁ s) / a)) s)
    (hd₂ : ∀ s ∈ Ioo 0 T, HasDerivAt y₂ (max 1 ((Real.exp s - y₂ s) / a)) s)
    (hinit : y₁ 0 ≤ y₂ 0) :
    y₁ T ≤ y₂ T := by
  by_contra hneg
  have hgt : y₂ T < y₁ T := not_le.mp hneg
  let d : ℝ → ℝ := fun s => y₁ s - y₂ s
  let S : Set ℝ := { s ∈ Icc 0 T | d s ≤ 0 }
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hT⟩, sub_nonpos.mpr hinit⟩
  have hS_bdd : BddAbove S := ⟨T, fun s hs => hs.1.2⟩
  have hd_cont : ContinuousOn d (Icc 0 T) := hcont₁.sub hcont₂
  have hS_closed : IsClosed S :=
    hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_in : t₀ ∈ Icc 0 T := ht₀_mem.1
  have ht₀_le : d t₀ ≤ 0 := ht₀_mem.2
  have ht₀_lt : t₀ < T := by
    by_contra h
    have heq : t₀ = T := le_antisymm ht₀_in.2 (not_lt.mp h)
    rw [heq] at ht₀_le
    dsimp [d] at ht₀_le
    linarith
  have hd_pos_right : ∀ s ∈ Ioc t₀ T, 0 < d s := by
    intro s hs
    by_contra hn
    have hs_mem : s ∈ S := ⟨⟨le_trans ht₀_in.1 hs.1.le, hs.2⟩, not_lt.mp hn⟩
    have := le_csSup hS_bdd hs_mem
    linarith [hs.1]
  have hd_sub_cont : ContinuousOn d (Icc t₀ T) :=
    hd_cont.mono (Icc_subset_Icc ht₀_in.1 le_rfl)
  have hd_sub_diff : DifferentiableOn ℝ d (Ioo t₀ T) := fun s hs =>
    ((hd₁ s ⟨lt_of_le_of_lt ht₀_in.1 hs.1, hs.2⟩).sub
      (hd₂ s ⟨lt_of_le_of_lt ht₀_in.1 hs.1, hs.2⟩)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope d ht₀_lt hd_sub_cont hd_sub_diff
  have hc_Ioo : c ∈ Ioo 0 T := ⟨lt_of_le_of_lt ht₀_in.1 hc.1, hc.2⟩
  have hderiv_c : deriv d c =
      max 1 ((Real.exp c - y₁ c) / a) - max 1 ((Real.exp c - y₂ c) / a) :=
    ((hd₁ c hc_Ioo).sub (hd₂ c hc_Ioo)).deriv
  have hdc_pos : 0 < d c := hd_pos_right c ⟨hc.1, hc.2.le⟩
  have hdiv_le : (Real.exp c - y₁ c) / a ≤ (Real.exp c - y₂ c) / a :=
    div_le_div_of_nonneg_right (by dsimp [d] at hdc_pos; linarith) ha.le
  have hmax_le : max 1 ((Real.exp c - y₁ c) / a) ≤ max 1 ((Real.exp c - y₂ c) / a) :=
    max_le_max_left 1 hdiv_le
  have hderiv_le : deriv d c ≤ 0 := by rw [hderiv_c]; linarith
  have hslope_pos : 0 < (d T - d t₀) / (T - t₀) :=
    div_pos (by dsimp [d] at hgt ⊢; linarith) (sub_pos.mpr ht₀_lt)
  linarith

/-- **ODE uniqueness**: `gapY a ha (exp T)` is the unique solution on `[0, ∞)` of the
leading-order ODE `dy/dT = max(1, (e^T - y)/a)` with initial condition `y(0) = 1`. -/
theorem eq_gapY_of_lead_ode {a T : ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (hT : 0 ≤ T)
    (hcont : ContinuousOn y (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt y (max 1 ((Real.exp s - y s) / a)) s)
    (hinit : y 0 = 1) :
    y T = gapY a ha (Real.exp T) := by
  have hg_cont : ContinuousOn (fun s => gapY a ha (Real.exp s)) (Icc 0 T) :=
    fun s _ => (hasDerivAt_gapY_T ha s).continuousAt.continuousWithinAt
  have hg_d : ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun u => gapY a ha (Real.exp u))
        (max 1 ((Real.exp s - gapY a ha (Real.exp s)) / a)) s :=
    fun s hs => hasDerivAt_gapY_lead_ode ha hs.1
  have hg_0 : gapY a ha (Real.exp 0) = 1 := by simp [gapY]
  refine le_antisymm ?_ ?_
  · exact ode_lead_comparison ha hT hcont hg_cont hd hg_d (by rw [hinit, hg_0])
  · exact ode_lead_comparison ha hT hg_cont hcont hg_d hd (by rw [hinit, hg_0])

/-! ### 5. Core Comparison Theorems (More Money, Smaller Gap, Slower Halving) -/

/-- Elementary Riccati single-crossing lemma: if `r₁, r₂` satisfy
`drᵢ/dT = (1 - rᵢ)(1/aᵢ + rᵢ)` with `0 < a₁ < a₂`, `r₁ < 1` on `[T₂, T]`, and
`r₂(T₂) < r₁(T₂)`, then `r₂(T) < r₁(T)`. -/
lemma riccati_no_crossing {a₁ a₂ T₂ T : ℝ} {r₁ r₂ : ℝ → ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ < a₂) (hT : T₂ ≤ T)
    (hr₁_lt : ∀ s ∈ Icc T₂ T, r₁ s < 1)
    (hd₁ : ∀ s ∈ Icc T₂ T, HasDerivAt r₁ ((1 - r₁ s) * (1 / a₁ + r₁ s)) s)
    (hd₂ : ∀ s ∈ Icc T₂ T, HasDerivAt r₂ ((1 - r₂ s) * (1 / a₂ + r₂ s)) s)
    (hinit : r₂ T₂ < r₁ T₂) :
    r₂ T < r₁ T := by
  by_contra hneg
  have hle : r₁ T ≤ r₂ T := not_lt.mp hneg
  let d : ℝ → ℝ := fun s => r₁ s - r₂ s
  let S : Set ℝ := { s ∈ Icc T₂ T | d s ≤ 0 }
  have hS_ne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, sub_nonpos.mpr hle⟩
  have hS_bdd : BddBelow S := ⟨T₂, fun s hs => hs.1.1⟩
  have hd_cont : ContinuousOn d (Icc T₂ T) := fun s hs =>
    ((hd₁ s hs).sub (hd₂ s hs)).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S :=
    hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_in : t₀ ∈ Icc T₂ T := ht₀_mem.1
  have ht₀_le : d t₀ ≤ 0 := ht₀_mem.2
  have ht₀_gt : T₂ < t₀ := by
    by_contra h
    have heq : t₀ = T₂ := le_antisymm (not_lt.mp h) ht₀_in.1
    rw [heq] at ht₀_le
    dsimp [d] at ht₀_le
    linarith
  have hd_pos_left : ∀ s ∈ Ico T₂ t₀, 0 < d s := by
    intro s hs
    by_contra hn
    have hs_mem : s ∈ S := ⟨⟨hs.1, le_trans hs.2.le ht₀_in.2⟩, not_lt.mp hn⟩
    have := csInf_le hS_bdd hs_mem
    linarith [hs.2]
  have hd_t₀_zero : d t₀ = 0 := by
    refine le_antisymm ht₀_le ?_
    have hcont_t₀ : Tendsto d (𝓝[<] t₀) (𝓝 (d t₀)) :=
      ((hd₁ t₀ ht₀_in).sub (hd₂ t₀ ht₀_in)).continuousAt.continuousWithinAt
    refine ge_of_tendsto hcont_t₀ ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀_gt] with s ⟨hs1, hs2⟩
    exact (hd_pos_left s ⟨hs1.le, hs2⟩).le
  have hr_eq : r₁ t₀ = r₂ t₀ := sub_eq_zero.mp hd_t₀_zero
  have hd_deriv_pos : 0 < (1 - r₁ t₀) * (1 / a₁ - 1 / a₂) := by
    have ha₂ : 0 < a₂ := ha₁.trans ha
    have h1 : 0 < 1 - r₁ t₀ := by linarith [hr₁_lt t₀ ht₀_in]
    have h2 : 0 < 1 / a₁ - 1 / a₂ := by
      have : 1 / a₂ < 1 / a₁ := one_div_lt_one_div_of_lt ha₁ ha
      linarith
    exact mul_pos h1 h2
  have hd_at : HasDerivAt d ((1 - r₁ t₀) * (1 / a₁ - 1 / a₂)) t₀ := by
    have hsub := (hd₁ t₀ ht₀_in).sub (hd₂ t₀ ht₀_in)
    convert hsub using 1
    rw [← hr_eq]
    ring
  have hslope_pos : Tendsto (slope d t₀) (𝓝[<] t₀) (𝓝 ((1 - r₁ t₀) * (1 / a₁ - 1 / a₂))) :=
    (hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left
      (nhdsWithin_mono t₀ (fun x hx => ne_of_lt hx))
  have hev_pos : ∀ᶠ s in 𝓝[<] t₀, 0 < slope d t₀ s :=
    hslope_pos.eventually (Ioi_mem_nhds hd_deriv_pos)
  have hev_neg : ∀ᶠ s in 𝓝[<] t₀, slope d t₀ s < 0 := by
    filter_upwards [Ioo_mem_nhdsLT ht₀_gt] with s ⟨hs1, hs2⟩
    rw [slope_def_field, hd_t₀_zero, sub_zero]
    exact div_neg_of_pos_of_neg (hd_pos_left s ⟨hs1.le, hs2⟩) (sub_neg.mpr hs2)
  have hbot : (𝓝[<] t₀).NeBot := nhdsLT_neBot t₀
  obtain ⟨s, hs_pos, hs_neg⟩ := (hev_pos.and hev_neg).exists
  linarith

/-- For `0 < a₁ < a₂` and any mistake `x > x₁(a₁)`, the relative closing rate is
strictly lower with more wealth: `r₂(x) < r₁(x)`. -/
theorem relRate_lt_of_wealth_lt {a₁ a₂ x : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hx : transition a₁ ha₁ < x) :
    relRate a₂ (ha₁.trans ha) x < relRate a₁ ha₁ x := by
  have ha₂ : 0 < a₂ := ha₁.trans ha
  set x₁ := transition a₁ ha₁
  set x₂ := transition a₂ ha₂
  have hx₁_gt : 1 < x₁ := transition_gt_one ha₁
  have hx₂_gt : 1 < x₂ := transition_gt_one ha₂
  have hx₁_lt_x₂ : x₁ < x₂ := transition_strictMono ha₁ ha
  have hx_gt1 : 1 < x := lt_trans hx₁_gt hx
  have hr₁_gt : rAmple x₁ < rShort a₁ x₁ x := by
    rw [← rShort_at_transition ha₁]
    exact strictMonoOn_rShort ha₁ (Set.mem_Ici.mpr le_rfl) hx.le hx
  by_cases hle2 : x ≤ x₂
  · have hr₂_lt : rAmple x < rAmple x₁ :=
      strictAntiOn_rAmple hx₁_gt.le hx_gt1.le hx
    unfold relRate
    rw [ite_eq_right (not_le.mpr hx_gt1), ite_eq_left hle2,
        ite_eq_right (not_le.mpr hx_gt1), ite_eq_right (not_le.mpr hx)]
    exact lt_trans hr₂_lt hr₁_gt
  · have hx_gt2 : x₂ < x := lt_of_not_ge hle2
    have hinit : rShort a₂ x₂ x₂ < rShort a₁ x₁ x₂ := by
      rw [rShort_at_transition ha₂]
      have h1 : rAmple x₂ < rAmple x₁ :=
        strictAntiOn_rAmple hx₁_gt.le hx₂_gt.le hx₁_lt_x₂
      have h2 : rAmple x₁ < rShort a₁ x₁ x₂ := by
        rw [← rShort_at_transition ha₁]
        exact strictMonoOn_rShort ha₁ (Set.mem_Ici.mpr le_rfl) hx₁_lt_x₂.le hx₁_lt_x₂
      exact lt_trans h1 h2
    have hrc : rShort a₂ x₂ (Real.exp (Real.log x)) < rShort a₁ x₁ (Real.exp (Real.log x)) :=
      riccati_no_crossing (r₁ := fun s => rShort a₁ x₁ (Real.exp s))
        (r₂ := fun s => rShort a₂ x₂ (Real.exp s))
        ha₁ ha (Real.log_le_log (transition_pos ha₂) hx_gt2.le)
        (fun s _ => rShort_lt_one ha₁ hx₁_gt (Real.exp_pos s))
        (fun s _ => hasDerivAt_rShort_riccati ha₁ hx₁_gt)
        (fun s _ => hasDerivAt_rShort_riccati ha₂ hx₂_gt)
        (by simpa [Real.exp_log (transition_pos ha₂)] using hinit)
    have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
    rw [Real.exp_log hx_pos] at hrc
    unfold relRate
    rw [ite_eq_right (not_le.mpr hx_gt1), ite_eq_right (not_le.mpr hx_gt2),
        ite_eq_right (not_le.mpr hx_gt1), ite_eq_right (not_le.mpr hx)]
    exact hrc

/-- Weak inequality `r₂(x) ≤ r₁(x)` for all `x > 0` when `0 < a₁ < a₂`. -/
theorem relRate_le_of_wealth_lt {a₁ a₂ x : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (_hx : 0 < x) :
    relRate a₂ (ha₁.trans ha) x ≤ relRate a₁ ha₁ x := by
  have ha₂ : 0 < a₂ := ha₁.trans ha
  by_cases h1 : x ≤ 1
  · unfold relRate; simp [h1]
  · by_cases h2 : x ≤ transition a₁ ha₁
    · have h3 : x ≤ transition a₂ ha₂ :=
        le_trans h2 (transition_strictMono ha₁ ha).le
      unfold relRate; simp [h1, h2, h3]
    · exact (relRate_lt_of_wealth_lt ha₁ ha (lt_of_not_ge h2)).le

/-- Exact log-ratio comparison: `g(T) = ln y₁(e^T) - ln y₂(e^T)` is monotone on `ℝ`
and strictly increasing on `[ln x₁(a₁), ∞)`. -/
lemma monotone_log_gapY_diff {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    Monotone (fun T => Real.log (gapY a₁ ha₁ (Real.exp T)) -
      Real.log (gapY a₂ (ha₁.trans ha) (Real.exp T))) := by
  have ha₂ : 0 < a₂ := ha₁.trans ha
  apply monotone_of_deriv_nonneg
  · intro T
    exact ((hasDerivAt_log_gapY_T ha₁ T).sub (hasDerivAt_log_gapY_T ha₂ T)).differentiableAt
  · intro T
    have hd : HasDerivAt (fun s => Real.log (gapY a₁ ha₁ (Real.exp s)) -
        Real.log (gapY a₂ ha₂ (Real.exp s)))
        (relRate a₁ ha₁ (Real.exp T) - relRate a₂ ha₂ (Real.exp T)) T :=
      (hasDerivAt_log_gapY_T ha₁ T).sub (hasDerivAt_log_gapY_T ha₂ T)
    rw [hd.deriv]
    exact sub_nonneg.mpr (relRate_le_of_wealth_lt ha₁ ha (Real.exp_pos T))

lemma strictMonoOn_log_gapY_diff {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    StrictMonoOn (fun T => Real.log (gapY a₁ ha₁ (Real.exp T)) -
      Real.log (gapY a₂ (ha₁.trans ha) (Real.exp T))) (Ici (Real.log (transition a₁ ha₁))) := by
  have ha₂ : 0 < a₂ := ha₁.trans ha
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro T _
    exact ((hasDerivAt_log_gapY_T ha₁ T).sub (hasDerivAt_log_gapY_T ha₂ T)).continuousAt.continuousWithinAt
  · intro T hT
    rw [interior_Ici] at hT
    have hd : HasDerivAt (fun s => Real.log (gapY a₁ ha₁ (Real.exp s)) -
        Real.log (gapY a₂ ha₂ (Real.exp s)))
        (relRate a₁ ha₁ (Real.exp T) - relRate a₂ ha₂ (Real.exp T)) T :=
      (hasDerivAt_log_gapY_T ha₁ T).sub (hasDerivAt_log_gapY_T ha₂ T)
    rw [hd.deriv]
    have hx : transition a₁ ha₁ < Real.exp T := by
      rw [← Real.exp_log (transition_pos ha₁)]
      exact Real.exp_lt_exp.mpr hT
    exact sub_pos.mpr (relRate_lt_of_wealth_lt ha₁ ha hx)

/-- **More money strictly lowers the gap**: for `0 < a₁ < a₂` and `x > x₁(a₁)`,
`gapY a₂ x < gapY a₁ x`. -/
theorem gapY_lt_of_wealth_lt {a₁ a₂ x : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hx : transition a₁ ha₁ < x) :
    gapY a₂ (ha₁.trans ha) x < gapY a₁ ha₁ x := by
  have ha₂ : 0 < a₂ := ha₁.trans ha
  set x₁ := transition a₁ ha₁
  have hx₁_pos : 0 < x₁ := transition_pos ha₁
  have hx_pos : 0 < x := lt_trans hx₁_pos hx
  have hlog_eq : Real.log (gapY a₁ ha₁ (Real.exp (Real.log x₁))) -
      Real.log (gapY a₂ ha₂ (Real.exp (Real.log x₁))) = 0 := by
    rw [Real.exp_log hx₁_pos]
    have h12 : x₁ ≤ transition a₂ ha₂ := (transition_strictMono ha₁ ha).le
    have hgt1 : 1 < x₁ := transition_gt_one ha₁
    unfold gapY
    rw [ite_eq_right (not_le.mpr hgt1), ite_eq_left le_rfl,
        ite_eq_right (not_le.mpr hgt1), ite_eq_left h12, sub_self]
  have hlt := strictMonoOn_log_gapY_diff ha₁ ha (le_rfl : Real.log x₁ ≤ Real.log x₁)
    (Real.log_le_log hx₁_pos hx.le) (Real.log_lt_log hx₁_pos hx)
  dsimp only at hlt
  rw [hlog_eq, Real.exp_log hx_pos] at hlt
  have hlog_lt : Real.log (gapY a₂ ha₂ x) < Real.log (gapY a₁ ha₁ x) := by linarith
  exact (Real.log_lt_log_iff (gapY_pos ha₂ hx_pos) (gapY_pos ha₁ hx_pos)).mp hlog_lt

/-- Weak inequality `gapY a₂ x ≤ gapY a₁ x` for all `x > 0` when `0 < a₁ < a₂`. -/
theorem gapY_le_of_wealth_lt {a₁ a₂ x : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (_hx : 0 < x) :
    gapY a₂ (ha₁.trans ha) x ≤ gapY a₁ ha₁ x := by
  have ha₂ : 0 < a₂ := ha₁.trans ha
  by_cases h1 : x ≤ 1
  · unfold gapY; simp [h1]
  · by_cases h2 : x ≤ transition a₁ ha₁
    · have h3 : x ≤ transition a₂ ha₂ :=
        le_trans h2 (transition_strictMono ha₁ ha).le
      unfold gapY; simp [h1, h2, h3]
    · exact (gapY_lt_of_wealth_lt ha₁ ha (lt_of_not_ge h2)).le

/-- **Strict halving-time lengthening (Result 8 main theorem)**:
Starting from the same mistake `x₀ > x₁(a₁)` fading at rate `ν > 0`, if `t₁` halves
the gap under wealth `a₁` and `t₂` halves the gap under larger wealth `a₂ > a₁`,
then `t₁ < t₂` strictly! -/
theorem halfLife_lt_of_wealth_lt {a₁ a₂ ν x₀ t₁ t₂ : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ < a₂) (hν : 0 < ν)
    (hx₀ : transition a₁ ha₁ < x₀)
    (ht₁ : gapY a₁ ha₁ (x₀ * Real.exp (-(ν * t₁))) = gapY a₁ ha₁ x₀ / 2)
    (ht₂ : gapY a₂ (ha₁.trans ha) (x₀ * Real.exp (-(ν * t₂))) = gapY a₂ (ha₁.trans ha) x₀ / 2) :
    t₁ < t₂ := by
  have ha₂ : 0 < a₂ := ha₁.trans ha
  have hx₀_pos : 0 < x₀ := lt_trans (transition_pos ha₁) hx₀
  have hT₀_gt : Real.log (transition a₁ ha₁) < Real.log x₀ :=
    Real.log_lt_log (transition_pos ha₁) hx₀
  have ht₁_pos : 0 < t₁ := by
    by_contra hle
    have hge : x₀ ≤ x₀ * Real.exp (-(ν * t₁)) :=
      le_mul_of_one_le_right hx₀_pos.le (Real.one_le_exp_iff.mpr (by nlinarith))
    have hmono : gapY a₁ ha₁ x₀ ≤ gapY a₁ ha₁ (x₀ * Real.exp (-(ν * t₁))) :=
      (strictMonoOn_gapY ha₁).monotoneOn hx₀_pos (mul_pos hx₀_pos (Real.exp_pos _)) hge
    rw [ht₁] at hmono
    linarith [gapY_pos ha₁ hx₀_pos]
  let T_lo : ℝ := Real.log (x₀ * Real.exp (-(ν * t₁)))
  let T₀ : ℝ := Real.log x₀
  have hT_lo_lt : T_lo < T₀ := by
    dsimp [T_lo, T₀]
    rw [Real.log_mul hx₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    nlinarith
  let g : ℝ → ℝ := fun T => Real.log (gapY a₁ ha₁ (Real.exp T)) -
    Real.log (gapY a₂ ha₂ (Real.exp T))
  let T_mid : ℝ := max T_lo (Real.log (transition a₁ ha₁))
  have hg_lt : g T_lo < g T₀ := by
    calc g T_lo ≤ g T_mid := monotone_log_gapY_diff ha₁ ha (le_max_left _ _)
      _ < g T₀ := strictMonoOn_log_gapY_diff ha₁ ha
          (show Real.log (transition a₁ ha₁) ≤ T_mid from le_max_right _ _)
          hT₀_gt.le (max_lt hT_lo_lt hT₀_gt)
  have hratio_gt : gapY a₂ ha₂ x₀ / 2 < gapY a₂ ha₂ (x₀ * Real.exp (-(ν * t₁))) := by
    have hlo_pos : 0 < x₀ * Real.exp (-(ν * t₁)) := mul_pos hx₀_pos (Real.exp_pos _)
    dsimp [g, T_lo, T₀] at hg_lt
    rw [Real.exp_log hlo_pos, Real.exp_log hx₀_pos, ht₁] at hg_lt
    rw [Real.log_div (gapY_pos ha₁ hx₀_pos).ne' (by norm_num : (2 : ℝ) ≠ 0)] at hg_lt
    have hlog_gt : Real.log (gapY a₂ ha₂ x₀ / 2) < Real.log (gapY a₂ ha₂ (x₀ * Real.exp (-(ν * t₁)))) := by
      rw [Real.log_div (gapY_pos ha₂ hx₀_pos).ne' (by norm_num : (2 : ℝ) ≠ 0)]
      linarith
    exact (Real.log_lt_log_iff (div_pos (gapY_pos ha₂ hx₀_pos) two_pos)
      (gapY_pos ha₂ hlo_pos)).mp hlog_gt
  rw [← ht₂] at hratio_gt
  have hx_lt : x₀ * Real.exp (-(ν * t₂)) < x₀ * Real.exp (-(ν * t₁)) := by
    by_contra h
    have hge : gapY a₂ ha₂ (x₀ * Real.exp (-(ν * t₁))) ≤
        gapY a₂ ha₂ (x₀ * Real.exp (-(ν * t₂))) :=
      (strictMonoOn_gapY ha₂).monotoneOn
        (mul_pos hx₀_pos (Real.exp_pos _))
        (mul_pos hx₀_pos (Real.exp_pos _))
        (not_lt.mp h)
    linarith
  have hexp_lt : Real.exp (-(ν * t₂)) < Real.exp (-(ν * t₁)) :=
    lt_of_mul_lt_mul_left hx_lt hx₀_pos.le
  have := Real.exp_lt_exp.mp hexp_lt
  nlinarith

/-- **Fixed absolute threshold is reached no later** with more wealth:
if `y₁(x₀ e^{-ν t₁}) = ȳ` and `y₂(x₀ e^{-ν t₂}) = ȳ` for `0 < a₁ < a₂`, then `t₂ ≤ t₁`. -/
theorem threshold_time_le_of_wealth_lt {a₁ a₂ ν x₀ ybar t₁ t₂ : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ < a₂) (hν : 0 < ν) (hx₀ : 0 < x₀)
    (ht₁ : gapY a₁ ha₁ (x₀ * Real.exp (-(ν * t₁))) = ybar)
    (ht₂ : gapY a₂ (ha₁.trans ha) (x₀ * Real.exp (-(ν * t₂))) = ybar) :
    t₂ ≤ t₁ := by
  have ha₂ : 0 < a₂ := ha₁.trans ha
  have hle : gapY a₂ ha₂ (x₀ * Real.exp (-(ν * t₁))) ≤ gapY a₂ ha₂ (x₀ * Real.exp (-(ν * t₂))) := by
    calc gapY a₂ ha₂ (x₀ * Real.exp (-(ν * t₁)))
        ≤ gapY a₁ ha₁ (x₀ * Real.exp (-(ν * t₁))) :=
          gapY_le_of_wealth_lt ha₁ ha (mul_pos hx₀ (Real.exp_pos _))
      _ = ybar := ht₁
      _ = gapY a₂ ha₂ (x₀ * Real.exp (-(ν * t₂))) := ht₂.symm
  have hx_le : x₀ * Real.exp (-(ν * t₁)) ≤ x₀ * Real.exp (-(ν * t₂)) := by
    by_contra h
    have hgt : gapY a₂ ha₂ (x₀ * Real.exp (-(ν * t₂))) <
        gapY a₂ ha₂ (x₀ * Real.exp (-(ν * t₁))) :=
      strictMonoOn_gapY ha₂
        (mul_pos hx₀ (Real.exp_pos _))
        (mul_pos hx₀ (Real.exp_pos _))
        (not_le.mp h)
    linarith
  have hexp_le : Real.exp (-(ν * t₁)) ≤ Real.exp (-(ν * t₂)) :=
    le_of_mul_le_mul_left hx_le hx₀
  have := Real.exp_le_exp.mp hexp_le
  nlinarith

/-- **Existence of threshold-hitting time (IVT)**: for any `x₀ > 0`, `ν > 0`, and
`0 < ybar ≤ gapY a ha x₀`, there exists `t ≥ 0` with `gapY a ha (x₀ e^{-ν t}) = ybar`. -/
theorem exists_threshold_time {a ν x₀ ybar : ℝ} (ha : 0 < a) (hν : 0 < ν) (hx₀ : 0 < x₀)
    (hy_pos : 0 < ybar) (hy_le : ybar ≤ gapY a ha x₀) :
    ∃ t : ℝ, 0 ≤ t ∧ gapY a ha (x₀ * Real.exp (-(ν * t))) = ybar := by
  let x_lo : ℝ := min x₀ (min 1 ybar)
  have hx_lo_pos : 0 < x_lo := lt_min hx₀ (lt_min zero_lt_one hy_pos)
  have hx_lo_le_x₀ : x_lo ≤ x₀ := min_le_left _ _
  have hx_lo_le_one : x_lo ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hx_lo_le_ybar : x_lo ≤ ybar := le_trans (min_le_right _ _) (min_le_right _ _)
  have hg_lo : gapY a ha x_lo ≤ ybar := by
    unfold gapY
    rw [ite_eq_left hx_lo_le_one]
    exact hx_lo_le_ybar
  have hcont : ContinuousOn (gapY a ha) (Icc x_lo x₀) :=
    (continuousOn_gapY ha).mono (fun _ hx => lt_of_lt_of_le hx_lo_pos hx.1)
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hx_lo_le_x₀ hcont ⟨hg_lo, hy_le⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hx_lo_pos hx_mem.1
  let t : ℝ := -(Real.log (x / x₀)) / ν
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    have hlog_le : Real.log (x / x₀) ≤ 0 :=
      Real.log_nonpos (div_pos hx_pos hx₀).le ((div_le_one hx₀).mpr hx_mem.2)
    exact div_nonneg (neg_nonneg.mpr hlog_le) hν.le
  have harg : x₀ * Real.exp (-(ν * t)) = x := by
    dsimp [t]
    rw [mul_div_cancel₀ _ hν.ne', neg_neg, Real.exp_log (div_pos hx_pos hx₀),
        mul_div_cancel₀ _ hx₀.ne']
  exact ⟨t, ht_nonneg, by rw [harg, hx_eq]⟩

/-- **Unique existence of threshold-hitting time (IVT + strict monotonicity)**. -/
theorem existsUnique_threshold_time {a ν x₀ ybar : ℝ} (ha : 0 < a) (hν : 0 < ν) (hx₀ : 0 < x₀)
    (hy_pos : 0 < ybar) (hy_le : ybar ≤ gapY a ha x₀) :
    ∃! t : ℝ, 0 ≤ t ∧ gapY a ha (x₀ * Real.exp (-(ν * t))) = ybar := by
  obtain ⟨t, ht_nonneg, ht_eq⟩ := exists_threshold_time ha hν hx₀ hy_pos hy_le
  refine ⟨t, ⟨ht_nonneg, ht_eq⟩, ?_⟩
  rintro s ⟨_, hs_eq⟩
  have hx_eq : x₀ * Real.exp (-(ν * s)) = x₀ * Real.exp (-(ν * t)) :=
    (strictMonoOn_gapY ha).injOn
      (mul_pos hx₀ (Real.exp_pos _))
      (mul_pos hx₀ (Real.exp_pos _))
      (hs_eq.trans ht_eq.symm)
  have hexp_eq : Real.exp (-(ν * s)) = Real.exp (-(ν * t)) :=
    mul_left_cancel₀ hx₀.ne' hx_eq
  exact mul_left_cancel₀ hν.ne' (neg_injective (Real.exp_injective hexp_eq))

/-- **Existence of halving time (IVT)**: for any `a > 0`, `ν > 0`, and `x₀ > 0`,
there exists `t > 0` with `gapY a ha (x₀ e^{-ν t}) = gapY a ha x₀ / 2`. -/
theorem exists_halfLife {a ν x₀ : ℝ} (ha : 0 < a) (hν : 0 < ν) (hx₀ : 0 < x₀) :
    ∃ t : ℝ, 0 < t ∧ gapY a ha (x₀ * Real.exp (-(ν * t))) = gapY a ha x₀ / 2 := by
  have hy_pos : 0 < gapY a ha x₀ := gapY_pos ha hx₀
  obtain ⟨t, ht_nonneg, ht_eq⟩ :=
    exists_threshold_time ha hν hx₀ (div_pos hy_pos two_pos) (by linarith)
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne ht_nonneg ?_
    intro h0
    subst h0
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at ht_eq
    linarith
  exact ⟨t, ht_pos, ht_eq⟩

/-- **Unique existence of halving time (IVT + strict monotonicity)**. -/
theorem existsUnique_halfLife {a ν x₀ : ℝ} (ha : 0 < a) (hν : 0 < ν) (hx₀ : 0 < x₀) :
    ∃! t : ℝ, 0 < t ∧ gapY a ha (x₀ * Real.exp (-(ν * t))) = gapY a ha x₀ / 2 := by
  obtain ⟨t, ht_pos, ht_eq⟩ := exists_halfLife ha hν hx₀
  refine ⟨t, ⟨ht_pos, ht_eq⟩, ?_⟩
  rintro s ⟨_, hs_eq⟩
  have hx_eq : x₀ * Real.exp (-(ν * s)) = x₀ * Real.exp (-(ν * t)) :=
    (strictMonoOn_gapY ha).injOn
      (mul_pos hx₀ (Real.exp_pos _))
      (mul_pos hx₀ (Real.exp_pos _))
      (hs_eq.trans ht_eq.symm)
  have hexp_eq : Real.exp (-(ν * s)) = Real.exp (-(ν * t)) :=
    mul_left_cancel₀ hx₀.ne' hx_eq
  exact mul_left_cancel₀ hν.ne' (neg_injective (Real.exp_injective hexp_eq))

/-- **Unconditional strict halving-time lengthening (IVT-backed main theorem)**:
proves the existence of `t₁, t₂ > 0` via IVT and concludes `t₁ < t₂` strictly. -/
theorem exists_halfLife_lt_of_wealth_lt {a₁ a₂ ν x₀ : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ < a₂) (hν : 0 < ν)
    (hx₀ : transition a₁ ha₁ < x₀) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧
      gapY a₁ ha₁ (x₀ * Real.exp (-(ν * t₁))) = gapY a₁ ha₁ x₀ / 2 ∧
      gapY a₂ (ha₁.trans ha) (x₀ * Real.exp (-(ν * t₂))) = gapY a₂ (ha₁.trans ha) x₀ / 2 ∧
      t₁ < t₂ := by
  have hx₀_pos : 0 < x₀ := lt_trans (transition_pos ha₁) hx₀
  obtain ⟨t₁, ht₁_pos, ht₁_eq⟩ := exists_halfLife ha₁ hν hx₀_pos
  obtain ⟨t₂, ht₂_pos, ht₂_eq⟩ := exists_halfLife (ha₁.trans ha) hν hx₀_pos
  exact ⟨t₁, t₂, ht₁_pos, ht₂_pos, ht₁_eq, ht₂_eq,
    halfLife_lt_of_wealth_lt ha₁ ha hν hx₀ ht₁_eq ht₂_eq⟩

/-- **Unconditional fixed-threshold comparison (IVT-backed)**:
proves the existence of `t₁, t₂ ≥ 0` hitting `ybar` via IVT and concludes `t₂ ≤ t₁`. -/
theorem exists_threshold_time_le_of_wealth_lt {a₁ a₂ ν x₀ ybar : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ < a₂) (hν : 0 < ν) (hx₀ : 0 < x₀)
    (hy_pos : 0 < ybar) (hy_le : ybar ≤ gapY a₂ (ha₁.trans ha) x₀) :
    ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧
      gapY a₁ ha₁ (x₀ * Real.exp (-(ν * t₁))) = ybar ∧
      gapY a₂ (ha₁.trans ha) (x₀ * Real.exp (-(ν * t₂))) = ybar ∧
      t₂ ≤ t₁ := by
  have hy_le₁ : ybar ≤ gapY a₁ ha₁ x₀ := le_trans hy_le (gapY_le_of_wealth_lt ha₁ ha hx₀)
  obtain ⟨t₁, ht₁_nn, ht₁_eq⟩ := exists_threshold_time ha₁ hν hx₀ hy_pos hy_le₁
  obtain ⟨t₂, ht₂_nn, ht₂_eq⟩ := exists_threshold_time (ha₁.trans ha) hν hx₀ hy_pos hy_le
  exact ⟨t₁, t₂, ht₁_nn, ht₂_nn, ht₁_eq, ht₂_eq,
    threshold_time_le_of_wealth_lt ha₁ ha hν hx₀ ht₁_eq ht₂_eq⟩

/-! ### 6. Contrast Under a Binding Borrowing Cap (`vi:thm:cap`) -/

/-- Gap under a binding borrowing cap: `y = x - a·c`. -/
def yCap (a c x : ℝ) : ℝ := x - a * c

/-- Relative closing rate under a binding borrowing cap: `r = x / (x - a·c)`. -/
noncomputable def rCap (a c x : ℝ) : ℝ := x / (x - a * c)

theorem rCap_gt_one {a c x : ℝ} (ha : 0 < a) (hc : 0 < c) (hx : a * c < x) :
    1 < rCap a c x := by
  unfold rCap
  rw [one_lt_div (sub_pos.mpr hx)]
  nlinarith

theorem yCap_lt_of_wealth_lt {a₁ a₂ c x : ℝ} (ha : a₁ < a₂) (hc : 0 < c) :
    yCap a₂ c x < yCap a₁ c x := by
  unfold yCap
  nlinarith

theorem rCap_gt_of_wealth_lt {a₁ a₂ c x : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) (hc : 0 < c)
    (hx : a₂ * c < x) :
    rCap a₁ c x < rCap a₂ c x := by
  unfold rCap
  have hx_pos : 0 < x := lt_trans (by nlinarith) hx
  have hden1 : 0 < x - a₁ * c := by nlinarith
  have hden2 : 0 < x - a₂ * c := sub_pos.mpr hx
  have hlt : x - a₂ * c < x - a₁ * c := by nlinarith
  exact div_lt_div_of_pos_left hx_pos hden2 hlt

/-- At a border where the borrowing cap stops binding on the ample branch, `r` drops
strictly from above `1` to below `1`. -/
theorem rate_jump_down_at_cap_border {a c x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx_cap : a * c < x) (hx_gt1 : 1 < x) :
    rAmple x < 1 ∧ 1 < rCap a c x :=
  ⟨rAmple_lt_one hx_gt1, rCap_gt_one ha hc hx_cap⟩

/-- Strengthened ample-branch cap-border theorem: given gap continuity
`yCap a c x = yAmple x` at `x > 1`, the cap feasibility `a * c < x` holds
automatically and `r` jumps strictly across `1` (`rAmple x < 1 < rCap a c x`). -/
theorem rate_jump_down_at_ample_cap_border {a c x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx_gt1 : 1 < x) (hborder : yCap a c x = yAmple x) :
    yCap a c x = yAmple x ∧ a * c < x ∧
      rAmple x < 1 ∧ 1 < rCap a c x ∧ rAmple x < rCap a c x := by
  have hy_pos : 0 < yAmple x := yAmple_pos hx_gt1.le
  have hx_cap : a * c < x := by
    have : 0 < x - a * c := by rw [show x - a * c = yCap a c x from rfl, hborder]; exact hy_pos
    linarith
  have hr_lt : rAmple x < 1 := rAmple_lt_one hx_gt1
  have hr_gt : 1 < rCap a c x := rCap_gt_one ha hc hx_cap
  exact ⟨hborder, hx_cap, hr_lt, hr_gt, lt_trans hr_lt hr_gt⟩

/-- Short-wealth cap-border theorem: given gap continuity
`yCap a c x = yShort a (transition a ha) x` at `x > transition a ha`, `a * c < x`
holds automatically and `r` jumps strictly across `1` (`rShort < 1 < rCap`). -/
theorem rate_jump_down_at_short_cap_border {a c x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx_gt : transition a ha < x) (hborder : yCap a c x = yShort a (transition a ha) x) :
    yCap a c x = yShort a (transition a ha) x ∧ a * c < x ∧
      rShort a (transition a ha) x < 1 ∧ 1 < rCap a c x ∧
      rShort a (transition a ha) x < rCap a c x := by
  have hx_pos : 0 < x := lt_trans (transition_pos ha) hx_gt
  have hy_pos : 0 < yShort a (transition a ha) x := yShort_pos ha (transition_gt_one ha) hx_pos
  have hx_cap : a * c < x := by
    have : 0 < x - a * c := by rw [show x - a * c = yCap a c x from rfl, hborder]; exact hy_pos
    linarith
  have hr_lt : rShort a (transition a ha) x < 1 := rShort_lt_one ha (transition_gt_one ha) hx_pos
  have hr_gt : 1 < rCap a c x := rCap_gt_one ha hc hx_cap
  exact ⟨hborder, hx_cap, hr_lt, hr_gt, lt_trans hr_lt hr_gt⟩

/-- Unified global cap-border theorem covering both ample and short-wealth borders:
whenever `yCap a c x = gapY a ha x` at `x > 1`, `a * c < x` holds automatically and
`relRate a ha x < 1 < rCap a c x`. -/
theorem rate_jump_down_at_global_cap_border {a c x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx_gt1 : 1 < x) (hborder : yCap a c x = gapY a ha x) :
    yCap a c x = gapY a ha x ∧ a * c < x ∧
      relRate a ha x < 1 ∧ 1 < rCap a c x ∧ relRate a ha x < rCap a c x := by
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hy_pos : 0 < gapY a ha x := gapY_pos ha hx_pos
  have hx_cap : a * c < x := by
    have : 0 < x - a * c := by rw [show x - a * c = yCap a c x from rfl, hborder]; exact hy_pos
    linarith
  have hr_lt : relRate a ha x < 1 := by
    unfold relRate
    split_ifs with h1 h2
    · exact absurd hx_gt1 (not_lt.mpr h1)
    · exact rAmple_lt_one hx_gt1
    · exact rShort_lt_one ha (transition_gt_one ha) hx_pos
  have hr_gt : 1 < rCap a c x := rCap_gt_one ha hc hx_cap
  exact ⟨hborder, hx_cap, hr_lt, hr_gt, lt_trans hr_lt hr_gt⟩

/-! ### 7. Concrete Nonvacuous Witnesses from the Worked Table -/

/-- Exact worked-example threshold: for `w = 1/4`, `γ = 3`, `χ = 1/100`,
`h² = 3/800` and `0.0612 < h < 0.0613`. -/
theorem witness_worked_threshold :
    (thresholdFall (1 / 4) 3 (1 / 100)) ^ 2 = 3 / 800 ∧
      (612 / 10000 : ℝ) < thresholdFall (1 / 4) 3 (1 / 100) ∧
      thresholdFall (1 / 4) 3 (1 / 100) < (613 / 10000 : ℝ) := by
  unfold thresholdFall
  have hpos : 0 ≤ (2 * 3 * (1 / 100) : ℝ) := by norm_num
  have hsq : ((1 / 4 : ℝ) * Real.sqrt (2 * 3 * (1 / 100))) ^ 2 = 3 / 800 := by
    rw [mul_pow, Real.sq_sqrt hpos]
    norm_num
  have hval_pos : 0 < (1 / 4 : ℝ) * Real.sqrt (2 * 3 * (1 / 100)) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨hsq, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Exact analytic ample-wealth witness at `x₀ = exp 2`:
`ampleThreshold (exp 2) = exp 2 - 3`, `yAmple (exp 2) = 3`, `rAmple (exp 2) = 1/3`,
and the exact half-life at `ν = 1` is `3/2` years (18 months). -/
theorem witness_ample_exp2 :
    let x₀ := Real.exp 2
    let a := Real.exp 2 - 2
    0 < a ∧
      ampleThreshold x₀ ≤ a ∧
      yAmple x₀ = 3 ∧
      rAmple x₀ = 1 / 3 ∧
      gapY a (by
        have h : (2 : ℝ) < Real.exp 2 := by
          have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
          linarith
        linarith) (x₀ * Real.exp (-(1 * (3 / 2)))) =
      gapY a (by
        have h : (2 : ℝ) < Real.exp 2 := by
          have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
          linarith
        linarith) x₀ / 2 := by
  have he2_gt : (2 : ℝ) < Real.exp 2 := by
    have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    linarith
  have ha_pos : 0 < Real.exp 2 - 2 := by linarith
  have hamp_e2 : ampleThreshold (Real.exp 2) ≤ Real.exp 2 - 2 := by
    unfold ampleThreshold
    rw [Real.log_exp]
    linarith
  have hy : yAmple (Real.exp 2) = 3 := by
    unfold yAmple; rw [Real.log_exp]; norm_num
  have hr : rAmple (Real.exp 2) = 1 / 3 := by
    unfold rAmple; rw [Real.log_exp]; norm_num
  have hhalf_eq : Real.exp 2 * Real.exp (-(1 * (3 / 2))) = Real.exp (1 / 2) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hgt1_half : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hgt1_e2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hamp_half : ampleThreshold (Real.exp (1 / 2)) ≤ Real.exp 2 - 2 := by
    calc ampleThreshold (Real.exp (1 / 2))
        ≤ ampleThreshold (Real.exp 2) :=
          strictMonoOn_ampleThreshold.monotoneOn hgt1_half.le hgt1_e2.le
            (Real.exp_le_exp.mpr (by norm_num))
      _ ≤ Real.exp 2 - 2 := hamp_e2
  have hle1 : Real.exp (1 / 2) ≤ transition (Real.exp 2 - 2) ha_pos := by
    by_contra h
    have := strictMonoOn_ampleThreshold (transition_gt_one ha_pos).le hgt1_half.le (lt_of_not_ge h)
    rw [transition_spec ha_pos] at this
    linarith
  have hle2 : Real.exp 2 ≤ transition (Real.exp 2 - 2) ha_pos := by
    by_contra h
    have := strictMonoOn_ampleThreshold (transition_gt_one ha_pos).le hgt1_e2.le (lt_of_not_ge h)
    rw [transition_spec ha_pos] at this
    linarith
  refine ⟨ha_pos, hamp_e2, hy, hr, ?_⟩
  rw [hhalf_eq]
  unfold gapY yAmple
  rw [ite_eq_right (not_le.mpr hgt1_half), ite_eq_left hle1,
      ite_eq_right (not_le.mpr hgt1_e2), ite_eq_left hle2, Real.log_exp, Real.log_exp]
  norm_num

/-- Concrete nonvacuous witness instantiating the core theorem with `a₁ = 1/2`,
`a₂ = e - 2` (exact transition `x₂ = e`), and `x₀ = e²`. -/
theorem witness_strict_comparison_exp :
    let a₁ : ℝ := 1 / 2
    let a₂ : ℝ := Real.exp 1 - 2
    let x₀ : ℝ := Real.exp 2
    ∃ (ha₁ : 0 < a₁) (ha : a₁ < a₂),
      transition a₂ (ha₁.trans ha) = Real.exp 1 ∧
      relRate a₂ (ha₁.trans ha) x₀ < relRate a₁ ha₁ x₀ ∧
      gapY a₂ (ha₁.trans ha) x₀ < gapY a₁ ha₁ x₀ := by
  have ha₁ : (0 : ℝ) < 1 / 2 := by norm_num
  have he_gt : (2.7 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have ha : (1 / 2 : ℝ) < Real.exp 1 - 2 := by linarith
  have ha₂ : 0 < Real.exp 1 - 2 := ha₁.trans ha
  have hx₂ : transition (Real.exp 1 - 2) ha₂ = Real.exp 1 := by
    refine transition_eq_of_spec ha₂ (Real.one_lt_exp_iff.mpr one_pos) ?_
    unfold ampleThreshold
    rw [Real.log_exp]
    ring
  have hx₀_gt_x₁ : transition (1 / 2) ha₁ < Real.exp 2 := by
    have h1 := transition_strictMono ha₁ ha
    rw [hx₂] at h1
    exact lt_trans h1 (Real.exp_lt_exp.mpr (by norm_num))
  exact ⟨ha₁, ha, hx₂,
    relRate_lt_of_wealth_lt ha₁ ha hx₀_gt_x₁,
    gapY_lt_of_wealth_lt ha₁ ha hx₀_gt_x₁⟩

/-- Concrete borrowing-cap contrast witness (`x = 5`, `c = 1`, `a₁ = 1/2`, `a₂ = 1`). -/
theorem witness_borrowing_cap :
    yCap 1 1 5 < yCap (1 / 2) 1 5 ∧
      1 < rCap (1 / 2) 1 5 ∧
      rCap (1 / 2) 1 5 < rCap 1 1 5 :=
  ⟨yCap_lt_of_wealth_lt (by norm_num) (by norm_num),
    rCap_gt_one (by norm_num) (by norm_num) (by norm_num),
    rCap_gt_of_wealth_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Ample-wealth invariance witness wiring `witness_ample_exp2` parameters
(`x₀ = exp 2`, `a₁ = exp 2 - 2`, `a₂ = exp 2 - 1`) directly to
`gapY_ample_invariant` and `relRate_ample_invariant`. -/
theorem witness_ample_exp2_invariance :
    let x₀ := Real.exp 2
    let a₁ := Real.exp 2 - 2
    let a₂ := Real.exp 2 - 1
    ∃ (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      gapY a₁ ha₁ x₀ = gapY a₂ ha₂ x₀ ∧
      relRate a₁ ha₁ x₀ = relRate a₂ ha₂ x₀ := by
  have he2_gt : (2 : ℝ) < Real.exp 2 := by
    have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    linarith
  have ha₁ : 0 < Real.exp 2 - 2 := by linarith
  have ha₂ : 0 < Real.exp 2 - 1 := by linarith
  have hx : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have h₁ : ampleThreshold (Real.exp 2) ≤ Real.exp 2 - 2 := by
    unfold ampleThreshold; rw [Real.log_exp]; linarith
  have h₂ : ampleThreshold (Real.exp 2) ≤ Real.exp 2 - 1 := by linarith
  exact ⟨ha₁, ha₂,
    gapY_ample_invariant ha₁ ha₂ hx h₁ h₂,
    relRate_ample_invariant ha₁ ha₂ hx h₁ h₂⟩

/-- Witness wiring `witness_ample_exp2`'s exact half-life `t₁ = t₂ = 3/2` and
threshold `ybar = 3/2` directly into `threshold_time_le_of_wealth_lt`. -/
theorem witness_ample_exp2_threshold_time :
    let x₀ := Real.exp 2
    let a₁ := Real.exp 2 - 2
    let a₂ := Real.exp 2 - 1
    ∃ (ha₁ : 0 < a₁) (ha : a₁ < a₂),
      gapY a₁ ha₁ (x₀ * Real.exp (-(1 * (3 / 2)))) = 3 / 2 ∧
      gapY a₂ (ha₁.trans ha) (x₀ * Real.exp (-(1 * (3 / 2)))) = 3 / 2 ∧
      (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) := by
  have he2_gt : (2 : ℝ) < Real.exp 2 := by
    have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    linarith
  have ha₁ : 0 < Real.exp 2 - 2 := by linarith
  have ha : Real.exp 2 - 2 < Real.exp 2 - 1 := by linarith
  have ha₂ : 0 < Real.exp 2 - 1 := ha₁.trans ha
  have hhalf_eq : Real.exp 2 * Real.exp (-(1 * (3 / 2))) = Real.exp (1 / 2) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hgt1_half : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hgt1_e2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hamp_half : ampleThreshold (Real.exp (1 / 2)) ≤ Real.exp 2 - 2 := by
    calc ampleThreshold (Real.exp (1 / 2))
        ≤ ampleThreshold (Real.exp 2) :=
          strictMonoOn_ampleThreshold.monotoneOn hgt1_half.le hgt1_e2.le
            (Real.exp_le_exp.mpr (by norm_num))
      _ ≤ Real.exp 2 - 2 := by unfold ampleThreshold; rw [Real.log_exp]; linarith
  have hle1 : Real.exp (1 / 2) ≤ transition (Real.exp 2 - 2) ha₁ := by
    by_contra h
    have := strictMonoOn_ampleThreshold (transition_gt_one ha₁).le hgt1_half.le (lt_of_not_ge h)
    rw [transition_spec ha₁] at this
    linarith
  have hle2 : Real.exp (1 / 2) ≤ transition (Real.exp 2 - 1) ha₂ :=
    le_trans hle1 (transition_strictMono ha₁ ha).le
  have ht₁ : gapY (Real.exp 2 - 2) ha₁ (Real.exp 2 * Real.exp (-(1 * (3 / 2)))) = 3 / 2 := by
    rw [hhalf_eq]; unfold gapY yAmple
    rw [ite_eq_right (not_le.mpr hgt1_half), ite_eq_left hle1, Real.log_exp]; norm_num
  have ht₂ : gapY (Real.exp 2 - 1) ha₂ (Real.exp 2 * Real.exp (-(1 * (3 / 2)))) = 3 / 2 := by
    rw [hhalf_eq]; unfold gapY yAmple
    rw [ite_eq_right (not_le.mpr hgt1_half), ite_eq_left hle2, Real.log_exp]; norm_num
  have hcmp := threshold_time_le_of_wealth_lt ha₁ ha one_pos (Real.exp_pos 2) ht₁ ht₂
  exact ⟨ha₁, ha, ht₁, ht₂, hcmp⟩

/-- Concrete witness instantiating BOTH `halfLife_lt_of_wealth_lt` and
`threshold_time_le_of_wealth_lt` (with IVT-constructed `(t₁, t₂)` and `(s₁, s₂)`)
at `a₁ = 1/2`, `a₂ = exp 1 - 2`, `x₀ = exp 2`, `ν = 1`, `ybar = 1`. -/
theorem witness_strict_halflife_and_threshold_exp :
    let a₁ : ℝ := 1 / 2
    let a₂ : ℝ := Real.exp 1 - 2
    let x₀ : ℝ := Real.exp 2
    ∃ (ha₁ : 0 < a₁) (ha : a₁ < a₂),
      (∃ t₁ t₂ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧
        gapY a₁ ha₁ (x₀ * Real.exp (-(1 * t₁))) = gapY a₁ ha₁ x₀ / 2 ∧
        gapY a₂ (ha₁.trans ha) (x₀ * Real.exp (-(1 * t₂))) = gapY a₂ (ha₁.trans ha) x₀ / 2 ∧
        t₁ < t₂) ∧
      (∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ 0 ≤ s₂ ∧
        gapY a₁ ha₁ (x₀ * Real.exp (-(1 * s₁))) = 1 ∧
        gapY a₂ (ha₁.trans ha) (x₀ * Real.exp (-(1 * s₂))) = 1 ∧
        s₂ ≤ s₁) := by
  have ha₁ : (0 : ℝ) < 1 / 2 := by norm_num
  have he_gt : (2.7 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have ha : (1 / 2 : ℝ) < Real.exp 1 - 2 := by linarith
  have ha₂ : 0 < Real.exp 1 - 2 := ha₁.trans ha
  have hx₂ : transition (Real.exp 1 - 2) ha₂ = Real.exp 1 := by
    refine transition_eq_of_spec ha₂ (Real.one_lt_exp_iff.mpr one_pos) ?_
    unfold ampleThreshold; rw [Real.log_exp]; ring
  have hx₀_gt_x₁ : transition (1 / 2) ha₁ < Real.exp 2 := by
    have h1 := transition_strictMono ha₁ ha
    rw [hx₂] at h1
    exact lt_trans h1 (Real.exp_lt_exp.mpr (by norm_num))
  have hy_le : (1 : ℝ) ≤ gapY (Real.exp 1 - 2) ha₂ (Real.exp 2) := by
    have h1 : gapY (Real.exp 1 - 2) ha₂ 1 = 1 := by simp [gapY]
    exact h1.symm.trans_le <| (strictMonoOn_gapY ha₂).monotoneOn (Set.mem_Ioi.mpr zero_lt_one)
      (Set.mem_Ioi.mpr (Real.exp_pos 2)) (Real.one_lt_exp_iff.mpr (by norm_num)).le
  exact ⟨ha₁, ha,
    exists_halfLife_lt_of_wealth_lt ha₁ ha one_pos hx₀_gt_x₁,
    exists_threshold_time_le_of_wealth_lt ha₁ ha one_pos (Real.exp_pos 2) one_pos hy_le⟩

/-- Witness wiring the worked-example parameters (`w = 1/4`, `γ = 3`, `χ = 1/100`)
through `dimWealth` directly into `exists_halfLife_lt_of_wealth_lt` and
`exists_threshold_time_le_of_wealth_lt` at `x₀ = 10`, `ν = 1`, `ybar = 1`. -/
theorem witness_worked_threshold_wiring :
    let h := thresholdFall (1 / 4) 3 (1 / 100)
    let a₁ := dimWealth 1 (1 / 2) 3 1 (1 / 4)
    let a₂ := dimWealth 1 1 3 1 (1 / 4)
    (612 / 10000 : ℝ) < h ∧ h < (613 / 10000 : ℝ) ∧
      ∃ (ha₁ : 0 < a₁) (ha : a₁ < a₂),
        (∃ t₁ t₂ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧
          gapY a₁ ha₁ (10 * Real.exp (-(1 * t₁))) = gapY a₁ ha₁ 10 / 2 ∧
          gapY a₂ (ha₁.trans ha) (10 * Real.exp (-(1 * t₂))) = gapY a₂ (ha₁.trans ha) 10 / 2 ∧
          t₁ < t₂) ∧
        (∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ 0 ≤ s₂ ∧
          gapY a₁ ha₁ (10 * Real.exp (-(1 * s₁))) = 1 ∧
          gapY a₂ (ha₁.trans ha) (10 * Real.exp (-(1 * s₂))) = 1 ∧
          s₂ ≤ s₁) := by
  have hw := witness_worked_threshold
  have ha₁_eq : dimWealth 1 (1 / 2) 3 1 (1 / 4) = 8 / 3 := by
    unfold dimWealth; norm_num
  have ha₂_eq : dimWealth 1 1 3 1 (1 / 4) = 16 / 3 := by
    unfold dimWealth; norm_num
  have ha₁ : 0 < dimWealth 1 (1 / 2) 3 1 (1 / 4) := by rw [ha₁_eq]; norm_num
  have ha : dimWealth 1 (1 / 2) 3 1 (1 / 4) < dimWealth 1 1 3 1 (1 / 4) := by
    rw [ha₁_eq, ha₂_eq]; norm_num
  have ha₂ : 0 < dimWealth 1 1 3 1 (1 / 4) := ha₁.trans ha
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog10 : Real.log 10 ≤ 5 := by
    have := log_le_half_add_const (by norm_num : (0 : ℝ) < 10)
    linarith
  have hx₀_gt : transition (dimWealth 1 (1 / 2) 3 1 (1 / 4)) ha₁ < 10 := by
    by_contra h
    have hle : (10 : ℝ) ≤ transition (dimWealth 1 (1 / 2) 3 1 (1 / 4)) ha₁ := not_lt.mp h
    have hmono := strictMonoOn_ampleThreshold.monotoneOn
      (by norm_num : (1 : ℝ) ≤ 10) (transition_gt_one ha₁).le hle
    rw [transition_spec ha₁, ha₁_eq] at hmono
    unfold ampleThreshold at hmono
    linarith
  have hy_le : (1 : ℝ) ≤ gapY (dimWealth 1 1 3 1 (1 / 4)) ha₂ 10 := by
    have h1 : gapY (dimWealth 1 1 3 1 (1 / 4)) ha₂ 1 = 1 := by simp [gapY]
    exact h1.symm.trans_le <| (strictMonoOn_gapY ha₂).monotoneOn (Set.mem_Ioi.mpr zero_lt_one)
      (Set.mem_Ioi.mpr (by norm_num)) (by norm_num)
  exact ⟨hw.2.1, hw.2.2, ha₁, ha,
    exists_halfLife_lt_of_wealth_lt ha₁ ha one_pos hx₀_gt,
    exists_threshold_time_le_of_wealth_lt ha₁ ha one_pos (by norm_num) one_pos hy_le⟩

/-- Concrete cap-border witness at `x = exp 1`, `a = exp 1 - 2`, `c = 1`, where
`yCap = yAmple = gapY = 2`, wiring directly to `rate_jump_down_at_ample_cap_border`
and `rate_jump_down_at_global_cap_border`. -/
theorem witness_cap_border_concrete :
    let a := Real.exp 1 - 2
    let x := Real.exp 1
    ∃ ha : 0 < a,
      yCap a 1 x = yAmple x ∧
      yCap a 1 x = gapY a ha x ∧
      rAmple x < 1 ∧ 1 < rCap a 1 x ∧ relRate a ha x < rCap a 1 x := by
  have he_gt : (2.7 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have ha : 0 < Real.exp 1 - 2 := by linarith
  have hx_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hborder_ample : yCap (Real.exp 1 - 2) 1 (Real.exp 1) = yAmple (Real.exp 1) := by
    unfold yCap yAmple; rw [Real.log_exp]; ring
  have hx_eq : transition (Real.exp 1 - 2) ha = Real.exp 1 := by
    refine transition_eq_of_spec ha hx_gt1 ?_
    unfold ampleThreshold; rw [Real.log_exp]; ring
  have hborder_global : yCap (Real.exp 1 - 2) 1 (Real.exp 1) = gapY (Real.exp 1 - 2) ha (Real.exp 1) := by
    rw [hborder_ample]; unfold gapY
    rw [ite_eq_right (not_le.mpr hx_gt1), ite_eq_left hx_eq.symm.le]
  have hamp := rate_jump_down_at_ample_cap_border ha one_pos hx_gt1 hborder_ample
  have hglob := rate_jump_down_at_global_cap_border ha one_pos hx_gt1 hborder_global
  exact ⟨ha, hborder_ample, hborder_global, hamp.2.2.1, hamp.2.2.2.1, hglob.2.2.2.2⟩

end Result8

/-! ### Axiom Audit -/
#print axioms Result8.existsUnique_transition
#print axioms Result8.hasDerivAt_gapY_lead_ode
#print axioms Result8.hasDerivAt_rShort_riccati
#print axioms Result8.tendsto_rShort_atTop
#print axioms Result8.tendsto_yShort_div_x_atTop
#print axioms Result8.gapY_ample_invariant
#print axioms Result8.relRate_ample_invariant
#print axioms Result8.relRate_lt_of_wealth_lt
#print axioms Result8.gapY_lt_of_wealth_lt
#print axioms Result8.halfLife_lt_of_wealth_lt
#print axioms Result8.threshold_time_le_of_wealth_lt
#print axioms Result8.rCap_gt_one
#print axioms Result8.rCap_gt_of_wealth_lt
#print axioms Result8.rate_jump_down_at_cap_border
#print axioms Result8.witness_worked_threshold
#print axioms Result8.witness_ample_exp2
#print axioms Result8.witness_strict_comparison_exp
#print axioms Result8.witness_borrowing_cap
#print axioms Result8.continuousOn_gapY
#print axioms Result8.hasDerivAt_gapY_lead_ode_nonneg
#print axioms Result8.ode_lead_comparison
#print axioms Result8.eq_gapY_of_lead_ode
#print axioms Result8.exists_threshold_time
#print axioms Result8.existsUnique_threshold_time
#print axioms Result8.exists_halfLife
#print axioms Result8.existsUnique_halfLife
#print axioms Result8.exists_halfLife_lt_of_wealth_lt
#print axioms Result8.exists_threshold_time_le_of_wealth_lt
#print axioms Result8.rate_jump_down_at_ample_cap_border
#print axioms Result8.rate_jump_down_at_short_cap_border
#print axioms Result8.rate_jump_down_at_global_cap_border
#print axioms Result8.witness_ample_exp2_invariance
#print axioms Result8.witness_ample_exp2_threshold_time
#print axioms Result8.witness_strict_halflife_and_threshold_exp
#print axioms Result8.witness_worked_threshold_wiring
#print axioms Result8.witness_cap_border_concrete
