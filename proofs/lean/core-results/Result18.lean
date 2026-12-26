import Mathlib

/-!
# Result 18: No bet pays on a growing error (Theorem 7.8.1, `s:thm:grows`)

Formalization draft for Lean 4.36 / Mathlib.
Source: *The Price of Being Right*, Chapter 7, Section 7.8,
`wave218-big-results/core-lean/sources/result-18-no-bet-pays-growing-error.{txt,html}`.

Compiled cleanly under Lean 4.36 / Mathlib via M4 `lean_slot.sh`.

## Model boundary
The deterministic, calculus, algebraic, and variational core is fully proved with zero `sorry`,
zero `admit`, and zero `native_decide`. The fractional crash drop `(P - W) / P = x` is proved in
`crash_fractional_drop`, the discrete-step expected crash return with jump probability `p = m * dt`
is proved in `discrete_expected_crash_return` (and its `dt → 0⁺` limit in
`tendsto_discrete_expected_crash_return`), and the Poisson jump-probability limit with
`p(dt) = 1 - exp(-m * dt)` is proved in `tendsto_poisson_expected_crash_return`. The remaining
modeling assumption outside Mathlib is the full continuous-time stochastic Poisson jump-process
construction whose instantaneous crash rate is identified with this `dt → 0⁺` limit `m * x`.
-/

namespace Result18

/-- Error share of market price: `x = 1 - W / P`. -/
noncomputable def errorShare (W P : ℝ) : ℝ := 1 - W / P

/-- Market price implied by fundamental value `W` and error share `x`: `P = W / (1 - x)`. -/
noncomputable def priceFromError (W x : ℝ) : ℝ := W / (1 - x)

/-- Payout yield measured against market price: `d * W / P`. -/
noncomputable def payoutYield (d W P : ℝ) : ℝ := d * W / P

/-- Short seller's instantaneous expected excess flow return per unit of short position:
    `R_short(x) = (d + m) * x - g / (1 - x)`. -/
noncomputable def shortFlowReturn (d m g x : ℝ) : ℝ := (d + m) * x - g / (1 - x)

/-- Parabolic profit arch: `f(x) = ((d + m) * x - A) * (1 - x)`. -/
def profitArch (d m A x : ℝ) : ℝ := ((d + m) * x - A) * (1 - x)

/-- Unique global maximizer of `profitArch`: `x* = (d + m + A) / (2 * (d + m))`. -/
noncomputable def peakErrorShare (d m A : ℝ) : ℝ := (d + m + A) / (2 * (d + m))

/-- Maximum survivable error growth rate: `g* = (d + m - A)^2 / (4 * (d + m))`. -/
noncomputable def thresholdGrowth (d m A : ℝ) : ℝ := (d + m - A) ^ 2 / (4 * (d + m))

/-! ### Step 1: Price, crash drop, and continuous growth rate in terms of `x` -/

theorem priceFromError_eq_iff {W P x : ℝ} (hP : P ≠ 0) (hx : x ≠ 1) :
    priceFromError W x = P ↔ errorShare W P = x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  unfold priceFromError errorShare
  constructor
  · intro h
    have hW : W = P * (1 - x) := (div_eq_iff h1x).mp h
    rw [hW]
    field_simp [hP]
    ring
  · intro h
    have hWP : W / P = 1 - x := by linarith
    have hW : W = (1 - x) * P := (div_eq_iff hP).mp hWP
    rw [hW]
    field_simp [h1x]

theorem errorShare_priceFromError {W x : ℝ} (hW : W ≠ 0) (hx : x ≠ 1) :
    errorShare W (priceFromError W x) = x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  unfold errorShare priceFromError
  field_simp [hW, h1x]
  ring

theorem crash_fractional_drop {W x : ℝ} (hW : W ≠ 0) (hx : x ≠ 1) :
    (priceFromError W x - W) / priceFromError W x = x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  unfold priceFromError
  field_simp [hW, h1x]
  ring

/-- Discrete-step expected crash return per unit time for jump probability `p = m * dt`
    (with `0 ≤ m * dt ≤ 1`, `dt > 0`) and fractional crash drop `(P - W) / P = x`. -/
theorem discrete_expected_crash_return {W x m dt : ℝ}
    (hW : W ≠ 0) (hx : x ≠ 1) (hdt : 0 < dt)
    (_hp0 : 0 ≤ m * dt) (_hp1 : m * dt ≤ 1) :
    let p := m * dt
    let drop := (priceFromError W x - W) / priceFromError W x
    (p * drop + (1 - p) * 0) / dt = m * x := by
  dsimp only
  rw [crash_fractional_drop hW hx]
  field_simp [hdt.ne']
  ring

/-- Finite-difference limit of the linear discrete-step expected crash return as `dt → 0⁺`. -/
theorem tendsto_discrete_expected_crash_return {W x m : ℝ}
    (hW : W ≠ 0) (hx : x ≠ 1) (hm : 0 ≤ m) :
    Filter.Tendsto
      (fun dt : ℝ =>
        ((m * dt) * ((priceFromError W x - W) / priceFromError W x) + (1 - m * dt) * 0) / dt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (m * x)) := by
  have hdrop : (priceFromError W x - W) / priceFromError W x = x :=
    crash_fractional_drop hW hx
  have heq : ∀ᶠ dt in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ((m * dt) * ((priceFromError W x - W) / priceFromError W x) + (1 - m * dt) * 0) / dt =
        m * x := by
    filter_upwards [self_mem_nhdsWithin] with dt hdt
    rw [hdrop]
    have hdt_ne : dt ≠ 0 := ne_of_gt hdt
    field_simp [hdt_ne]
    ring
  have _ : 0 ≤ m := hm
  exact tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm)

/-- For hazard rate `m ≥ 0` and step `dt ≥ 0`, the Poisson jump probability
    `1 - exp(-m * dt)` lies in `[0, 1]`. -/
theorem poisson_crash_prob_bounds {m dt : ℝ} (hm : 0 ≤ m) (hdt : 0 ≤ dt) :
    0 ≤ 1 - Real.exp (-m * dt) ∧ 1 - Real.exp (-m * dt) ≤ 1 := by
  constructor
  · have hle : -m * dt ≤ 0 := by nlinarith
    linarith [Real.exp_le_one_iff.mpr hle]
  · linarith [Real.exp_pos (-m * dt)]

/-- Finite-difference limit of the Poisson expected crash return per unit time as `dt → 0⁺`,
    with jump probability `p(dt) = 1 - exp(-m * dt)` and fractional drop `(P - W) / P = x`. -/
theorem tendsto_poisson_expected_crash_return {W x m : ℝ}
    (hW : W ≠ 0) (hx : x ≠ 1) :
    Filter.Tendsto
      (fun dt : ℝ =>
        ((1 - Real.exp (-m * dt)) * ((priceFromError W x - W) / priceFromError W x) +
          (1 - (1 - Real.exp (-m * dt))) * 0) / dt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (m * x)) := by
  have hdrop : (priceFromError W x - W) / priceFromError W x = x :=
    crash_fractional_drop hW hx
  have hlin : HasDerivAt (fun dt : ℝ => -m * dt) (-m) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-m)
  have hexp : HasDerivAt (fun dt : ℝ => Real.exp (-m * dt)) (-m) 0 := by
    simpa using hlin.exp
  have hp : HasDerivAt (fun dt : ℝ => 1 - Real.exp (-m * dt)) m 0 := by
    simpa using hexp.const_sub 1
  have hslope : Filter.Tendsto
      (fun dt : ℝ => (1 - Real.exp (-m * dt)) / dt)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds m) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hp).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (fun _ h => ne_of_gt h))
    refine h0.congr ?_
    intro dt
    simp [smul_eq_mul, div_eq_inv_mul]
  have hmul : Filter.Tendsto
      (fun dt : ℝ => ((1 - Real.exp (-m * dt)) / dt) * x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (m * x)) :=
    hslope.mul_const x
  refine hmul.congr ?_
  intro dt
  rw [hdrop]
  ring

/-- Log-price decomposition `log(W / (1 - x)) = log W - log(1 - x)`.
    Stated with `W ≠ 0` and `x ≠ 1` (slightly more general than the economic domain
    `W > 0`, `x < 1` under Mathlib's `Real.log` convention); see `log_price_eq_pos`. -/
theorem log_price_eq {W x : ℝ} (hW : W ≠ 0) (hx : x ≠ 1) :
    Real.log (priceFromError W x) = Real.log W - Real.log (1 - x) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  unfold priceFromError
  exact Real.log_div hW h1x

/-- Economic-domain specialization of `log_price_eq` for `W > 0` and `x < 1`. -/
theorem log_price_eq_pos {W x : ℝ} (hW : 0 < W) (hx : x < 1) :
    Real.log (priceFromError W x) = Real.log W - Real.log (1 - x) :=
  log_price_eq hW.ne' hx.ne

/-- Instantaneous derivative of `ln W(s) - ln(1 - x(s))` equals `W'/W + g/(1-x)`.
    Stated with `W t ≠ 0` and `x t ≠ 1` (slightly more general than the economic domain
    `W t > 0`, `x t < 1` under Mathlib's `Real.log` convention); see `hasDerivAt_log_price_pos`. -/
theorem hasDerivAt_log_price {W x : ℝ → ℝ} {W' g t : ℝ}
    (hW : HasDerivAt W W' t) (hx : HasDerivAt x g t)
    (hW0 : W t ≠ 0) (hx1 : x t ≠ 1) :
    HasDerivAt (fun s => Real.log (W s) - Real.log (1 - x s))
      (W' / W t + g / (1 - x t)) t := by
  have h1x : 1 - x t ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hsub : HasDerivAt (fun s => 1 - x s) (-g) t := by
    exact hx.const_sub 1
  have hlogW : HasDerivAt (fun s => Real.log (W s)) (W' / W t) t := hW.log hW0
  have hlog1x : HasDerivAt (fun s => Real.log (1 - x s)) (-g / (1 - x t)) t := hsub.log h1x
  convert hlogW.sub hlog1x using 1
  ring

/-- Economic-domain specialization of `hasDerivAt_log_price` for `W t > 0` and `x t < 1`. -/
theorem hasDerivAt_log_price_pos {W x : ℝ → ℝ} {W' g t : ℝ}
    (hW : HasDerivAt W W' t) (hx : HasDerivAt x g t)
    (hW0 : 0 < W t) (hx1 : x t < 1) :
    HasDerivAt (fun s => Real.log (W s) - Real.log (1 - x s))
      (W' / W t + g / (1 - x t)) t :=
  hasDerivAt_log_price hW hx hW0.ne' hx1.ne

/-- Instantaneous relative price growth `P'(t) / P(t) = W'(t) / W(t) + g / (1 - x(t))`. -/
theorem hasDerivAt_price_rel_growth {W x : ℝ → ℝ} {W' g t : ℝ}
    (hW : HasDerivAt W W' t) (hx : HasDerivAt x g t)
    (hW0 : W t ≠ 0) (hx1 : x t ≠ 1) :
    ∃ P' : ℝ,
      HasDerivAt (fun s => priceFromError (W s) (x s)) P' t ∧
      P' / priceFromError (W t) (x t) = W' / W t + g / (1 - x t) := by
  have h1x : 1 - x t ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hsub : HasDerivAt (fun s => 1 - x s) (-g) t := by
    exact hx.const_sub 1
  have hP : HasDerivAt (fun s => priceFromError (W s) (x s))
      ((W' * (1 - x t) - W t * (-g)) / (1 - x t) ^ 2) t :=
    hW.div hsub h1x
  refine ⟨(W' * (1 - x t) - W t * (-g)) / (1 - x t) ^ 2, hP, ?_⟩
  unfold priceFromError
  field_simp [hW0, h1x]
  ring

/-! ### Step 2: Short seller's expected excess flow return -/

theorem payoutYield_eq {d W x : ℝ} (hW : W ≠ 0) (hx : x ≠ 1) :
    payoutYield d W (priceFromError W x) = d * (1 - x) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  unfold payoutYield priceFromError
  field_simp [hW, h1x]

theorem short_pre_crash_excess (w d g x : ℝ) :
    (w + d) - (w + g / (1 - x) + d * (1 - x)) = d * x - g / (1 - x) := by
  ring

theorem shortFlowReturn_eq_total (d m g x : ℝ) :
    (d * x - g / (1 - x)) + m * x = shortFlowReturn d m g x := by
  unfold shortFlowReturn
  ring

/-! ### Step 3: Equivalence with the parabolic profit arch -/

theorem shortFlowReturn_ge_iff_le_profitArch {d m A g x : ℝ} (hx : x < 1) :
    A ≤ shortFlowReturn d m g x ↔ g ≤ profitArch d m A x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  unfold shortFlowReturn profitArch
  constructor
  · intro h
    have h1 : g / (1 - x) ≤ (d + m) * x - A := by linarith
    exact (div_le_iff₀ h1x).mp h1
  · intro h
    have h1 : g / (1 - x) ≤ (d + m) * x - A := (div_le_iff₀ h1x).mpr h
    linarith

theorem shortFlowReturn_lt_iff_profitArch_lt {d m A g x : ℝ} (hx : x < 1) :
    shortFlowReturn d m g x < A ↔ profitArch d m A x < g := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  unfold shortFlowReturn profitArch
  constructor
  · intro h
    have h1 : (d + m) * x - A < g / (1 - x) := by linarith
    exact (lt_div_iff₀ h1x).mp h1
  · intro h
    have h1 : (d + m) * x - A < g / (1 - x) := (lt_div_iff₀ h1x).mpr h
    linarith

/-! ### Step 4: Completing the square and global maximum of `profitArch` -/

theorem profitArch_complete_square {d m A x : ℝ} (hdm : d + m ≠ 0) :
    thresholdGrowth d m A - profitArch d m A x =
      (d + m) * (x - peakErrorShare d m A) ^ 2 := by
  unfold thresholdGrowth profitArch peakErrorShare
  field_simp [hdm]
  ring

theorem profitArch_le_threshold {d m A x : ℝ} (hdm : 0 < d + m) :
    profitArch d m A x ≤ thresholdGrowth d m A := by
  have hsq : thresholdGrowth d m A - profitArch d m A x =
      (d + m) * (x - peakErrorShare d m A) ^ 2 :=
    profitArch_complete_square hdm.ne'
  have hnn : 0 ≤ (d + m) * (x - peakErrorShare d m A) ^ 2 :=
    mul_nonneg hdm.le (sq_nonneg _)
  linarith

theorem profitArch_at_peak {d m A : ℝ} (hdm : d + m ≠ 0) :
    profitArch d m A (peakErrorShare d m A) = thresholdGrowth d m A := by
  have hsq := profitArch_complete_square (A := A) (x := peakErrorShare d m A) hdm
  simp only [sub_self, sq, mul_zero, sub_eq_zero] at hsq
  exact hsq.symm

theorem profitArch_factors_at_peak {d m A : ℝ} (hdm : d + m ≠ 0) :
    (d + m) * peakErrorShare d m A - A = (d + m - A) / 2 ∧
    1 - peakErrorShare d m A = (d + m - A) / (2 * (d + m)) := by
  unfold peakErrorShare
  constructor <;> field_simp [hdm] <;> ring

theorem peakErrorShare_mem_Ico {d m A : ℝ} (hA0 : 0 ≤ A) (hAd : A < d) (hm : 0 ≤ m) :
    (1 : ℝ) / 2 ≤ peakErrorShare d m A ∧ peakErrorShare d m A < 1 := by
  have hdm : 0 < d + m := by linarith
  have h2dm : 0 < 2 * (d + m) := by linarith
  unfold peakErrorShare
  constructor
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) h2dm]
    linarith
  · rw [div_lt_one h2dm]
    linarith

theorem peakErrorShare_mem_Ioo {d m A : ℝ} (hA0 : 0 ≤ A) (hAd : A < d) (hm : 0 ≤ m) :
    0 < peakErrorShare d m A ∧ peakErrorShare d m A < 1 := by
  have h := peakErrorShare_mem_Ico hA0 hAd hm
  exact ⟨by linarith, h.2⟩

theorem profitArch_root_left {d m A : ℝ} (hdm : d + m ≠ 0) :
    profitArch d m A (A / (d + m)) = 0 := by
  unfold profitArch
  field_simp [hdm]
  ring

theorem profitArch_root_right (d m A : ℝ) :
    profitArch d m A 1 = 0 := by
  unfold profitArch
  ring

/-! ### Main Theorem: Result 18 (Theorem 7.8.1, `s:thm:grows`) -/

/-- **Result 18 (No bet pays on a growing error):**
    If `0 ≤ A < d`, `0 ≤ m`, and `g > (d + m - A)^2 / (4 * (d + m))`,
    then for every error share `x ∈ (0, 1)`, the short seller's expected excess
    flow return is strictly less than the hurdle `A`. -/
theorem no_bet_pays_growing_error {d m A g : ℝ}
    (hA0 : 0 ≤ A) (hAd : A < d) (hm : 0 ≤ m)
    (hg : thresholdGrowth d m A < g) :
    ∀ x : ℝ, 0 < x → x < 1 → shortFlowReturn d m g x < A := by
  have hdm : 0 < d + m := by linarith
  intro x _ hx1
  rw [shortFlowReturn_lt_iff_profitArch_lt hx1]
  exact lt_of_le_of_lt (profitArch_le_threshold hdm) hg

/-- Exact sharpness of Result 18: no error share `x ∈ (0, 1)` meets hurdle `A`
    if and only if `g > thresholdGrowth d m A`. -/
theorem no_bet_pays_growing_error_iff {d m A g : ℝ}
    (hA0 : 0 ≤ A) (hAd : A < d) (hm : 0 ≤ m) :
    thresholdGrowth d m A < g ↔
      ∀ x : ℝ, 0 < x → x < 1 → shortFlowReturn d m g x < A := by
  constructor
  · exact no_bet_pays_growing_error hA0 hAd hm
  · intro hall
    have hdm : 0 < d + m := by linarith
    have ⟨hpos, hlt1⟩ := peakErrorShare_mem_Ioo hA0 hAd hm
    have hlt := hall (peakErrorShare d m A) hpos hlt1
    rw [shortFlowReturn_lt_iff_profitArch_lt hlt1, profitArch_at_peak hdm.ne'] at hlt
    exact hlt

/-- Attainability below or at the threshold: when `g ≤ thresholdGrowth d m A`,
    a short sale held at `x* = peakErrorShare d m A` meets the hurdle `A`. -/
theorem short_pays_at_peak_of_le_threshold {d m A g : ℝ}
    (hA0 : 0 ≤ A) (hAd : A < d) (hm : 0 ≤ m)
    (hg : g ≤ thresholdGrowth d m A) :
    A ≤ shortFlowReturn d m g (peakErrorShare d m A) := by
  have hdm : 0 < d + m := by linarith
  have hlt1 : peakErrorShare d m A < 1 := (peakErrorShare_mem_Ioo hA0 hAd hm).2
  rw [shortFlowReturn_ge_iff_le_profitArch hlt1, profitArch_at_peak hdm.ne']
  exact hg

/-! ### Corollaries and sensitivity results -/

theorem thresholdGrowth_zero_hazard_zero_cost {d : ℝ} (hd : d ≠ 0) :
    thresholdGrowth d 0 0 = d / 4 := by
  unfold thresholdGrowth
  field_simp [hd]
  ring

theorem thresholdGrowth_zero_hazard_le_quarter {d A : ℝ}
    (hA0 : 0 ≤ A) (hAd : A < d) :
    thresholdGrowth d 0 A ≤ d / 4 := by
  have hd : 0 < d := by linarith
  unfold thresholdGrowth
  rw [div_le_div_iff₀ (by linarith : 0 < 4 * (d + 0)) (by norm_num : (0 : ℝ) < 4)]
  nlinarith

/-- Higher crash hazard strictly raises the survivable growth threshold. -/
theorem thresholdGrowth_strictMono_hazard {d A m1 m2 : ℝ}
    (hA0 : 0 ≤ A) (hAd : A < d) (hm1 : 0 ≤ m1) (h12 : m1 < m2) :
    thresholdGrowth d m1 A < thresholdGrowth d m2 A := by
  have hs1 : 0 < d + m1 := by linarith
  have hs2 : 0 < d + m2 := by linarith
  have hprod : A ^ 2 < (d + m1) * (d + m2) := by nlinarith
  unfold thresholdGrowth
  rw [div_lt_div_iff₀ (by linarith : 0 < 4 * (d + m1)) (by linarith : 0 < 4 * (d + m2))]
  have hdiff : 0 < 4 * (m2 - m1) * ((d + m1) * (d + m2) - A ^ 2) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr h12)) (sub_pos.mpr hprod)
  have hid : (d + m2 - A) ^ 2 * (4 * (d + m1)) - (d + m1 - A) ^ 2 * (4 * (d + m2)) =
      4 * (m2 - m1) * ((d + m1) * (d + m2) - A ^ 2) := by ring
  linarith

/-- Partial collapse sensitivity: replacing `m` by `k * m` with `0 ≤ k < 1`
    strictly lowers the threshold growth rate when `m > 0`. -/
theorem partial_collapse_lowers_threshold {d A m k : ℝ}
    (hA0 : 0 ≤ A) (hAd : A < d) (hm : 0 < m) (hk0 : 0 ≤ k) (hk1 : k < 1) :
    thresholdGrowth d (k * m) A < thresholdGrowth d m A :=
  thresholdGrowth_strictMono_hazard hA0 hAd (mul_nonneg hk0 hm.le) (by nlinarith)

/-- If `A ≥ d + m`, no short sale pays even when the error has stopped growing (`g = 0`). -/
theorem no_bet_pays_when_hurdle_high {d m A : ℝ}
    (hdm : 0 < d + m) (hA : d + m ≤ A) :
    ∀ x : ℝ, 0 < x → x < 1 → shortFlowReturn d m 0 x < A := by
  intro x _ hx1
  unfold shortFlowReturn
  simp only [zero_div, sub_zero]
  nlinarith

/-- When the error stops growing (`g = 0`), a short sale pays iff `x ≥ A / (d + m)`. -/
theorem stationary_break_even {d m A x : ℝ} (hdm : 0 < d + m) :
    A ≤ shortFlowReturn d m 0 x ↔ A / (d + m) ≤ x := by
  unfold shortFlowReturn
  simp only [zero_div, sub_zero]
  constructor
  · intro h
    exact (div_le_iff₀ hdm).mpr (by linarith)
  · intro h
    have h1 : A ≤ x * (d + m) := (div_le_iff₀ hdm).mp h
    linarith

/-! ### Concrete nonvacuous witnesses instantiating the main theorems -/

/-- Simple exact witness: `d = 1`, `m = 0`, `A = 0`, `g* = 1/4`, `g = 1/2 > 1/4`. -/
theorem witness_simple :
    ∀ x : ℝ, 0 < x → x < 1 → shortFlowReturn 1 0 (1 / 2) x < 0 := by
  apply no_bet_pays_growing_error (by norm_num) (by norm_num) (by norm_num)
  unfold thresholdGrowth
  norm_num

/-- Worked example row 1 (`d = 3.5%`, `A = 0.5%`, `m = 0%`, `g = 5%`): `g* = 9/1400 < 1/20`. -/
theorem witness_worked_m0 :
    ∀ x : ℝ, 0 < x → x < 1 → shortFlowReturn (7 / 200) 0 (1 / 20) x < 1 / 200 := by
  apply no_bet_pays_growing_error (by norm_num) (by norm_num) (by norm_num)
  unfold thresholdGrowth
  norm_num

/-- Worked example row 2 (`m = 2%`, `g = 5%`): `g* = 1/88 < 1/20`. -/
theorem witness_worked_m2 :
    ∀ x : ℝ, 0 < x → x < 1 → shortFlowReturn (7 / 200) (1 / 50) (1 / 20) x < 1 / 200 := by
  apply no_bet_pays_growing_error (by norm_num) (by norm_num) (by norm_num)
  unfold thresholdGrowth
  norm_num

/-- Worked example row 3 (`m = 5%`, `g = 5%`): `g* = 8/425 < 1/20`. -/
theorem witness_worked_m5 :
    ∀ x : ℝ, 0 < x → x < 1 → shortFlowReturn (7 / 200) (1 / 20) (1 / 20) x < 1 / 200 := by
  apply no_bet_pays_growing_error (by norm_num) (by norm_num) (by norm_num)
  unfold thresholdGrowth
  norm_num

/-- Worked example row 4 (`m = 10%`, `g = 5%`): `g* = 169/5400 < 1/20`. -/
theorem witness_worked_m10 :
    ∀ x : ℝ, 0 < x → x < 1 → shortFlowReturn (7 / 200) (1 / 10) (1 / 20) x < 1 / 200 := by
  apply no_bet_pays_growing_error (by norm_num) (by norm_num) (by norm_num)
  unfold thresholdGrowth
  norm_num

/-- Worked example row 5 (`m = 17.5%`, `g = 5%`): `g* = 1681/33600 ≥ 1/20`, pays at `x* = 43/84`. -/
theorem witness_worked_m175_pays :
    (1 : ℝ) / 200 ≤
      shortFlowReturn (7 / 200) (7 / 40) (1 / 20) (peakErrorShare (7 / 200) (7 / 40) (1 / 200)) := by
  apply short_pays_at_peak_of_le_threshold (by norm_num) (by norm_num) (by norm_num)
  unfold thresholdGrowth
  norm_num

/-- Worked example row 6 (`m = 25%`, `g = 5%`): `g* = 98/1425 ≥ 1/20`, pays at `x* = 29/57`. -/
theorem witness_worked_m25_pays :
    (1 : ℝ) / 200 ≤
      shortFlowReturn (7 / 200) (1 / 4) (1 / 20) (peakErrorShare (7 / 200) (1 / 4) (1 / 200)) := by
  apply short_pays_at_peak_of_le_threshold (by norm_num) (by norm_num) (by norm_num)
  unfold thresholdGrowth
  norm_num

/-- Exact tightness witness at `m = 0%`: at `g = g* = 9/1400` and `x* = 4/7`, return equals `A`. -/
theorem witness_sharp_m0 :
    shortFlowReturn (7 / 200) 0 (9 / 1400) (4 / 7) = 1 / 200 := by
  unfold shortFlowReturn
  norm_num

end Result18

#print axioms Result18.priceFromError_eq_iff
#print axioms Result18.errorShare_priceFromError
#print axioms Result18.crash_fractional_drop
#print axioms Result18.discrete_expected_crash_return
#print axioms Result18.tendsto_discrete_expected_crash_return
#print axioms Result18.poisson_crash_prob_bounds
#print axioms Result18.tendsto_poisson_expected_crash_return
#print axioms Result18.log_price_eq
#print axioms Result18.log_price_eq_pos
#print axioms Result18.hasDerivAt_log_price
#print axioms Result18.hasDerivAt_log_price_pos
#print axioms Result18.hasDerivAt_price_rel_growth
#print axioms Result18.payoutYield_eq
#print axioms Result18.short_pre_crash_excess
#print axioms Result18.shortFlowReturn_eq_total
#print axioms Result18.shortFlowReturn_ge_iff_le_profitArch
#print axioms Result18.shortFlowReturn_lt_iff_profitArch_lt
#print axioms Result18.profitArch_complete_square
#print axioms Result18.profitArch_le_threshold
#print axioms Result18.profitArch_at_peak
#print axioms Result18.profitArch_factors_at_peak
#print axioms Result18.peakErrorShare_mem_Ico
#print axioms Result18.peakErrorShare_mem_Ioo
#print axioms Result18.profitArch_root_left
#print axioms Result18.profitArch_root_right
#print axioms Result18.no_bet_pays_growing_error
#print axioms Result18.no_bet_pays_growing_error_iff
#print axioms Result18.short_pays_at_peak_of_le_threshold
#print axioms Result18.thresholdGrowth_zero_hazard_zero_cost
#print axioms Result18.thresholdGrowth_zero_hazard_le_quarter
#print axioms Result18.thresholdGrowth_strictMono_hazard
#print axioms Result18.partial_collapse_lowers_threshold
#print axioms Result18.no_bet_pays_when_hurdle_high
#print axioms Result18.stationary_break_even
#print axioms Result18.witness_simple
#print axioms Result18.witness_worked_m0
#print axioms Result18.witness_worked_m2
#print axioms Result18.witness_worked_m5
#print axioms Result18.witness_worked_m10
#print axioms Result18.witness_worked_m175_pays
#print axioms Result18.witness_worked_m25_pays
#print axioms Result18.witness_sharp_m0
