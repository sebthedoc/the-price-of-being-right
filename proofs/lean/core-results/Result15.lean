/-
Result 15: Correctors live on wrong prices
Formalization draft for The Price of Being Right (Core Theorems Lean Track).

Source:
  wave218-big-results/core-lean/sources/result-15-correctors-live-on-wrong-prices.txt
  (monograph Theorems w:thm:mean, w:thm:both, Corollary w:cor:rule).

Target environment: Lean 4.36 + Mathlib (compiled on M4 via lean_slot.sh).
Policy: zero sorry, zero admit, zero native_decide, #print axioms on main theorems.
-/
import Mathlib

set_option autoImplicit false

open MeasureTheory intervalIntegral Filter Topology

namespace Result15

/-! ## 1. Parameters and Key Quantities -/

/-- Parameters for the fixed-unit mistake/corrector model of Result 15. -/
structure Params where
  a : ℝ          -- believer exit rate
  γ : ℝ          -- believer recruitment rate
  v : ℝ          -- maximum believer push
  L : ℝ          -- corrector stake per unit wealth
  y : ℝ          -- return rate per unit error
  δ : ℝ          -- corrector capital drain rate
  c : ℝ          -- return-chasing inflow strength
  h : ℝ := 0     -- optional yearly holding cost per unit staked
  ha : 0 < a
  hγ : 0 < γ
  hv : 0 < v
  hL : 0 < L
  hy : 0 < y
  hδ : 0 < δ
  hc : 0 ≤ c
  hh : 0 ≤ h
  hLv : L * v < 1

/-- Believer reproduction number `n = γ / a`. -/
noncomputable def nRepro (p : Params) : ℝ := p.γ / p.a

/-- Corrector reproduction number at full error `v`: `m = L y v (1 + c) / δ`. -/
noncomputable def mRepro (p : Params) : ℝ := p.L * p.y * p.v * (1 + p.c) / p.δ

/-- Zero-growth long-run mean error `e_m = δ / (L y (1 + c))`. -/
noncomputable def eMean (p : Params) : ℝ := p.δ / (p.L * p.y * (1 + p.c))

/-- Zero-growth mean error with yearly holding bill `h`: `e_m(h) = e_m + h / y`. -/
noncomputable def eMeanWithHold (p : Params) : ℝ := eMean p + p.h / p.y

/-- Standalone error `E = v (1 - 1 / n)` for `j = 0` and `n > 1`. -/
noncomputable def standaloneError (p : Params) : ℝ := p.v * (1 - 1 / nRepro p)

/-- Critical drain rate `δ* = L y (1 + c) E` where `e_m = E`. -/
noncomputable def criticalDelta (p : Params) : ℝ :=
  p.L * p.y * (1 + p.c) * standaloneError p

lemma one_add_c_pos (p : Params) : 0 < 1 + p.c := by linarith [p.hc]

lemma nRepro_pos (p : Params) : 0 < nRepro p := div_pos p.hγ p.ha

lemma mRepro_pos (p : Params) : 0 < mRepro p := by
  unfold mRepro
  exact div_pos (mul_pos (mul_pos (mul_pos p.hL p.hy) p.hv) (one_add_c_pos p)) p.hδ

lemma eMean_pos (p : Params) : 0 < eMean p := by
  unfold eMean
  exact div_pos p.hδ (mul_pos (mul_pos p.hL p.hy) (one_add_c_pos p))

lemma eMeanWithHold_pos (p : Params) : 0 < eMeanWithHold p := by
  unfold eMeanWithHold
  have h1 : 0 ≤ p.h / p.y := div_nonneg p.hh (le_of_lt p.hy)
  linarith [eMean_pos p]

/-! ## 2. Exact Algebraic Identities, Thresholds, and Monotonicity -/

/-- Exact relation `e_m = v / m`. -/
theorem eMean_eq_v_div_mRepro (p : Params) : eMean p = p.v / mRepro p := by
  unfold eMean mRepro
  have hL : p.L ≠ 0 := ne_of_gt p.hL
  have hy : p.y ≠ 0 := ne_of_gt p.hy
  have hv : p.v ≠ 0 := ne_of_gt p.hv
  have hδ : p.δ ≠ 0 := ne_of_gt p.hδ
  have hc : 1 + p.c ≠ 0 := ne_of_gt (one_add_c_pos p)
  field_simp

/-- Difference `E - e_m = v (1 - 1/n - 1/m)`. -/
theorem standaloneError_sub_eMean (p : Params) :
    standaloneError p - eMean p = p.v * (1 - 1 / nRepro p - 1 / mRepro p) := by
  rw [eMean_eq_v_div_mRepro]
  unfold standaloneError
  have hm : mRepro p ≠ 0 := ne_of_gt (mRepro_pos p)
  field_simp

/-- Coexistence equivalence (Theorem `w:thm:both`): `e_m < E ↔ 1/n + 1/m < 1`. -/
theorem coexist_iff (p : Params) :
    eMean p < standaloneError p ↔ 1 / nRepro p + 1 / mRepro p < 1 := by
  have hv : 0 < p.v := p.hv
  have hdiff := standaloneError_sub_eMean p
  constructor
  · intro h
    have hpos : 0 < p.v * (1 - 1 / nRepro p - 1 / mRepro p) := by linarith
    have hpos' : 0 < 1 - 1 / nRepro p - 1 / mRepro p := by
      nlinarith
    linarith
  · intro h
    have hpos' : 0 < 1 - 1 / nRepro p - 1 / mRepro p := by linarith
    have hpos : 0 < p.v * (1 - 1 / nRepro p - 1 / mRepro p) := mul_pos hv hpos'
    linarith

/-- Boundary equivalence: `e_m = E ↔ 1/n + 1/m = 1`. -/
theorem boundary_iff (p : Params) :
    eMean p = standaloneError p ↔ 1 / nRepro p + 1 / mRepro p = 1 := by
  have hv : p.v ≠ 0 := ne_of_gt p.hv
  have hdiff := standaloneError_sub_eMean p
  constructor
  · intro h
    have h0 : p.v * (1 - 1 / nRepro p - 1 / mRepro p) = 0 := by linarith
    have h0' : 1 - 1 / nRepro p - 1 / mRepro p = 0 := (mul_eq_zero.mp h0).resolve_left hv
    linarith
  · intro h
    have h0' : 1 - 1 / nRepro p - 1 / mRepro p = 0 := by linarith
    rw [h0', mul_zero] at hdiff
    linarith

/-- Extinction equivalence: `E < e_m ↔ 1 < 1/n + 1/m`. -/
theorem extinct_iff (p : Params) :
    standaloneError p < eMean p ↔ 1 < 1 / nRepro p + 1 / mRepro p := by
  have hv : 0 < p.v := p.hv
  have hdiff := standaloneError_sub_eMean p
  constructor
  · intro h
    have hneg : p.v * (1 - 1 / nRepro p - 1 / mRepro p) < 0 := by linarith
    have hneg' : 1 - 1 / nRepro p - 1 / mRepro p < 0 := by nlinarith
    linarith
  · intro h
    have hneg' : 1 - 1 / nRepro p - 1 / mRepro p < 0 := by linarith
    have hneg : p.v * (1 - 1 / nRepro p - 1 / mRepro p) < 0 := mul_neg_of_pos_of_neg hv hneg'
    linarith

/-- Holding-bill coexistence equivalence:
`e_m + h/y < E ↔ 1/n + 1/m + h/(yv) < 1`. -/
theorem coexist_with_hold_iff (p : Params) :
    eMeanWithHold p < standaloneError p ↔
      1 / nRepro p + 1 / mRepro p + p.h / (p.y * p.v) < 1 := by
  have hdiff : standaloneError p - eMeanWithHold p =
      p.v * (1 - 1 / nRepro p - 1 / mRepro p - p.h / (p.y * p.v)) := by
    unfold eMeanWithHold
    have hs := standaloneError_sub_eMean p
    have hy : p.y ≠ 0 := ne_of_gt p.hy
    have hv : p.v ≠ 0 := ne_of_gt p.hv
    have hterm : p.v * (p.h / (p.y * p.v)) = p.h / p.y := by field_simp
    linarith
  have hv : 0 < p.v := p.hv
  constructor
  · intro h
    have hpos : 0 < p.v * (1 - 1 / nRepro p - 1 / mRepro p - p.h / (p.y * p.v)) := by linarith
    have hpos' : 0 < 1 - 1 / nRepro p - 1 / mRepro p - p.h / (p.y * p.v) := by nlinarith
    linarith
  · intro h
    have hpos' : 0 < 1 - 1 / nRepro p - 1 / mRepro p - p.h / (p.y * p.v) := by linarith
    have hpos : 0 < p.v * (1 - 1 / nRepro p - 1 / mRepro p - p.h / (p.y * p.v)) :=
      mul_pos hv hpos'
    linarith

/-- Critical drain rate characterization: `e_m < E ↔ δ < δ*`. -/
theorem eMean_lt_standalone_iff_delta_lt (p : Params) :
    eMean p < standaloneError p ↔ p.δ < criticalDelta p := by
  unfold eMean criticalDelta
  have hden : 0 < p.L * p.y * (1 + p.c) :=
    mul_pos (mul_pos p.hL p.hy) (one_add_c_pos p)
  rw [div_lt_iff₀ hden, mul_comm]

/-- Return-chasing lowers the zero-growth mean error by the exact factor `1 / (1 + c)`. -/
theorem eMean_chasing_factor (p : Params) :
    eMean p = (p.δ / (p.L * p.y)) / (1 + p.c) := by
  unfold eMean
  have hL : p.L ≠ 0 := ne_of_gt p.hL
  have hy : p.y ≠ 0 := ne_of_gt p.hy
  have hc : 1 + p.c ≠ 0 := ne_of_gt (one_add_c_pos p)
  field_simp

/-- Scaling the drain rate `δ` by `k` scales `e_m` by `k` (Corollary `w:cor:rule`). -/
theorem eMean_scale_delta (p : Params) (k : ℝ) (hk : 0 < k) :
    eMean { p with δ := k * p.δ, hδ := mul_pos hk p.hδ } = k * eMean p := by
  unfold eMean
  dsimp only
  have hden : p.L * p.y * (1 + p.c) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos p.hL p.hy) (one_add_c_pos p))
  field_simp

/-- Halving the drain rate halves the zero-growth mean error (Corollary `w:cor:rule`). -/
theorem eMean_halving_delta (p : Params) :
    eMean { p with δ := p.δ / 2, hδ := div_pos p.hδ (by norm_num) } = eMean p / 2 := by
  unfold eMean
  dsimp only
  have hden : p.L * p.y * (1 + p.c) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos p.hL p.hy) (one_add_c_pos p))
  field_simp

/-- `e_m` is strictly increasing in the drain rate `δ`. -/
theorem eMean_strictMono_delta (L y c δ₁ δ₂ : ℝ)
    (hL : 0 < L) (hy : 0 < y) (hc : 0 ≤ c) (hδ : δ₁ < δ₂) :
    δ₁ / (L * y * (1 + c)) < δ₂ / (L * y * (1 + c)) := by
  have hden : 0 < L * y * (1 + c) := mul_pos (mul_pos hL hy) (by linarith)
  exact div_lt_div_of_pos_right hδ hden

/-- `e_m` is strictly decreasing in the return-chasing strength `c ≥ 0`. -/
theorem eMean_strictAnti_c (L y δ c₁ c₂ : ℝ)
    (hL : 0 < L) (hy : 0 < y) (hδ : 0 < δ) (hc1 : 0 ≤ c₁) (hc : c₁ < c₂) :
    δ / (L * y * (1 + c₂)) < δ / (L * y * (1 + c₁)) := by
  have hden1 : 0 < L * y * (1 + c₁) := mul_pos (mul_pos hL hy) (by linarith)
  have hlt : L * y * (1 + c₁) < L * y * (1 + c₂) := by nlinarith
  exact div_lt_div_of_pos_left hδ hden1 hlt

/-- `e_m` is independent of believer eagerness `γ` (and `a`, `v`). -/
theorem eMean_indep_gamma (p : Params) (γ' : ℝ) (hγ' : 0 < γ') :
    eMean { p with γ := γ', hγ := hγ' } = eMean p := rfl

/-- Doubling starting capital `w₀` extends the quiet spell by `(ln 2) / δ` years
under pure exponential drain `w(t) = w₀ e^{-δ t}` to threshold `w_star`. -/
theorem quiet_spell_doubling_wealth (w₀ w_star δ : ℝ)
    (hw₀ : 0 < w₀) (hws : 0 < w_star) (_hδ : δ ≠ 0) :
    Real.log (2 * w₀ / w_star) / δ - Real.log (w₀ / w_star) / δ = Real.log 2 / δ := by
  have h1 : 2 * w₀ / w_star = 2 * (w₀ / w_star) := by ring
  rw [h1, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt (div_pos hw₀ hws))]
  ring

/-! ## 3. Governing ODE Derivatives and Exact Integral Identities (`w:thm:mean`) -/

/-- Exact derivative identity: if `dw/dt = w (r + c I - δ)` with `w > 0` and
`r = L (y e - de/dt)`, then `d(ln w + L e)/dt = -δ + L y e + c I`. -/
theorem hasDerivAt_log_w_add_Le
    {w e e' r I_delay : ℝ → ℝ} {L y δ c t : ℝ}
    (hw_pos : w t ≠ 0)
    (hw : HasDerivAt w (w t * (r t + c * I_delay t - δ)) t)
    (he : HasDerivAt e (e' t) t)
    (hr : r t = L * (y * e t - e' t)) :
    HasDerivAt (fun s => Real.log (w s) + L * e s) (-δ + L * y * e t + c * I_delay t) t := by
  have hlog : HasDerivAt (fun s => Real.log (w s)) (r t + c * I_delay t - δ) t := by
    have h := hw.log hw_pos
    refine h.congr_deriv ?_
    field_simp
  have hLe : HasDerivAt (fun s => L * e s) (L * e' t) t := he.const_mul L
  refine (hlog.add hLe).congr_deriv ?_
  rw [hr]
  ring

/-- Integrated instant return identity: `∫₀ᵀ r = L y ∫₀ᵀ e - L (e(T) - e(0))`. -/
theorem integral_instant_return
    {e e' r : ℝ → ℝ} {L y T : ℝ}
    (he : ∀ t ∈ Set.uIcc 0 T, HasDerivAt e (e' t) t)
    (he_int : IntervalIntegrable e volume 0 T)
    (he'_int : IntervalIntegrable e' volume 0 T)
    (hr : ∀ t ∈ Set.uIcc 0 T, r t = L * (y * e t - e' t)) :
    ∫ t in (0 : ℝ)..T, r t = L * y * (∫ t in (0 : ℝ)..T, e t) - L * (e T - e 0) := by
  have hcongr : ∫ t in (0 : ℝ)..T, r t =
      ∫ t in (0 : ℝ)..T, (L * y * e t - L * e' t) := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [hr t ht]
    ring
  rw [hcongr]
  have h1 : IntervalIntegrable (fun t => L * y * e t) volume 0 T := he_int.const_mul (L * y)
  have h2 : IntervalIntegrable (fun t => L * e' t) volume 0 T := he'_int.const_mul L
  rw [intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt he he'_int]

/-- Exact integrated identity for general `c`:
`(1 + c) L y ∫₀ᵀ e - δ T = (ln w(T) - ln w(0)) + (1 + c) L (e(T) - e(0)) + c R_transit(T)`. -/
theorem general_c_integral_identity
    {w e e' r I_delay : ℝ → ℝ} {L y δ c T : ℝ}
    (hw_pos : ∀ t ∈ Set.uIcc 0 T, w t ≠ 0)
    (hw : ∀ t ∈ Set.uIcc 0 T, HasDerivAt w (w t * (r t + c * I_delay t - δ)) t)
    (he : ∀ t ∈ Set.uIcc 0 T, HasDerivAt e (e' t) t)
    (hr : ∀ t ∈ Set.uIcc 0 T, r t = L * (y * e t - e' t))
    (he_int : IntervalIntegrable e volume 0 T)
    (he'_int : IntervalIntegrable e' volume 0 T)
    (hI_int : IntervalIntegrable I_delay volume 0 T) :
    (1 + c) * L * y * (∫ t in (0 : ℝ)..T, e t) - δ * T =
      (Real.log (w T) - Real.log (w 0)) + (1 + c) * L * (e T - e 0) +
        c * ((∫ t in (0 : ℝ)..T, r t) - (∫ t in (0 : ℝ)..T, I_delay t)) := by
  have hderiv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun s => Real.log (w s) + L * e s) (-δ + L * y * e t + c * I_delay t) t :=
    fun t ht => hasDerivAt_log_w_add_Le (hw_pos t ht) (hw t ht) (he t ht) (hr t ht)
  have hconst_int : IntervalIntegrable (fun _ : ℝ => -δ) volume 0 T := intervalIntegrable_const
  have hLy_int : IntervalIntegrable (fun t => L * y * e t) volume 0 T := he_int.const_mul (L * y)
  have hcI_int : IntervalIntegrable (fun t => c * I_delay t) volume 0 T := hI_int.const_mul c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hconst_int.add hLy_int).add hcI_int)
  rw [intervalIntegral.integral_add (hconst_int.add hLy_int) hcI_int,
      intervalIntegral.integral_add hconst_int hLy_int,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hftc
  have hr_int := integral_instant_return he he_int he'_int hr
  simp only [sub_zero, smul_eq_mul] at hftc
  rw [hr_int]
  linear_combination hftc

/-- Special case `c = 0`:
`L y ∫₀ᵀ e - δ T = (ln w(T) + L e(T)) - (ln w(0) + L e(0))`. -/
theorem c_zero_exact_integral_identity
    {w e e' r I_delay : ℝ → ℝ} {L y δ T : ℝ}
    (hw_pos : ∀ t ∈ Set.uIcc 0 T, w t ≠ 0)
    (hw : ∀ t ∈ Set.uIcc 0 T, HasDerivAt w (w t * (r t + 0 * I_delay t - δ)) t)
    (he : ∀ t ∈ Set.uIcc 0 T, HasDerivAt e (e' t) t)
    (hr : ∀ t ∈ Set.uIcc 0 T, r t = L * (y * e t - e' t))
    (he_int : IntervalIntegrable e volume 0 T)
    (he'_int : IntervalIntegrable e' volume 0 T)
    (hI_int : IntervalIntegrable I_delay volume 0 T) :
    L * y * (∫ t in (0 : ℝ)..T, e t) - δ * T =
      (Real.log (w T) + L * e T) - (Real.log (w 0) + L * e 0) := by
  have h := general_c_integral_identity hw_pos hw he hr he_int he'_int hI_int
  linear_combination h

/-- Strategy comparison for `c = 0`: any two paths differ in total integrated error
only by the boundary change in `ln w + L e`. -/
theorem c_zero_strategy_comparison
    {w₁ e₁ e₁' r₁ I₁ w₂ e₂ e₂' r₂ I₂ : ℝ → ℝ} {L y δ T : ℝ}
    (hw₁_pos : ∀ t ∈ Set.uIcc 0 T, w₁ t ≠ 0)
    (hw₁ : ∀ t ∈ Set.uIcc 0 T, HasDerivAt w₁ (w₁ t * (r₁ t + 0 * I₁ t - δ)) t)
    (he₁ : ∀ t ∈ Set.uIcc 0 T, HasDerivAt e₁ (e₁' t) t)
    (hr₁ : ∀ t ∈ Set.uIcc 0 T, r₁ t = L * (y * e₁ t - e₁' t))
    (he₁_int : IntervalIntegrable e₁ volume 0 T)
    (he₁'_int : IntervalIntegrable e₁' volume 0 T)
    (hI₁_int : IntervalIntegrable I₁ volume 0 T)
    (hw₂_pos : ∀ t ∈ Set.uIcc 0 T, w₂ t ≠ 0)
    (hw₂ : ∀ t ∈ Set.uIcc 0 T, HasDerivAt w₂ (w₂ t * (r₂ t + 0 * I₂ t - δ)) t)
    (he₂ : ∀ t ∈ Set.uIcc 0 T, HasDerivAt e₂ (e₂' t) t)
    (hr₂ : ∀ t ∈ Set.uIcc 0 T, r₂ t = L * (y * e₂ t - e₂' t))
    (he₂_int : IntervalIntegrable e₂ volume 0 T)
    (he₂'_int : IntervalIntegrable e₂' volume 0 T)
    (hI₂_int : IntervalIntegrable I₂ volume 0 T) :
    L * y * ((∫ t in (0 : ℝ)..T, e₁ t) - (∫ t in (0 : ℝ)..T, e₂ t)) =
      ((Real.log (w₁ T) + L * e₁ T) - (Real.log (w₁ 0) + L * e₁ 0)) -
        ((Real.log (w₂ T) + L * e₂ T) - (Real.log (w₂ 0) + L * e₂ 0)) := by
  have h1 := c_zero_exact_integral_identity hw₁_pos hw₁ he₁ hr₁ he₁_int he₁'_int hI₁_int
  have h2 := c_zero_exact_integral_identity hw₂_pos hw₂ he₂ hr₂ he₂_int he₂'_int hI₂_int
  linarith

/-- Uniform bound on any return slice `∫_a^b r = L y ∫_a^b e - L (e(b) - e(a))`
using only `0 ≤ e ≤ v` (no pointwise bound on `e'` needed). -/
theorem in_transit_slice_bound
    {e : ℝ → ℝ} {L y v a b : ℝ}
    (hL : 0 ≤ L) (hy : 0 ≤ y) (hab : a ≤ b)
    (he_int : IntervalIntegrable e volume a b)
    (he_lo : ∀ t ∈ Set.Icc a b, 0 ≤ e t)
    (he_hi : ∀ t ∈ Set.Icc a b, e t ≤ v) :
    |L * y * (∫ t in a..b, e t) - L * (e b - e a)| ≤ L * y * v * (b - a) + L * v := by
  have hint_lo : 0 ≤ ∫ t in a..b, e t := by
    have h0 := intervalIntegral.integral_mono_on hab intervalIntegrable_const he_int he_lo
    simpa using h0
  have hint_hi : ∫ t in a..b, e t ≤ v * (b - a) := by
    have h1 := intervalIntegral.integral_mono_on hab he_int intervalIntegrable_const he_hi
    simpa [smul_eq_mul, mul_comm] using h1
  have hab_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hLy_nn : 0 ≤ L * y := mul_nonneg hL hy
  have hterm1 : |L * y * (∫ t in a..b, e t)| ≤ L * y * v * (b - a) := by
    rw [abs_of_nonneg (mul_nonneg hLy_nn hint_lo)]
    have hmul := mul_le_mul_of_nonneg_left hint_hi hLy_nn
    linarith
  have hea_lo : 0 ≤ e a := he_lo a ⟨le_rfl, hab⟩
  have hea_hi : e a ≤ v := he_hi a ⟨le_rfl, hab⟩
  have heb_lo : 0 ≤ e b := he_lo b ⟨hab, le_rfl⟩
  have heb_hi : e b ≤ v := he_hi b ⟨hab, le_rfl⟩
  have hterm2 : |L * (e b - e a)| ≤ L * v := by
    rw [abs_mul, abs_of_nonneg hL]
    have hsub : |e b - e a| ≤ v := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_left hsub hL
  calc |L * y * (∫ t in a..b, e t) - L * (e b - e a)|
      ≤ |L * y * (∫ t in a..b, e t)| + |L * (e b - e a)| := abs_sub _ _
    _ ≤ L * y * v * (b - a) + L * v := add_le_add hterm1 hterm2

/-! ## 4. Long-Run Mean Convergence and Upper Bound (Theorem `w:thm:mean`) -/

/-- Exact deviation of the time-average error from `e_m` on `[0, T]`. -/
theorem mean_error_sub_eMean_eq (p : Params)
    {w e R : ℝ → ℝ} {T : ℝ} (hT : T ≠ 0)
    (hid : (1 + p.c) * p.L * p.y * (∫ t in (0 : ℝ)..T, e t) - p.δ * T =
      (Real.log (w T) - Real.log (w 0)) + (1 + p.c) * p.L * (e T - e 0) + p.c * R T) :
    (1 / T) * (∫ t in (0 : ℝ)..T, e t) - eMean p =
      ((Real.log (w T) - Real.log (w 0)) + (1 + p.c) * p.L * (e T - e 0) + p.c * R T) /
        ((1 + p.c) * p.L * p.y * T) := by
  unfold eMean
  have hL : p.L ≠ 0 := ne_of_gt p.hL
  have hy : p.y ≠ 0 := ne_of_gt p.hy
  have hc : 1 + p.c ≠ 0 := ne_of_gt (one_add_c_pos p)
  have hnum : (1 + p.c) * p.L * p.y * (∫ t in (0 : ℝ)..T, e t) - p.δ * T =
      (Real.log (w T) - Real.log (w 0)) + (1 + p.c) * p.L * (e T - e 0) + p.c * R T := hid
  rw [← hnum]
  field_simp

/-- Uniform `O(1/T)` error bound on `|(1/T) ∫₀ᵀ e - e_m|` when `w` is bounded
away from `0` and `∞`, `0 ≤ e ≤ v`, and `|R(T)| ≤ C`. -/
theorem mean_error_abs_sub_le (p : Params)
    {w e R : ℝ → ℝ} {w_lo w_hi C T : ℝ}
    (hw_lo : 0 < w_lo) (hT : 0 < T)
    (hwT_lo : w_lo ≤ w T) (hwT_hi : w T ≤ w_hi)
    (hw0_lo : w_lo ≤ w 0) (hw0_hi : w 0 ≤ w_hi)
    (heT_lo : 0 ≤ e T) (heT_hi : e T ≤ p.v)
    (he0_lo : 0 ≤ e 0) (he0_hi : e 0 ≤ p.v)
    (hR : |R T| ≤ C)
    (hid : (1 + p.c) * p.L * p.y * (∫ t in (0 : ℝ)..T, e t) - p.δ * T =
      (Real.log (w T) - Real.log (w 0)) + (1 + p.c) * p.L * (e T - e 0) + p.c * R T) :
    |(1 / T) * (∫ t in (0 : ℝ)..T, e t) - eMean p| ≤
      ((Real.log w_hi - Real.log w_lo + (1 + p.c) * p.L * p.v + p.c * C) /
        ((1 + p.c) * p.L * p.y)) / T := by
  rw [mean_error_sub_eMean_eq p (ne_of_gt hT) hid]
  have hden_base : 0 < (1 + p.c) * p.L * p.y :=
    mul_pos (mul_pos (one_add_c_pos p) p.hL) p.hy
  have hden : 0 < (1 + p.c) * p.L * p.y * T := mul_pos hden_base hT
  have hw_lo_le_hi : w_lo ≤ w_hi := le_trans hwT_lo hwT_hi
  have hlogT_lo : Real.log w_lo ≤ Real.log (w T) := Real.log_le_log hw_lo hwT_lo
  have hlogT_hi : Real.log (w T) ≤ Real.log w_hi :=
    Real.log_le_log (lt_of_lt_of_le hw_lo hwT_lo) hwT_hi
  have hlog0_lo : Real.log w_lo ≤ Real.log (w 0) := Real.log_le_log hw_lo hw0_lo
  have hlog0_hi : Real.log (w 0) ≤ Real.log w_hi :=
    Real.log_le_log (lt_of_lt_of_le hw_lo hw0_lo) hw0_hi
  have h1 : |Real.log (w T) - Real.log (w 0)| ≤ Real.log w_hi - Real.log w_lo :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |(1 + p.c) * p.L * (e T - e 0)| ≤ (1 + p.c) * p.L * p.v := by
    have hcoeff : 0 ≤ (1 + p.c) * p.L := le_of_lt (mul_pos (one_add_c_pos p) p.hL)
    rw [abs_mul, abs_of_nonneg hcoeff]
    have hsub : |e T - e 0| ≤ p.v := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_left hsub hcoeff
  have h3 : |p.c * R T| ≤ p.c * C := by
    rw [abs_mul, abs_of_nonneg p.hc]
    exact mul_le_mul_of_nonneg_left hR p.hc
  have hnum_le :
      |(Real.log (w T) - Real.log (w 0)) + (1 + p.c) * p.L * (e T - e 0) + p.c * R T| ≤
        Real.log w_hi - Real.log w_lo + (1 + p.c) * p.L * p.v + p.c * C := by
    calc |(Real.log (w T) - Real.log (w 0)) + (1 + p.c) * p.L * (e T - e 0) + p.c * R T|
        ≤ |(Real.log (w T) - Real.log (w 0)) + (1 + p.c) * p.L * (e T - e 0)| + |p.c * R T| :=
          abs_add_le _ _
      _ ≤ |Real.log (w T) - Real.log (w 0)| + |(1 + p.c) * p.L * (e T - e 0)| + |p.c * R T| := by
          linarith [abs_add_le (Real.log (w T) - Real.log (w 0)) ((1 + p.c) * p.L * (e T - e 0))]
      _ ≤ Real.log w_hi - Real.log w_lo + (1 + p.c) * p.L * p.v + p.c * C := by linarith
  rw [abs_div, abs_of_pos hden, div_div]
  exact div_le_div_of_nonneg_right hnum_le (le_of_lt hden)

/-- **Theorem `w:thm:mean` (exact long-run mean error)**:
If corrector wealth stays uniformly bounded in `[w_lo, w_hi]` with `0 < w_lo`,
error stays in `[0, v]`, and the in-transit remainder stays bounded by `C`, then
`(1/T) ∫₀ᵀ e(t) dt → e_m` as `T → ∞`. -/
theorem tendsto_mean_error_eMean (p : Params)
    {w e R : ℝ → ℝ} {w_lo w_hi C : ℝ}
    (hw_lo : 0 < w_lo)
    (hw0_lo : w_lo ≤ w 0) (hw0_hi : w 0 ≤ w_hi)
    (he0_lo : 0 ≤ e 0) (he0_hi : e 0 ≤ p.v)
    (hbound : ∀ᶠ T in atTop,
      w_lo ≤ w T ∧ w T ≤ w_hi ∧ 0 ≤ e T ∧ e T ≤ p.v ∧ |R T| ≤ C ∧
        (1 + p.c) * p.L * p.y * (∫ t in (0 : ℝ)..T, e t) - p.δ * T =
          (Real.log (w T) - Real.log (w 0)) + (1 + p.c) * p.L * (e T - e 0) + p.c * R T) :
    Tendsto (fun T : ℝ => (1 / T) * (∫ t in (0 : ℝ)..T, e t)) atTop (nhds (eMean p)) := by
  let B : ℝ := (Real.log w_hi - Real.log w_lo + (1 + p.c) * p.L * p.v + p.c * C) /
    ((1 + p.c) * p.L * p.y)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := B)).div_atTop tendsto_id)
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with T hT hTpos
  rcases hT with ⟨hwT_lo, hwT_hi, heT_lo, heT_hi, hR, hid⟩
  simp only [Real.norm_eq_abs, abs_abs, id_eq]
  exact mean_error_abs_sub_le p hw_lo hTpos hwT_lo hwT_hi hw0_lo hw0_hi
    heT_lo heT_hi he0_lo he0_hi hR hid

/-- Upper bound when `w` may die out: only an upper bound `w(T) ≤ w_hi` is needed. -/
theorem mean_error_le_eMean_add_bound (p : Params)
    {w e R : ℝ → ℝ} {w_hi C T : ℝ}
    (_hw0_pos : 0 < w 0) (hwT_pos : 0 < w T) (hT : 0 < T)
    (hwT_hi : w T ≤ w_hi)
    (heT_hi : e T ≤ p.v) (he0_lo : 0 ≤ e 0)
    (hR : |R T| ≤ C)
    (hid : (1 + p.c) * p.L * p.y * (∫ t in (0 : ℝ)..T, e t) - p.δ * T =
      (Real.log (w T) - Real.log (w 0)) + (1 + p.c) * p.L * (e T - e 0) + p.c * R T) :
    (1 / T) * (∫ t in (0 : ℝ)..T, e t) ≤
      eMean p + ((Real.log w_hi - Real.log (w 0) + (1 + p.c) * p.L * p.v + p.c * C) /
        ((1 + p.c) * p.L * p.y)) / T := by
  have heq := mean_error_sub_eMean_eq p (ne_of_gt hT) hid
  have hden_base : 0 < (1 + p.c) * p.L * p.y :=
    mul_pos (mul_pos (one_add_c_pos p) p.hL) p.hy
  have hden : 0 < (1 + p.c) * p.L * p.y * T := mul_pos hden_base hT
  have hlog : Real.log (w T) ≤ Real.log w_hi := Real.log_le_log hwT_pos hwT_hi
  have he : (1 + p.c) * p.L * (e T - e 0) ≤ (1 + p.c) * p.L * p.v := by
    have hcoeff : 0 ≤ (1 + p.c) * p.L := le_of_lt (mul_pos (one_add_c_pos p) p.hL)
    exact mul_le_mul_of_nonneg_left (by linarith) hcoeff
  have hRc : p.c * R T ≤ p.c * C :=
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hR) p.hc
  have hfrac :
      ((Real.log (w T) - Real.log (w 0)) + (1 + p.c) * p.L * (e T - e 0) + p.c * R T) /
        ((1 + p.c) * p.L * p.y * T) ≤
      ((Real.log w_hi - Real.log (w 0) + (1 + p.c) * p.L * p.v + p.c * C) /
        ((1 + p.c) * p.L * p.y)) / T := by
    rw [div_div]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
  linarith

/-! ## 5. Believer ODE Mean Bound & Extinction Contradiction (`w:thm:both`) -/

/-- Exact derivative of `ln F` along the `j = 0` believer ODE:
`dF/dt = -a F + γ e (1 - F/v) ⇒ d(ln F)/dt = -a + γ (e/F - e/v)`. -/
theorem hasDerivAt_log_F
    {F e : ℝ → ℝ} {a γ v t : ℝ}
    (hF_pos : F t ≠ 0) (hv : v ≠ 0)
    (hF : HasDerivAt F (-a * F t + γ * e t * (1 - F t / v)) t) :
    HasDerivAt (fun s => Real.log (F s)) (-a + γ * (e t / F t - e t / v)) t := by
  have h := hF.log hF_pos
  refine h.congr_deriv ?_
  field_simp

/-- Pointwise upper bound on `d(ln F)/dt` using `e ≤ F`:
`-a + γ (e/F - e/v) ≤ (γ/v) (E - e)`. -/
theorem log_F_deriv_le (p : Params) {Ft et : ℝ}
    (hF : 0 < Ft) (heF : et ≤ Ft) :
    -p.a + p.γ * (et / Ft - et / p.v) ≤ (p.γ / p.v) * (standaloneError p - et) := by
  have hratio : et / Ft ≤ 1 := (div_le_one hF).mpr heF
  have ha : p.a ≠ 0 := ne_of_gt p.ha
  have hγ : p.γ ≠ 0 := ne_of_gt p.hγ
  have hv : p.v ≠ 0 := ne_of_gt p.hv
  have hrhs : (p.γ / p.v) * (standaloneError p - et) = -p.a + p.γ * (1 - et / p.v) := by
    unfold standaloneError nRepro
    field_simp
    ring
  rw [hrhs]
  nlinarith [p.hγ]

/-- Integrated believer upper bound on the mean error when `F` stays bounded below by `F_lo > 0`:
`(1/T) ∫₀ᵀ e ≤ E + (v (ln F(0) - ln F_lo) / γ) / T`. -/
theorem mean_error_le_standalone_add_bound (p : Params)
    {F e : ℝ → ℝ} {F_lo T : ℝ}
    (hF_lo : 0 < F_lo) (hT : 0 < T)
    (hF_pos : ∀ t ∈ Set.Icc 0 T, 0 < F t)
    (hF_ge : F_lo ≤ F T)
    (hF_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt F (-p.a * F t + p.γ * e t * (1 - F t / p.v)) t)
    (he_le_F : ∀ t ∈ Set.Icc 0 T, e t ≤ F t)
    (he_int : IntervalIntegrable e volume 0 T)
    (hlogF'_int : IntervalIntegrable (fun t => -p.a + p.γ * (e t / F t - e t / p.v)) volume 0 T) :
    (1 / T) * (∫ t in (0 : ℝ)..T, e t) ≤
      standaloneError p + (p.v * (Real.log (F 0) - Real.log F_lo) / p.γ) / T := by
  have hderiv_uIcc : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun s => Real.log (F s)) (-p.a + p.γ * (e t / F t - e t / p.v)) t := by
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hT)] at ht
    exact hasDerivAt_log_F (ne_of_gt (hF_pos t ht)) (ne_of_gt p.hv) (hF_deriv t ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_uIcc hlogF'_int
  have hupper_int : IntervalIntegrable
      (fun t => (p.γ / p.v) * (standaloneError p - e t)) volume 0 T :=
    (intervalIntegrable_const.sub he_int).const_mul (p.γ / p.v)
  have hmono := intervalIntegral.integral_mono_on (le_of_lt hT) hlogF'_int hupper_int
    (fun t ht => log_F_deriv_le p (hF_pos t ht) (he_le_F t ht))
  rw [hftc,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const he_int,
      intervalIntegral.integral_const] at hmono
  simp only [sub_zero, smul_eq_mul] at hmono
  have hlog_ge : Real.log F_lo ≤ Real.log (F T) := Real.log_le_log hF_lo hF_ge
  have hcomb : Real.log F_lo - Real.log (F 0) ≤
      (p.γ / p.v) * (T * standaloneError p - ∫ t in (0 : ℝ)..T, e t) := by linarith
  have hγ : 0 < p.γ := p.hγ
  have hv : 0 < p.v := p.hv
  have hmul : (p.v / p.γ) * (Real.log F_lo - Real.log (F 0)) ≤
      T * standaloneError p - ∫ t in (0 : ℝ)..T, e t := by
    have hcoeff : 0 < p.v / p.γ := div_pos hv hγ
    have := mul_le_mul_of_nonneg_left hcomb (le_of_lt hcoeff)
    have hcancel : (p.v / p.γ) * (p.γ / p.v) = 1 := by field_simp
    rw [← mul_assoc, hcancel, one_mul] at this
    exact this
  have hdiv : (1 / T) * (∫ t in (0 : ℝ)..T, e t) ≤
      standaloneError p + (p.v * (Real.log (F 0) - Real.log F_lo) / p.γ) / T := by
    have hTne : T ≠ 0 := ne_of_gt hT
    have hγne : p.γ ≠ 0 := ne_of_gt hγ
    have h1 : (∫ t in (0 : ℝ)..T, e t) ≤
        T * standaloneError p + p.v * (Real.log (F 0) - Real.log F_lo) / p.γ := by
      have : -(p.v / p.γ) * (Real.log F_lo - Real.log (F 0)) =
          p.v * (Real.log (F 0) - Real.log F_lo) / p.γ := by field_simp; ring
      linarith
    have := div_le_div_of_nonneg_right h1 (le_of_lt hT)
    have hrhs : (T * standaloneError p + p.v * (Real.log (F 0) - Real.log F_lo) / p.γ) / T =
        standaloneError p + (p.v * (Real.log (F 0) - Real.log F_lo) / p.γ) / T := by
      field_simp
    have hlhs : (∫ t in (0 : ℝ)..T, e t) / T = (1 / T) * (∫ t in (0 : ℝ)..T, e t) := by
      field_simp
    linarith
  exact hdiv

/-- **Theorem `w:thm:both` (extinction contradiction)**:
If `E < e_m`, then corrector wealth cannot stay uniformly bounded in `[w_lo, w_hi]`
(with `w_lo > 0`) while the mistake stays alive (`mean(e) ≤ E + B_F / T`). -/
theorem no_survival_when_eMean_gt_standalone (p : Params)
    (hext : standaloneError p < eMean p)
    {mean_e : ℝ → ℝ} {B_w B_F : ℝ}
    (hBw : ∀ᶠ T in atTop, eMean p - B_w / T ≤ mean_e T)
    (hBF : ∀ᶠ T in atTop, mean_e T ≤ standaloneError p + B_F / T) :
    False := by
  have hgap : 0 < eMean p - standaloneError p := sub_pos.mpr hext
  let B : ℝ := max (B_w + B_F) 1
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hT_ev : ∀ᶠ T : ℝ in atTop, B / (eMean p - standaloneError p) < T :=
    eventually_gt_atTop _
  have hall : ∀ᶠ T : ℝ in atTop,
      (eMean p - B_w / T ≤ mean_e T) ∧
      (mean_e T ≤ standaloneError p + B_F / T) ∧
      (B / (eMean p - standaloneError p) < T) ∧
      (0 < T) := by
    filter_upwards [hBw, hBF, hT_ev, eventually_gt_atTop (0 : ℝ)] with T h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rcases hall.exists with ⟨T, h1, h2, h3, h4⟩
  have hsum : eMean p - standaloneError p ≤ (B_w + B_F) / T := by
    have hadd : B_w / T + B_F / T = (B_w + B_F) / T := (add_div B_w B_F T).symm
    linarith
  have hB_le : (B_w + B_F) / T ≤ B / T :=
    div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt h4)
  have hstrict : B / T < eMean p - standaloneError p := by
    rw [div_lt_iff₀ h4]
    rw [div_lt_iff₀ hgap] at h3
    linarith
  linarith

/-! ## 6. Concrete Nonvacuous Witnesses from the Worked Numerical Table -/

/-- Monograph parameter family: `a = 0.2`, `γ = 0.8` (`n = 4`), `v = 2` (`E = 1.50`),
`L = 0.4`, `y = 0.5`, `h = 0`, parameterized by `(c, δ)`. -/
noncomputable def monographParams (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 < δ) : Params where
  a := 1 / 5
  γ := 4 / 5
  v := 2
  L := 2 / 5
  y := 1 / 2
  δ := δ
  c := c
  h := 0
  ha := by norm_num
  hγ := by norm_num
  hv := by norm_num
  hL := by norm_num
  hy := by norm_num
  hδ := hδ
  hc := hc
  hh := by norm_num
  hLv := by norm_num

lemma monograph_nRepro (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 < δ) :
    nRepro (monographParams c δ hc hδ) = 4 := by
  unfold nRepro monographParams
  norm_num

lemma monograph_standaloneError (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 < δ) :
    standaloneError (monographParams c δ hc hδ) = 3 / 2 := by
  rw [standaloneError, monograph_nRepro]
  unfold monographParams
  norm_num

/-- Row 1: `c = 0.0, δ = 0.05` ⇒ `e_m = 1/4 = 0.2500`, `m = 8`, `1/n + 1/m = 3/8 = 0.3750` (Coexist). -/
theorem table_row1_coexist :
    let p := monographParams 0 (1 / 20) (by norm_num) (by norm_num)
    eMean p = 1 / 4 ∧ mRepro p = 8 ∧ 1 / nRepro p + 1 / mRepro p = 3 / 8 ∧
      eMean p < standaloneError p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold eMean monographParams; norm_num
  · unfold mRepro monographParams; norm_num
  · rw [monograph_nRepro]; unfold mRepro monographParams; norm_num
  · exact (coexist_iff _).mpr (by rw [monograph_nRepro]; unfold mRepro monographParams; norm_num)

/-- Row 2: `c = 0.0, δ = 0.14` ⇒ `e_m = 7/10 = 0.7000`, `m = 20/7`, `1/n + 1/m = 3/5 = 0.6000` (Coexist). -/
theorem table_row2_coexist :
    let p := monographParams 0 (7 / 50) (by norm_num) (by norm_num)
    eMean p = 7 / 10 ∧ mRepro p = 20 / 7 ∧ 1 / nRepro p + 1 / mRepro p = 3 / 5 ∧
      eMean p < standaloneError p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold eMean monographParams; norm_num
  · unfold mRepro monographParams; norm_num
  · rw [monograph_nRepro]; unfold mRepro monographParams; norm_num
  · exact (coexist_iff _).mpr (by rw [monograph_nRepro]; unfold mRepro monographParams; norm_num)

/-- Row 3: `c = 1.2, δ = 0.14` ⇒ `e_m = 7/22 ≈ 0.3182`, `m = 44/7`, `1/n + 1/m = 9/22 ≈ 0.4091` (Coexist). -/
theorem table_row3_coexist :
    let p := monographParams (6 / 5) (7 / 50) (by norm_num) (by norm_num)
    eMean p = 7 / 22 ∧ mRepro p = 44 / 7 ∧ 1 / nRepro p + 1 / mRepro p = 9 / 22 ∧
      eMean p < standaloneError p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold eMean monographParams; norm_num
  · unfold mRepro monographParams; norm_num
  · rw [monograph_nRepro]; unfold mRepro monographParams; norm_num
  · exact (coexist_iff _).mpr (by rw [monograph_nRepro]; unfold mRepro monographParams; norm_num)

/-- Row 4: `c = 1.2, δ = 0.25` ⇒ `e_m = 25/44 ≈ 0.5682`, `m = 88/25`, `1/n + 1/m = 47/88 ≈ 0.5341` (Coexist). -/
theorem table_row4_coexist :
    let p := monographParams (6 / 5) (1 / 4) (by norm_num) (by norm_num)
    eMean p = 25 / 44 ∧ mRepro p = 88 / 25 ∧ 1 / nRepro p + 1 / mRepro p = 47 / 88 ∧
      eMean p < standaloneError p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold eMean monographParams; norm_num
  · unfold mRepro monographParams; norm_num
  · rw [monograph_nRepro]; unfold mRepro monographParams; norm_num
  · exact (coexist_iff _).mpr (by rw [monograph_nRepro]; unfold mRepro monographParams; norm_num)

/-- Row 5: `c = 0.0, δ = 0.30` ⇒ `e_m = 3/2 = 1.5000 = E`, `m = 4/3`, `1/n + 1/m = 1` (Boundary). -/
theorem table_row5_boundary :
    let p := monographParams 0 (3 / 10) (by norm_num) (by norm_num)
    eMean p = 3 / 2 ∧ mRepro p = 4 / 3 ∧ 1 / nRepro p + 1 / mRepro p = 1 ∧
      eMean p = standaloneError p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold eMean monographParams; norm_num
  · unfold mRepro monographParams; norm_num
  · rw [monograph_nRepro]; unfold mRepro monographParams; norm_num
  · exact (boundary_iff _).mpr (by rw [monograph_nRepro]; unfold mRepro monographParams; norm_num)

/-- Row 6: `c = 0.0, δ = 0.35` ⇒ `e_m = 7/4 = 1.7500 > E`, `min(E, e_m) = 3/2`,
`m = 8/7`, `1/n + 1/m = 9/8 = 1.1250 > 1` (Correctors die out). -/
theorem table_row6_extinct :
    let p := monographParams 0 (7 / 20) (by norm_num) (by norm_num)
    eMean p = 7 / 4 ∧ min (standaloneError p) (eMean p) = 3 / 2 ∧
      mRepro p = 8 / 7 ∧ 1 / nRepro p + 1 / mRepro p = 9 / 8 ∧
      standaloneError p < eMean p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold eMean monographParams; norm_num
  · rw [monograph_standaloneError]; unfold eMean monographParams; norm_num
  · unfold mRepro monographParams; norm_num
  · rw [monograph_nRepro]; unfold mRepro monographParams; norm_num
  · exact (extinct_iff _).mpr (by rw [monograph_nRepro]; unfold mRepro monographParams; norm_num)

/-! ## 6b. Explicit Constant Steady-State ODE Trajectory Witness -/

/-- Constant steady-state believer push `F* = v n e_m / (v + n e_m)` for `j = 0`. -/
noncomputable def steadyF (p : Params) : ℝ :=
  p.v * nRepro p * eMean p / (p.v + nRepro p * eMean p)

/-- Constant steady-state corrector wealth `w* = (F* - e_m) / L`. -/
noncomputable def steadyW (p : Params) : ℝ :=
  (steadyF p - eMean p) / p.L

/-- Constant steady-state instant return `r* = L y e_m = δ / (1 + c)`. -/
noncomputable def steadyR (p : Params) : ℝ :=
  p.L * p.y * eMean p

lemma steadyF_den_pos (p : Params) : 0 < p.v + nRepro p * eMean p := by
  have h1 : 0 < nRepro p * eMean p := mul_pos (nRepro_pos p) (eMean_pos p)
  linarith [p.hv]

lemma steadyF_pos (p : Params) : 0 < steadyF p := by
  unfold steadyF
  exact div_pos (mul_pos (mul_pos p.hv (nRepro_pos p)) (eMean_pos p)) (steadyF_den_pos p)

lemma steadyF_lt_v (p : Params) : steadyF p < p.v := by
  unfold steadyF
  rw [div_lt_iff₀ (steadyF_den_pos p)]
  have hv2 : 0 < p.v * p.v := mul_pos p.hv p.hv
  linarith

lemma eMean_lt_steadyF (p : Params) (hcoex : eMean p < standaloneError p) :
    eMean p < steadyF p := by
  unfold steadyF
  rw [lt_div_iff₀ (steadyF_den_pos p)]
  have hn_ne : nRepro p ≠ 0 := ne_of_gt (nRepro_pos p)
  have hsub : p.v * nRepro p - p.v - nRepro p * eMean p =
      nRepro p * (standaloneError p - eMean p) := by
    unfold standaloneError
    field_simp
  have hpos : 0 < nRepro p * (standaloneError p - eMean p) :=
    mul_pos (nRepro_pos p) (sub_pos.mpr hcoex)
  have heq : p.v * nRepro p * eMean p - eMean p * (p.v + nRepro p * eMean p) =
      eMean p * (p.v * nRepro p - p.v - nRepro p * eMean p) := by ring
  have hpos2 : 0 < eMean p * (p.v * nRepro p - p.v - nRepro p * eMean p) := by
    rw [hsub]
    exact mul_pos (eMean_pos p) hpos
  linarith

lemma steadyW_pos (p : Params) (hcoex : eMean p < standaloneError p) : 0 < steadyW p := by
  unfold steadyW
  exact div_pos (sub_pos.mpr (eMean_lt_steadyF p hcoex)) p.hL

lemma steady_error_eq (p : Params) (_hcoex : eMean p < standaloneError p) :
    steadyF p - min (steadyF p) (p.L * steadyW p) = eMean p := by
  have hLw : p.L * steadyW p = steadyF p - eMean p := by
    unfold steadyW
    have hL : p.L ≠ 0 := ne_of_gt p.hL
    field_simp
  have hle : p.L * steadyW p ≤ steadyF p := by
    rw [hLw]
    linarith [eMean_pos p]
  rw [min_eq_right hle, hLw]
  ring

lemma steady_F_ode_eq_zero (p : Params) :
    -p.a * steadyF p + p.γ * eMean p * (1 - steadyF p / p.v) = 0 := by
  unfold steadyF
  have hden : p.v + nRepro p * eMean p ≠ 0 := ne_of_gt (steadyF_den_pos p)
  have hv : p.v ≠ 0 := ne_of_gt p.hv
  have hγ : p.γ = p.a * nRepro p := by
    unfold nRepro
    have ha : p.a ≠ 0 := ne_of_gt p.ha
    field_simp
  rw [hγ]
  field_simp
  ring

lemma steady_r_eq (p : Params) : steadyR p = p.δ / (1 + p.c) := by
  unfold steadyR eMean
  have hL : p.L ≠ 0 := ne_of_gt p.hL
  have hy : p.y ≠ 0 := ne_of_gt p.hy
  have hc : 1 + p.c ≠ 0 := ne_of_gt (one_add_c_pos p)
  field_simp

lemma steady_w_ode_eq_zero (p : Params) :
    steadyW p * (steadyR p + p.c * steadyR p - p.δ) = 0 := by
  rw [steady_r_eq]
  have hc : 1 + p.c ≠ 0 := ne_of_gt (one_add_c_pos p)
  have hzero : p.δ / (1 + p.c) + p.c * (p.δ / (1 + p.c)) - p.δ = 0 := by
    field_simp
    ring
  rw [hzero, mul_zero]

lemma steady_r_const_eq (p : Params) :
    steadyR p = p.L * (p.y * eMean p - 0) := by
  unfold steadyR
  ring

/-- Along the constant steady-state trajectory `(F*, w*, e_m)` with `r = I_delay = r*`,
the general-`c` integral identity holds for every `T : ℝ` with zero in-transit remainder. -/
theorem steady_state_integral_identity (p : Params) (hcoex : eMean p < standaloneError p) (T : ℝ) :
    (1 + p.c) * p.L * p.y * (∫ _t in (0 : ℝ)..T, eMean p) - p.δ * T =
      (Real.log (steadyW p) - Real.log (steadyW p)) +
        (1 + p.c) * p.L * (eMean p - eMean p) +
        p.c * ((∫ _t in (0 : ℝ)..T, steadyR p) - (∫ _t in (0 : ℝ)..T, steadyR p)) := by
  refine general_c_integral_identity
    (w := fun _ => steadyW p) (e := fun _ => eMean p) (e' := fun _ => 0)
    (r := fun _ => steadyR p) (I_delay := fun _ => steadyR p)
    (fun _ _ => ne_of_gt (steadyW_pos p hcoex))
    (fun t _ => ?_)
    (fun t _ => hasDerivAt_const t (eMean p))
    (fun _ _ => steady_r_const_eq p)
    intervalIntegrable_const
    intervalIntegrable_const
    intervalIntegrable_const
  rw [steady_w_ode_eq_zero p]
  exact hasDerivAt_const t (steadyW p)

/-- Non-vacuous instantiation of `tendsto_mean_error_eMean` on the explicit
constant steady-state ODE trajectory `(F, w, e) = (F*, w*, e_m)` whenever `e_m < E`. -/
theorem steady_state_tendsto_mean_error_eMean (p : Params)
    (hcoex : eMean p < standaloneError p) :
    Tendsto (fun T : ℝ => (1 / T) * (∫ _t in (0 : ℝ)..T, eMean p))
      atTop (nhds (eMean p)) := by
  have hw_pos : 0 < steadyW p := steadyW_pos p hcoex
  have he_lo : 0 ≤ eMean p := le_of_lt (eMean_pos p)
  have he_hi : eMean p ≤ p.v :=
    le_of_lt (lt_trans (eMean_lt_steadyF p hcoex) (steadyF_lt_v p))
  refine tendsto_mean_error_eMean p
    (w := fun _ => steadyW p) (e := fun _ => eMean p) (R := fun _ => 0)
    (w_lo := steadyW p) (w_hi := steadyW p) (C := 0)
    hw_pos le_rfl le_rfl he_lo he_hi ?_
  filter_upwards with T
  refine ⟨le_rfl, le_rfl, he_lo, he_hi, by norm_num, ?_⟩
  simpa [sub_self] using steady_state_integral_identity p hcoex T

/-- Non-vacuous instantiation of `mean_error_le_eMean_add_bound` on the explicit
constant steady-state ODE trajectory `(F, w, e) = (F*, w*, e_m)` for every `T > 0`. -/
theorem steady_state_mean_error_le_eMean_add_bound (p : Params)
    (hcoex : eMean p < standaloneError p) {T : ℝ} (hT : 0 < T) :
    (1 / T) * (∫ _t in (0 : ℝ)..T, eMean p) ≤
      eMean p + ((Real.log (steadyW p) - Real.log (steadyW p) + (1 + p.c) * p.L * p.v + p.c * 0) /
        ((1 + p.c) * p.L * p.y)) / T := by
  have hw_pos : 0 < steadyW p := steadyW_pos p hcoex
  have he_lo : 0 ≤ eMean p := le_of_lt (eMean_pos p)
  have he_hi : eMean p ≤ p.v :=
    le_of_lt (lt_trans (eMean_lt_steadyF p hcoex) (steadyF_lt_v p))
  exact mean_error_le_eMean_add_bound p
    (w := fun _ => steadyW p) (e := fun _ => eMean p) (R := fun _ => 0)
    (w_hi := steadyW p) (C := 0)
    hw_pos hw_pos hT le_rfl he_hi he_lo (by norm_num)
    (by simpa [sub_self] using steady_state_integral_identity p hcoex T)

/-- Non-vacuous instantiation of `mean_error_le_standalone_add_bound` on the explicit
constant steady-state ODE trajectory `(F, w, e) = (F*, w*, e_m)` for every `T > 0`. -/
theorem steady_state_mean_error_le_standalone_add_bound (p : Params)
    (hcoex : eMean p < standaloneError p) {T : ℝ} (hT : 0 < T) :
    (1 / T) * (∫ _t in (0 : ℝ)..T, eMean p) ≤
      standaloneError p + (p.v * (Real.log (steadyF p) - Real.log (steadyF p)) / p.γ) / T := by
  have hF_pos : 0 < steadyF p := steadyF_pos p
  have he_le_F : eMean p ≤ steadyF p := le_of_lt (eMean_lt_steadyF p hcoex)
  refine mean_error_le_standalone_add_bound p
    (F := fun _ => steadyF p) (e := fun _ => eMean p) (F_lo := steadyF p)
    hF_pos hT (fun _ _ => hF_pos) le_rfl (fun t _ => ?_) (fun _ _ => he_le_F)
    intervalIntegrable_const intervalIntegrable_const
  rw [steady_F_ode_eq_zero p]
  exact hasDerivAt_const t (steadyF p)

/-- Concrete explicit steady-state witness at Table Row 1 (`c = 0, δ = 1/20`):
`F* = 2/3`, `w* = 25/24`, `e_m = 1/4`, `r* = 1/20`, satisfying `e = F - min(F, Lw)`
and instantiating `tendsto_mean_error_eMean`. -/
theorem table_row1_steady_state_witness :
    let p := monographParams 0 (1 / 20) (by norm_num) (by norm_num)
    steadyF p = 2 / 3 ∧
    steadyW p = 25 / 24 ∧
    steadyR p = 1 / 20 ∧
    steadyF p - min (steadyF p) (p.L * steadyW p) = eMean p ∧
    Tendsto (fun T : ℝ => (1 / T) * (∫ _t in (0 : ℝ)..T, eMean p))
      atTop (nhds (eMean p)) := by
  have hcoex :
      eMean (monographParams 0 (1 / 20) (by norm_num) (by norm_num)) <
        standaloneError (monographParams 0 (1 / 20) (by norm_num) (by norm_num)) :=
    table_row1_coexist.2.2.2
  refine ⟨?_, ?_, ?_, steady_error_eq _ hcoex, steady_state_tendsto_mean_error_eMean _ hcoex⟩
  · unfold steadyF nRepro eMean monographParams; norm_num
  · unfold steadyW steadyF nRepro eMean monographParams; norm_num
  · unfold steadyR eMean monographParams; norm_num

/-! ## 7. Axiom Audit -/

#print axioms eMean_eq_v_div_mRepro
#print axioms standaloneError_sub_eMean
#print axioms coexist_iff
#print axioms boundary_iff
#print axioms extinct_iff
#print axioms coexist_with_hold_iff
#print axioms eMean_lt_standalone_iff_delta_lt
#print axioms eMean_chasing_factor
#print axioms eMean_scale_delta
#print axioms eMean_halving_delta
#print axioms eMean_strictMono_delta
#print axioms eMean_strictAnti_c
#print axioms eMean_indep_gamma
#print axioms quiet_spell_doubling_wealth
#print axioms hasDerivAt_log_w_add_Le
#print axioms integral_instant_return
#print axioms general_c_integral_identity
#print axioms c_zero_exact_integral_identity
#print axioms c_zero_strategy_comparison
#print axioms in_transit_slice_bound
#print axioms mean_error_sub_eMean_eq
#print axioms mean_error_abs_sub_le
#print axioms tendsto_mean_error_eMean
#print axioms mean_error_le_eMean_add_bound
#print axioms hasDerivAt_log_F
#print axioms log_F_deriv_le
#print axioms mean_error_le_standalone_add_bound
#print axioms no_survival_when_eMean_gt_standalone
#print axioms table_row1_coexist
#print axioms table_row2_coexist
#print axioms table_row3_coexist
#print axioms table_row4_coexist
#print axioms table_row5_boundary
#print axioms table_row6_extinct
#print axioms steady_state_integral_identity
#print axioms steady_state_tendsto_mean_error_eMean
#print axioms steady_state_mean_error_le_eMean_add_bound
#print axioms steady_state_mean_error_le_standalone_add_bound
#print axioms table_row1_steady_state_witness

end Result15
