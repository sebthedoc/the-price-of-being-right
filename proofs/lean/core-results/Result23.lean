import Mathlib

/-!
# Result 23: Orders move a price also when nobody knows anything, and prices and orders need not show it

Upgraded draft formalization targeting **Lean 4.36 / Mathlib**.
Status: **Draft on M5 (no Lean installed locally) — awaits M4 `lean_slot.sh` compilation.**

Source: `wave218-big-results/core-lean/sources/result-23-orders-move-price-nobody-knows.html`
        (`wn:thm:same_law`, `wn:thm:errors_differ`, `wn:thm:cap`,
         `wn:cor:cap_turned`, `wn:cor:cap_ever`).

## Scope

1. **Part 1 (deterministic/analytic core of `wn:thm:same_law` & `wn:thm:errors_differ`)**:
   - `tanhR` defined from `Real.sinh` and `Real.cosh`, with exact derivative
     `d/dx tanhR(x) = 1 - tanhR(x)^2` proved directly from `Real.hasDerivAt_exp`.
   - Kalman-Bucy conditional variance `sigmaK σ β t = (σ / β) * tanhR (σ * β * t)`
     satisfies the Riccati ODE `sigmaK' = σ^2 - β^2 * sigmaK^2` with `sigmaK 0 = 0`,
     bounded by `0 ≤ sigmaK < σ / β`.
   - Price impact gain `gainL σ β t = β * sigmaK σ β t = σ * tanhR (σ * β * t)`.
   - Uninformed error variance `varN σ β t = σ^2 * (t - tanhR (σ * β * t) / (σ * β))`
     has derivative `gainL(σ, β, t)^2`, satisfies `varN 0 = 0`, `varN > 0` for `t > 0`,
     and `σ^2 * (t - 1 / (σ * β)) < varN ≤ σ^2 * t`.
   - Continuous-time stochastic inputs (Lévy's characterization, Itô's isometry,
     optional stopping) are documented in `PROOF_MAP.md`.

2. **Part 2 (complete proof of `wn:thm:cap`, `wn:cor:cap_turned`, `wn:cor:cap_ever`)**:
   - Completing the square: `(v* - p) * p = v*^2 / 4 - (p - v* / 2)^2 ≤ v*^2 / 4`,
     with equality iff `p = v* / 2`.
   - Calibration split identity: `(1 - g) * E_N[P^2] = g * E_K[(V - P) * P]`.
   - Sharp variance bound (`wn:eq:cap_v` and `wn:eq:cap_main`):
     `E_N[P^2] ≤ v_* * g / (4 * (1 - g)) * σ^2 ≤ g / (4 * (1 - g)) * σ^2`.
     (Parameter `vRatio` denotes the dimensionless ratio `v_* = E_K[(V*)^2] / σ^2`,
      distinct from `vStar` denoting the random value `V*` in `completing_the_square*`.)
   - Factor-of-4 comparison to Shiller / LeRoy-Porter variance bound (`varOnlyBound = 4 * sharpVarBound`)
     and factor-of-2 RMS comparison.
   - Inverted calibration bound (`wn:cor:cap_turned`):
     `χ ≤ g / (4 * (1 - g)) ↔ 4 * χ / (1 + 4 * χ) ≤ g`,
     plus exact thresholds `1σ → g ≥ 4/5` and `2σ → g ≥ 16/17`.
   - Path-maximum excursion bound (`wn:cor:cap_ever`) assuming optional stopping / Doob's inequality.
   - Finite-distribution structure `TwoRegimeMarket` proving the main bound directly from
     regime weights, zero correlation in `N`, variance bound in `K`, and calibration.
   - **Both** original sharpness constructions (`g ≤ 1/2` and `g > 1/2`) kept intact, plus
     **non-degenerate full-variance (`E_N[V^2] = σ^2`) sharpness variants** (`lowGMarketFullVar`
     and `highGMarketFullVar`) using an independent zero-mean `±σ` draw in `N` so that
     `E_N[V] = 0`, `E_N[V^2] = σ^2`, `E_N[VP] = 0`, overall `E[V^2] = σ^2`, and exact
     pointwise calibration `E[V | P = p] = p` all hold simultaneously.
   - Concrete numeric witnesses at `(g = 1/2, σ = 2)` and `(g = 4/5, σ = 1)` for both
     the original and full-variance constructions.
-/

namespace Result23

/-! ### Section 1: Hyperbolic tangent and Part 1 (Kalman-Bucy Riccati ODE & Error Variance) -/

/-- Hyperbolic tangent expressed via `Real.sinh` and `Real.cosh`. -/
noncomputable def tanhR (x : ℝ) : ℝ :=
  Real.sinh x / Real.cosh x

lemma tanhR_eq_real_tanh (x : ℝ) : tanhR x = Real.tanh x := by
  rw [tanhR, Real.tanh_eq_sinh_div_cosh]

lemma tanhR_zero : tanhR 0 = 0 := by
  simp [tanhR]

lemma hasDerivAt_sinh_from_exp (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have hsub : HasDerivAt (fun y : ℝ => (Real.exp y - Real.exp (-y)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x :=
    (h1.sub h2).div_const 2
  have hfun : (fun y : ℝ => (Real.exp y - Real.exp (-y)) / 2) = Real.sinh := by
    funext y
    exact (Real.sinh_eq y).symm
  have hder : (Real.exp x - Real.exp (-x) * (-1)) / 2 = Real.cosh x := by
    rw [Real.cosh_eq]
    ring
  rw [hfun, hder] at hsub
  exact hsub

lemma hasDerivAt_cosh_from_exp (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have hadd : HasDerivAt (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x :=
    (h1.add h2).div_const 2
  have hfun : (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2) = Real.cosh := by
    funext y
    exact (Real.cosh_eq y).symm
  have hder : (Real.exp x + Real.exp (-x) * (-1)) / 2 = Real.sinh x := by
    rw [Real.sinh_eq]
    ring
  rw [hfun, hder] at hadd
  exact hadd

theorem hasDerivAt_tanhR (x : ℝ) : HasDerivAt tanhR (1 - tanhR x ^ 2) x := by
  have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hq : HasDerivAt (fun y : ℝ => Real.sinh y / Real.cosh y)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (hasDerivAt_sinh_from_exp x).div (hasDerivAt_cosh_from_exp x) hcosh_ne
  have hder :
      (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
        1 - tanhR x ^ 2 := by
    rw [tanhR]
    field_simp [hcosh_ne]
  rw [hder] at hq
  exact hq

lemma tanhR_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tanhR x := by
  rw [tanhR]
  apply div_nonneg
  · rw [Real.sinh_eq]
    have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    linarith
  · exact (Real.cosh_pos x).le

lemma tanhR_lt_one (x : ℝ) : tanhR x < 1 := by
  rw [tanhR, div_lt_one (Real.cosh_pos x)]
  rw [Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  linarith

lemma neg_one_lt_tanhR (x : ℝ) : -1 < tanhR x := by
  rw [tanhR, lt_div_iff₀ (Real.cosh_pos x)]
  rw [Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  linarith

lemma tanhR_pos {x : ℝ} (hx : 0 < x) : 0 < tanhR x := by
  rw [tanhR]
  apply div_pos
  · rw [Real.sinh_eq]
    have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
    linarith
  · exact Real.cosh_pos x

lemma tanhR_lt_self {x : ℝ} (hx : 0 < x) : tanhR x < x := by
  let f : ℝ → ℝ := fun y => y - tanhR y
  have hf_deriv : ∀ y : ℝ, HasDerivAt f (tanhR y ^ 2) y := by
    intro y
    have h := (hasDerivAt_id y).sub (hasDerivAt_tanhR y)
    have hder : (1 : ℝ) - (1 - tanhR y ^ 2) = tanhR y ^ 2 := by ring
    rw [hder] at h
    exact h
  have hf_mono : StrictMonoOn f (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact (continuous_iff_continuousAt.mpr fun y => (hf_deriv y).continuousAt).continuousOn
    · intro y hy
      rw [(hf_deriv y).deriv]
      exact sq_pos_of_pos (tanhR_pos (by simpa [interior_Ioi] using hy))
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun y => (hf_deriv y).continuousAt).continuousOn
  have hf_nondec : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont
    · exact fun y _ => (hf_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hf_deriv y).deriv]
      exact sq_nonneg (tanhR y)
  have hhalf : 0 < x / 2 := by linarith
  have h1 : f 0 ≤ f (x / 2) := hf_nondec (Set.mem_Ici.mpr le_rfl) hhalf.le hhalf.le
  have h2 : f (x / 2) < f x := hf_mono hhalf hx (half_lt_self hx)
  have h0 : f 0 = 0 := by simp [f, tanhR_zero]
  dsimp [f] at h0 h1 h2
  linarith

/-- Conditional variance in the informed market `K`: `Σ_K(t) = (σ / β) tanh(σ β t)`. -/
noncomputable def sigmaK (sigma beta t : ℝ) : ℝ :=
  (sigma / beta) * tanhR (sigma * beta * t)

/-- Price-impact gain function: `L(t) = β Σ_K(t)`. -/
noncomputable def gainL (sigma beta t : ℝ) : ℝ :=
  beta * sigmaK sigma beta t

/-- Uninformed market error variance: `Var_N(e_t) = σ² (t - tanh(σ β t) / (σ β))`. -/
noncomputable def varN (sigma beta t : ℝ) : ℝ :=
  sigma ^ 2 * (t - tanhR (sigma * beta * t) / (sigma * beta))

theorem sigmaK_zero (sigma beta : ℝ) : sigmaK sigma beta 0 = 0 := by
  simp [sigmaK, tanhR_zero]

theorem gainL_eq {sigma beta : ℝ} (hbeta : beta ≠ 0) (t : ℝ) :
    gainL sigma beta t = sigma * tanhR (sigma * beta * t) := by
  simp only [gainL, sigmaK]
  field_simp [hbeta]

theorem sigmaK_bounds {sigma beta t : ℝ} (hsigma : 0 < sigma) (hbeta : 0 < beta) (ht : 0 ≤ t) :
    0 ≤ sigmaK sigma beta t ∧ sigmaK sigma beta t < sigma / beta := by
  have hsb : 0 < sigma / beta := div_pos hsigma hbeta
  have harg : 0 ≤ sigma * beta * t := by positivity
  constructor
  · exact mul_nonneg hsb.le (tanhR_nonneg harg)
  · calc
      (sigma / beta) * tanhR (sigma * beta * t) < (sigma / beta) * 1 :=
        mul_lt_mul_of_pos_left (tanhR_lt_one _) hsb
      _ = sigma / beta := mul_one _

/-- Step 1 of `wn:thm:same_law`: `sigmaK` solves the Kalman-Bucy Riccati ODE
`dΣ_K/dt = σ² - β² Σ_K(t)²`. -/
theorem sigmaK_riccati_ode {sigma beta : ℝ} (hbeta : beta ≠ 0) (t : ℝ) :
    HasDerivAt (sigmaK sigma beta) (sigma ^ 2 - beta ^ 2 * sigmaK sigma beta t ^ 2) t := by
  have hlin : HasDerivAt (fun u : ℝ => sigma * beta * u) (sigma * beta) t := by
    have h := (hasDerivAt_id t).const_mul (sigma * beta)
    simpa using h
  have hcomp : HasDerivAt (fun u : ℝ => tanhR (sigma * beta * u))
      ((1 - tanhR (sigma * beta * t) ^ 2) * (sigma * beta)) t :=
    (hasDerivAt_tanhR (sigma * beta * t)).comp t hlin
  have hmul : HasDerivAt (sigmaK sigma beta)
      ((sigma / beta) * ((1 - tanhR (sigma * beta * t) ^ 2) * (sigma * beta))) t :=
    hcomp.const_mul (sigma / beta)
  have hder :
      (sigma / beta) * ((1 - tanhR (sigma * beta * t) ^ 2) * (sigma * beta)) =
        sigma ^ 2 - beta ^ 2 * sigmaK sigma beta t ^ 2 := by
    simp only [sigmaK]
    field_simp [hbeta]
  rw [hder] at hmul
  exact hmul

theorem varN_zero (sigma beta : ℝ) : varN sigma beta 0 = 0 := by
  simp [varN, tanhR_zero]

/-- Step 3 of `wn:thm:errors_differ`: derivative of `varN` equals `gainL(t)²`. -/
theorem varN_hasDerivAt_gainL_sq {sigma beta : ℝ} (hsigma : sigma ≠ 0) (hbeta : beta ≠ 0) (t : ℝ) :
    HasDerivAt (varN sigma beta) (gainL sigma beta t ^ 2) t := by
  have hsb : sigma * beta ≠ 0 := mul_ne_zero hsigma hbeta
  have hlin : HasDerivAt (fun u : ℝ => sigma * beta * u) (sigma * beta) t := by
    have h := (hasDerivAt_id t).const_mul (sigma * beta)
    simpa using h
  have hcomp : HasDerivAt (fun u : ℝ => tanhR (sigma * beta * u))
      ((1 - tanhR (sigma * beta * t) ^ 2) * (sigma * beta)) t :=
    (hasDerivAt_tanhR (sigma * beta * t)).comp t hlin
  have hdiv : HasDerivAt (fun u : ℝ => tanhR (sigma * beta * u) / (sigma * beta))
      (((1 - tanhR (sigma * beta * t) ^ 2) * (sigma * beta)) / (sigma * beta)) t :=
    hcomp.div_const (sigma * beta)
  have hsub : HasDerivAt (fun u : ℝ => u - tanhR (sigma * beta * u) / (sigma * beta))
      (1 - ((1 - tanhR (sigma * beta * t) ^ 2) * (sigma * beta)) / (sigma * beta)) t :=
    (hasDerivAt_id t).sub hdiv
  have hmul : HasDerivAt (varN sigma beta)
      (sigma ^ 2 * (1 - ((1 - tanhR (sigma * beta * t) ^ 2) * (sigma * beta)) / (sigma * beta))) t :=
    hsub.const_mul (sigma ^ 2)
  have hder :
      sigma ^ 2 * (1 - ((1 - tanhR (sigma * beta * t) ^ 2) * (sigma * beta)) / (sigma * beta)) =
        gainL sigma beta t ^ 2 := by
    rw [gainL_eq hbeta]
    field_simp [hsb]
    ring
  rw [hder] at hmul
  exact hmul

/-- Linear growth sandwich for uninformed error variance `varN`. -/
theorem varN_asymptotic_bounds {sigma beta t : ℝ}
    (hsigma : 0 < sigma) (hbeta : 0 < beta) (ht : 0 ≤ t) :
    sigma ^ 2 * (t - 1 / (sigma * beta)) < varN sigma beta t ∧
      varN sigma beta t ≤ sigma ^ 2 * t := by
  have hsb : 0 < sigma * beta := mul_pos hsigma hbeta
  have hs2 : 0 < sigma ^ 2 := sq_pos_of_pos hsigma
  have harg : 0 ≤ sigma * beta * t := by positivity
  constructor
  · have hlt : tanhR (sigma * beta * t) / (sigma * beta) < 1 / (sigma * beta) :=
      div_lt_div_of_pos_right (tanhR_lt_one _) hsb
    simp only [varN]
    exact mul_lt_mul_of_pos_left (by linarith) hs2
  · have hnn : 0 ≤ tanhR (sigma * beta * t) / (sigma * beta) :=
      div_nonneg (tanhR_nonneg harg) hsb.le
    simp only [varN]
    exact mul_le_mul_of_nonneg_left (by linarith) hs2.le

/-- Strict positivity of uninformed error variance for all `t > 0`. -/
theorem varN_pos {sigma beta t : ℝ} (hsigma : 0 < sigma) (hbeta : 0 < beta) (ht : 0 < t) :
    0 < varN sigma beta t := by
  have hsb : 0 < sigma * beta := mul_pos hsigma hbeta
  have hs2 : 0 < sigma ^ 2 := sq_pos_of_pos hsigma
  have harg : 0 < sigma * beta * t := by positivity
  have hlt : tanhR (sigma * beta * t) < sigma * beta * t := tanhR_lt_self harg
  have hdiv : tanhR (sigma * beta * t) / (sigma * beta) < t := by
    rw [div_lt_iff₀ hsb]
    linarith
  simp only [varN]
  exact mul_pos hs2 (by linarith)

/-! ### Section 2: Part 2 — Completing the Square, Sharp Bound, Inversion & Excursion Bound -/

/-- The completing-the-square identity underlying Result 23 (`wn:thm:cap`). -/
theorem completing_the_square (vStar p : ℝ) :
    (vStar - p) * p = vStar ^ 2 / 4 - (p - vStar / 2) ^ 2 := by
  ring

/-- Universal pointwise upper bound `(V* - P) P ≤ (V*)² / 4`. -/
theorem completing_the_square_le (vStar p : ℝ) :
    (vStar - p) * p ≤ vStar ^ 2 / 4 := by
  rw [completing_the_square]
  nlinarith [sq_nonneg (p - vStar / 2)]

/-- Equality holds if and only if `P = V* / 2`. -/
theorem completing_the_square_eq_iff (vStar p : ℝ) :
    (vStar - p) * p = vStar ^ 2 / 4 ↔ p = vStar / 2 := by
  rw [completing_the_square]
  constructor
  · intro h
    have hsq : (p - vStar / 2) ^ 2 = 0 := by linarith
    have hsub : p - vStar / 2 = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro h
    rw [h]
    ring

/-- Sharp variance bound in `N`: `g / (4 * (1 - g)) * σ²`. -/
noncomputable def sharpVarBound (g sigma : ℝ) : ℝ :=
  g / (4 * (1 - g)) * sigma ^ 2

/-- Classic Shiller / LeRoy-Porter variance-only bound in `N`: `g / (1 - g) * σ²`. -/
noncomputable def varOnlyBound (g sigma : ℝ) : ℝ :=
  g / (1 - g) * sigma ^ 2

/-- Sharp RMS error cap in `N`: `√(g / (4 * (1 - g)) * σ²)`. -/
noncomputable def sharpRmsBound (g sigma : ℝ) : ℝ :=
  Real.sqrt (sharpVarBound g sigma)

/-- Variance-only RMS error cap in `N`: `√(g / (1 - g) * σ²)`. -/
noncomputable def varOnlyRmsBound (g sigma : ℝ) : ℝ :=
  Real.sqrt (varOnlyBound g sigma)

/-- Step 4: Splitting calibration across regimes `K` and `N`. -/
theorem calibration_split_identity {g ek_errP en_errP en_p2 : ℝ}
    (hcal : g * ek_errP + (1 - g) * en_errP = 0)
    (hunrel : en_errP = -en_p2) :
    (1 - g) * en_p2 = g * ek_errP := by
  rw [hunrel] at hcal
  linarith

/-- Equation `wn:eq:cap_v`: sharpened calibration bound with dimensionless ratio
`vRatio = v_* = E_K[(V*)²] / σ²`. -/
theorem sharp_calibration_bound_vstar {g sigma vRatio en_p2 ek_errP : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hcal : g * ek_errP + (1 - g) * (-en_p2) = 0)
    (hsq : ek_errP ≤ (1 / 4) * vRatio * sigma ^ 2) :
    en_p2 ≤ vRatio * sharpVarBound g sigma := by
  have h1g : 0 < 1 - g := by linarith
  have hsplit : (1 - g) * en_p2 = g * ek_errP := calibration_split_identity hcal rfl
  have hmul : g * ek_errP ≤ g * ((1 / 4) * vRatio * sigma ^ 2) :=
    mul_le_mul_of_nonneg_left hsq hg0
  have hdiv : en_p2 ≤ g * ((1 / 4) * vRatio * sigma ^ 2) / (1 - g) := by
    rw [le_div_iff₀ h1g]
    linarith
  have hrhs : g * ((1 / 4) * vRatio * sigma ^ 2) / (1 - g) = vRatio * sharpVarBound g sigma := by
    simp only [sharpVarBound]
    field_simp [h1g.ne']
  rw [hrhs] at hdiv
  exact hdiv

/-- Main bound `wn:thm:cap` (`wn:eq:cap_main`): `E_N[P²] ≤ g / (4 * (1 - g)) * σ²`,
where `vRatio = v_* = E_K[(V*)²] / σ² ≤ 1`. -/
theorem sharp_calibration_bound {g sigma vRatio en_p2 ek_errP : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g < 1) (hvRatio : vRatio ≤ 1)
    (hcal : g * ek_errP + (1 - g) * (-en_p2) = 0)
    (hsq : ek_errP ≤ (1 / 4) * vRatio * sigma ^ 2) :
    en_p2 ≤ sharpVarBound g sigma := by
  have h1g : 0 < 1 - g := by linarith
  have hcap_nonneg : 0 ≤ sharpVarBound g sigma := by
    simp only [sharpVarBound]
    positivity
  calc
    en_p2 ≤ vRatio * sharpVarBound g sigma :=
      sharp_calibration_bound_vstar hg0 hg1 hcal hsq
    _ ≤ 1 * sharpVarBound g sigma :=
      mul_le_mul_of_nonneg_right hvRatio hcap_nonneg
    _ = sharpVarBound g sigma := one_mul _

/-- All-market contribution bound: `(1 - g) * E_N[P²] ≤ (g / 4) * σ²`. -/
theorem all_market_share_bound {g sigma en_p2 : ℝ}
    (hg1 : g < 1) (hbound : en_p2 ≤ sharpVarBound g sigma) :
    (1 - g) * en_p2 ≤ (g / 4) * sigma ^ 2 := by
  have h1g : 0 < 1 - g := by linarith
  calc
    (1 - g) * en_p2 ≤ (1 - g) * sharpVarBound g sigma :=
      mul_le_mul_of_nonneg_left hbound h1g.le
    _ = (g / 4) * sigma ^ 2 := by
      simp only [sharpVarBound]
      field_simp [h1g.ne']

/-- The variance-only bound is exactly 4 times the sharp variance bound. -/
theorem shiller_factor_four {g sigma : ℝ} (hg1 : g < 1) :
    varOnlyBound g sigma = 4 * sharpVarBound g sigma := by
  have h1g : 1 - g ≠ 0 := by linarith
  simp only [varOnlyBound, sharpVarBound]
  field_simp [h1g]

/-- The variance-only RMS bound is exactly 2 times the sharp RMS bound. -/
theorem shiller_rms_factor_two {g sigma : ℝ} (hg1 : g < 1) :
    varOnlyRmsBound g sigma = 2 * sharpRmsBound g sigma := by
  simp only [varOnlyRmsBound, sharpRmsBound]
  rw [shiller_factor_four hg1]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- Corollary `wn:cor:cap_turned`: inverting the sharp calibration bound. -/
theorem inverted_calibration_bound {g chi : ℝ} (hg1 : g < 1) (hchi : 0 ≤ chi) :
    chi ≤ g / (4 * (1 - g)) ↔ 4 * chi / (1 + 4 * chi) ≤ g := by
  have h1g : 0 < 1 - g := by linarith
  have hden : 0 < 1 + 4 * chi := by linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (1 - g)), div_le_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Threshold check: RMS error `1σ` (`χ = 1`) requires `g ≥ 4/5 = 0.80`. -/
theorem inverted_threshold_one_sigma {g : ℝ} (hg1 : g < 1) :
    1 ≤ g / (4 * (1 - g)) ↔ (4 : ℝ) / 5 ≤ g := by
  rw [inverted_calibration_bound hg1 (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

/-- Threshold check: RMS error `2σ` (`χ = 4`) requires `g ≥ 16/17 ≈ 0.9412`. -/
theorem inverted_threshold_two_sigma {g : ℝ} (hg1 : g < 1) :
    4 ≤ g / (4 * (1 - g)) ↔ (16 : ℝ) / 17 ≤ g := by
  rw [inverted_calibration_bound hg1 (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- Corollary `wn:cor:cap_ever`: path-maximum excursion bound via Doob/Markov inequality. -/
theorem excursion_bound {g sigma k en_p2 prob_sup : ℝ}
    (hg1 : g < 1) (hsigma : 0 < sigma) (hk : 0 < k)
    (hmarkov : prob_sup ≤ en_p2 / (k * sigma) ^ 2)
    (hcap : en_p2 ≤ sharpVarBound g sigma) :
    prob_sup ≤ g / (4 * (1 - g) * k ^ 2) := by
  have h1g : 1 - g ≠ 0 := by linarith
  have hks2 : 0 < (k * sigma) ^ 2 := by positivity
  calc
    prob_sup ≤ en_p2 / (k * sigma) ^ 2 := hmarkov
    _ ≤ sharpVarBound g sigma / (k * sigma) ^ 2 := div_le_div_of_nonneg_right hcap hks2.le
    _ = g / (4 * (1 - g) * k ^ 2) := by
      simp only [sharpVarBound]
      field_simp [h1g, hsigma.ne', hk.ne']

/-- Exact cap at `g = 1/2`: sharp RMS error cap equals `σ / 2`. -/
theorem rms_half_sigma_at_half {sigma : ℝ} (hsigma : 0 ≤ sigma) :
    sharpRmsBound (1 / 2) sigma = sigma / 2 := by
  simp only [sharpRmsBound, sharpVarBound]
  have heq : (1 / 2 : ℝ) / (4 * (1 - 1 / 2)) * sigma ^ 2 = (sigma / 2) ^ 2 := by ring
  rw [heq, Real.sqrt_sq (by linarith)]

/-- Exact cap at `g = 4/5 = 0.80`: sharp RMS error cap equals `σ`. -/
theorem rms_one_sigma_at_four_fifths {sigma : ℝ} (hsigma : 0 ≤ sigma) :
    sharpRmsBound (4 / 5) sigma = sigma := by
  simp only [sharpRmsBound, sharpVarBound]
  have heq : (4 / 5 : ℝ) / (4 * (1 - 4 / 5)) * sigma ^ 2 = sigma ^ 2 := by ring
  rw [heq, Real.sqrt_sq hsigma]

/-! ### Section 3: Finite Two-Regime Calibrated Market & Main Theorem -/

/-- A finite two-regime market with informed share `g ∈ [0, 1)` (regime `K`)
and uninformed share `1 - g` (regime `N`). -/
structure TwoRegimeMarket (m n : ℕ) (g sigma : ℝ) where
  wK : Fin m → ℝ
  vK : Fin m → ℝ
  pK : Fin m → ℝ
  wN : Fin n → ℝ
  vN : Fin n → ℝ
  pN : Fin n → ℝ
  hg0 : 0 ≤ g
  hg1 : g < 1
  hwK_nonneg : ∀ i, 0 ≤ wK i
  hwK_sum : ∑ i, wK i = 1
  hwN_nonneg : ∀ j, 0 ≤ wN j
  hwN_sum : ∑ j, wN j = 1
  hvarK : ∑ i, wK i * vK i ^ 2 ≤ sigma ^ 2
  hzero_corrN : ∑ j, wN j * (vN j * pN j) = 0
  hcal :
    g * ∑ i, wK i * ((vK i - pK i) * pK i) +
      (1 - g) * ∑ j, wN j * ((vN j - pN j) * pN j) = 0

/-- Helper: pointwise calibration at every price level implies the orthogonality condition `hcal`. -/
lemma hcal_of_pointwise {m n : ℕ} {g : ℝ}
    (wK vK pK : Fin m → ℝ) (wN vN pN : Fin n → ℝ)
    (prices : Finset ℝ)
    (hsuppK : ∀ i, pK i ∈ prices)
    (hsuppN : ∀ j, pN j ∈ prices)
    (hpt : ∀ p ∈ prices,
      g * ∑ i, (if pK i = p then wK i * (vK i - p) else 0) +
        (1 - g) * ∑ j, (if pN j = p then wN j * (vN j - p) else 0) = 0) :
    g * ∑ i, wK i * ((vK i - pK i) * pK i) +
      (1 - g) * ∑ j, wN j * ((vN j - pN j) * pN j) = 0 := by
  have hsumK :
      ∑ i, wK i * ((vK i - pK i) * pK i) =
        ∑ p ∈ prices, p * ∑ i, (if pK i = p then wK i * (vK i - p) else 0) := by
    conv_rhs =>
      arg 2
      ext p
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hmem : pK i ∈ prices := hsuppK i
    have hfilt :
        ∑ p ∈ prices, p * (if pK i = p then wK i * (vK i - p) else 0) =
          pK i * (wK i * (vK i - pK i)) := by
      have heq : ∀ p ∈ prices,
          p * (if pK i = p then wK i * (vK i - p) else 0) =
            if p = pK i then pK i * (wK i * (vK i - pK i)) else 0 := by
        intro p _
        by_cases h : p = pK i
        · subst h; simp
        · have h' : pK i ≠ p := Ne.symm h
          simp [h, h']
      rw [Finset.sum_congr rfl heq]
      simp [hmem]
    rw [hfilt]
    ring
  have hsumN :
      ∑ j, wN j * ((vN j - pN j) * pN j) =
        ∑ p ∈ prices, p * ∑ j, (if pN j = p then wN j * (vN j - p) else 0) := by
    conv_rhs =>
      arg 2
      ext p
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hmem : pN j ∈ prices := hsuppN j
    have hfilt :
        ∑ p ∈ prices, p * (if pN j = p then wN j * (vN j - p) else 0) =
          pN j * (wN j * (vN j - pN j)) := by
      have heq : ∀ p ∈ prices,
          p * (if pN j = p then wN j * (vN j - p) else 0) =
            if p = pN j then pN j * (wN j * (vN j - pN j)) else 0 := by
        intro p _
        by_cases h : p = pN j
        · subst h; simp
        · have h' : pN j ≠ p := Ne.symm h
          simp [h, h']
      rw [Finset.sum_congr rfl heq]
      simp [hmem]
    rw [hfilt]
    ring
  rw [hsumK, hsumN, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro p hp
  have hzero := hpt p hp
  calc
    g * (p * ∑ i, if pK i = p then wK i * (vK i - p) else 0) +
        (1 - g) * (p * ∑ j, if pN j = p then wN j * (vN j - p) else 0) =
      p * (g * ∑ i, (if pK i = p then wK i * (vK i - p) else 0) +
        (1 - g) * ∑ j, (if pN j = p then wN j * (vN j - p) else 0)) := by ring
    _ = p * 0 := by rw [hzero]
    _ = 0 := mul_zero p

/-- Main finite-distribution theorem (`wn:thm:cap`): in any calibrated two-regime market,
the uninformed mean-square price is capped by `sharpVarBound g sigma`. -/
theorem TwoRegimeMarket.en_p2_le_sharp {m n : ℕ} {g sigma : ℝ}
    (M : TwoRegimeMarket m n g sigma) :
    ∑ j, M.wN j * M.pN j ^ 2 ≤ sharpVarBound g sigma := by
  have hunrel :
      ∑ j, M.wN j * ((M.vN j - M.pN j) * M.pN j) =
        -(∑ j, M.wN j * M.pN j ^ 2) := by
    have hsplit :
        ∑ j, M.wN j * ((M.vN j - M.pN j) * M.pN j) =
          (∑ j, M.wN j * (M.vN j * M.pN j)) - (∑ j, M.wN j * M.pN j ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsplit, M.hzero_corrN]
    ring
  have hcal' :
      g * ∑ i, M.wK i * ((M.vK i - M.pK i) * M.pK i) +
        (1 - g) * (-(∑ j, M.wN j * M.pN j ^ 2)) = 0 := by
    rw [← hunrel]
    exact M.hcal
  have hsq :
      ∑ i, M.wK i * ((M.vK i - M.pK i) * M.pK i) ≤ (1 / 4) * 1 * sigma ^ 2 := by
    calc
      ∑ i, M.wK i * ((M.vK i - M.pK i) * M.pK i) ≤
          ∑ i, M.wK i * (M.vK i ^ 2 / 4) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (completing_the_square_le _ _) (M.hwK_nonneg i)
      _ = (1 / 4) * ∑ i, M.wK i * M.vK i ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ (1 / 4) * sigma ^ 2 :=
        mul_le_mul_of_nonneg_left M.hvarK (by norm_num)
      _ = (1 / 4) * 1 * sigma ^ 2 := by ring
  exact sharp_calibration_bound M.hg0 M.hg1 le_rfl hcal' hsq

/-! ### Section 4: Sharpness Constructions (Nonvacuous Witnesses for all `g ∈ [0, 1)`) -/

/-- Low-prior sharpness construction (`0 ≤ g ≤ 1/2`): two-point `V ∈ {σ, -σ}`,
`P = V / 2` in `K`, and `P ∈ {σ/2, -σ/2, 0}` in `N`. -/
noncomputable def lowGMarket {g sigma : ℝ} (hg0 : 0 ≤ g) (hg_half : g ≤ 1 / 2) :
    TwoRegimeMarket 2 3 g sigma where
  wK := fun _ => 1 / 2
  vK := fun i => if i = 0 then sigma else -sigma
  pK := fun i => if i = 0 then sigma / 2 else -sigma / 2
  wN := fun j =>
    match j with
    | ⟨0, _⟩ => g / (2 * (1 - g))
    | ⟨1, _⟩ => g / (2 * (1 - g))
    | ⟨2, _⟩ => (1 - 2 * g) / (1 - g)
  vN := fun _ => 0
  pN := fun j =>
    match j with
    | ⟨0, _⟩ => sigma / 2
    | ⟨1, _⟩ => -sigma / 2
    | ⟨2, _⟩ => 0
  hg0 := hg0
  hg1 := by linarith
  hwK_nonneg := by intro i; norm_num
  hwK_sum := by
    rw [Fin.sum_univ_two]
    norm_num
  hwN_nonneg := by
    intro j
    have h1g : 0 < 1 - g := by linarith
    fin_cases j
    · positivity
    · positivity
    · exact div_nonneg (by linarith) h1g.le
  hwN_sum := by
    have h1g : 1 - g ≠ 0 := by linarith
    rw [Fin.sum_univ_three]
    change g / (2 * (1 - g)) + g / (2 * (1 - g)) + (1 - 2 * g) / (1 - g) = 1
    field_simp [h1g]
    ring
  hvarK := by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    rw [neg_sq]
    linarith
  hzero_corrN := by
    rw [Fin.sum_univ_three]
    norm_num
  hcal := by
    have h1g : 1 - g ≠ 0 := by linarith
    rw [Fin.sum_univ_two, Fin.sum_univ_three]
    change
      g * ((1 / 2) * ((sigma - sigma / 2) * (sigma / 2)) +
           (1 / 2) * ((-sigma - -sigma / 2) * (-sigma / 2))) +
      (1 - g) * (g / (2 * (1 - g)) * ((0 - sigma / 2) * (sigma / 2)) +
                 g / (2 * (1 - g)) * ((0 - -sigma / 2) * (-sigma / 2)) +
                 (1 - 2 * g) / (1 - g) * ((0 - 0) * 0)) = 0
    field_simp [h1g]
    ring

/-- Theorem: for every `g ∈ [0, 1/2]`, `lowGMarket` attains the sharp bound with equality. -/
theorem sharpness_low_g {g sigma : ℝ} (hg0 : 0 ≤ g) (hg_half : g ≤ 1 / 2) :
    let M := lowGMarket (sigma := sigma) hg0 hg_half
    ∑ j, M.wN j * M.pN j ^ 2 = sharpVarBound g sigma := by
  have h1g : 1 - g ≠ 0 := by linarith
  dsimp [lowGMarket, sharpVarBound]
  rw [Fin.sum_univ_three]
  change
    g / (2 * (1 - g)) * (sigma / 2) ^ 2 +
      g / (2 * (1 - g)) * (-sigma / 2) ^ 2 +
      (1 - 2 * g) / (1 - g) * 0 ^ 2 =
    g / (4 * (1 - g)) * sigma ^ 2
  field_simp [h1g]
  ring

/-- High-prior sharpness construction (`1/2 < g < 1`): three-point
`V ∈ {σ √(g/(1-g)), -σ √(g/(1-g)), 0}`, `P = V / 2` in `K`,
and `P ∈ {±(σ/2) √(g/(1-g))}` with probability `1/2` each in `N`. -/
noncomputable def highGMarket {g sigma : ℝ} (hg_half : 1 / 2 < g) (hg1 : g < 1) :
    TwoRegimeMarket 3 2 g sigma where
  wK := fun i =>
    match i with
    | ⟨0, _⟩ => (1 - g) / (2 * g)
    | ⟨1, _⟩ => (1 - g) / (2 * g)
    | ⟨2, _⟩ => (2 * g - 1) / g
  vK := fun i =>
    let a := Real.sqrt (g / (1 - g))
    match i with
    | ⟨0, _⟩ => sigma * a
    | ⟨1, _⟩ => -sigma * a
    | ⟨2, _⟩ => 0
  pK := fun i =>
    let a := Real.sqrt (g / (1 - g))
    match i with
    | ⟨0, _⟩ => sigma * a / 2
    | ⟨1, _⟩ => -sigma * a / 2
    | ⟨2, _⟩ => 0
  wN := fun _ => 1 / 2
  vN := fun _ => 0
  pN := fun j =>
    let a := Real.sqrt (g / (1 - g))
    if j = 0 then sigma * a / 2 else -sigma * a / 2
  hg0 := by linarith
  hg1 := hg1
  hwK_nonneg := by
    intro i
    have hgpos : 0 < g := by linarith
    have h1g : 0 < 1 - g := by linarith
    fin_cases i
    · exact div_nonneg h1g.le (by linarith)
    · exact div_nonneg h1g.le (by linarith)
    · exact div_nonneg (by linarith) hgpos.le
  hwK_sum := by
    have hgpos : g ≠ 0 := by linarith
    rw [Fin.sum_univ_three]
    change (1 - g) / (2 * g) + (1 - g) / (2 * g) + (2 * g - 1) / g = 1
    field_simp [hgpos]
    ring
  hwN_nonneg := by intro j; norm_num
  hwN_sum := by rw [Fin.sum_univ_two]; norm_num
  hvarK := by
    have hgpos : 0 < g := by linarith
    have h1g : 0 < 1 - g := by linarith
    have ha2 : Real.sqrt (g / (1 - g)) ^ 2 = g / (1 - g) :=
      Real.sq_sqrt (div_nonneg hgpos.le h1g.le)
    rw [Fin.sum_univ_three]
    change
      (1 - g) / (2 * g) * (sigma * Real.sqrt (g / (1 - g))) ^ 2 +
        (1 - g) / (2 * g) * (-sigma * Real.sqrt (g / (1 - g))) ^ 2 +
        (2 * g - 1) / g * 0 ^ 2 ≤ sigma ^ 2
    have heq :
        (1 - g) / (2 * g) * (sigma * Real.sqrt (g / (1 - g))) ^ 2 +
          (1 - g) / (2 * g) * (-sigma * Real.sqrt (g / (1 - g))) ^ 2 +
          (2 * g - 1) / g * 0 ^ 2 =
        ((1 - g) / g) * (sigma ^ 2 * Real.sqrt (g / (1 - g)) ^ 2) := by
      ring
    rw [heq, ha2]
    have hsimp : ((1 - g) / g) * (sigma ^ 2 * (g / (1 - g))) = sigma ^ 2 := by
      field_simp [hgpos.ne', h1g.ne']
    rw [hsimp]
  hzero_corrN := by
    rw [Fin.sum_univ_two]
    norm_num
  hcal := by
    have hgpos : g ≠ 0 := by linarith
    have h1g : 1 - g ≠ 0 := by linarith
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    change
      g * ((1 - g) / (2 * g) * ((sigma * Real.sqrt (g / (1 - g)) - sigma * Real.sqrt (g / (1 - g)) / 2) *
            (sigma * Real.sqrt (g / (1 - g)) / 2)) +
           (1 - g) / (2 * g) * ((-sigma * Real.sqrt (g / (1 - g)) - -sigma * Real.sqrt (g / (1 - g)) / 2) *
            (-sigma * Real.sqrt (g / (1 - g)) / 2)) +
           (2 * g - 1) / g * ((0 - 0) * 0)) +
      (1 - g) * ((1 / 2) * ((0 - sigma * Real.sqrt (g / (1 - g)) / 2) * (sigma * Real.sqrt (g / (1 - g)) / 2)) +
                 (1 / 2) * ((0 - -sigma * Real.sqrt (g / (1 - g)) / 2) * (-sigma * Real.sqrt (g / (1 - g)) / 2))) = 0
    field_simp [hgpos, h1g]
    ring

/-- Theorem: for every `g ∈ (1/2, 1)`, `highGMarket` attains the sharp bound with equality. -/
theorem sharpness_high_g {g sigma : ℝ} (hg_half : 1 / 2 < g) (hg1 : g < 1) :
    let M := highGMarket (sigma := sigma) hg_half hg1
    ∑ j, M.wN j * M.pN j ^ 2 = sharpVarBound g sigma := by
  have hgpos : 0 ≤ g := by linarith
  have h1g : 0 < 1 - g := by linarith
  have ha2 : Real.sqrt (g / (1 - g)) ^ 2 = g / (1 - g) :=
    Real.sq_sqrt (div_nonneg hgpos h1g.le)
  dsimp [highGMarket, sharpVarBound]
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  have heq :
      (1 / 2 : ℝ) * (sigma * Real.sqrt (g / (1 - g)) / 2) ^ 2 +
        (1 / 2 : ℝ) * (-sigma * Real.sqrt (g / (1 - g)) / 2) ^ 2 =
      (1 / 4 : ℝ) * (sigma ^ 2 * Real.sqrt (g / (1 - g)) ^ 2) := by
    ring
  rw [heq, ha2]
  field_simp [h1g.ne']

/-- Concrete nonvacuous witness at `g = 1/2`, `σ = 2`: attains `E_N[P²] = 1`, RMS `= 1 = σ/2`. -/
theorem witness_g_half_sigma_two :
    let M := lowGMarket (g := 1 / 2) (sigma := 2) (by norm_num) (by norm_num)
    ∑ j, M.wN j * M.pN j ^ 2 = 1 ∧
      ∑ j, M.wN j * M.pN j ^ 2 ≤ sharpVarBound (1 / 2) 2 ∧
      sharpRmsBound (1 / 2) 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sharpness_low_g (by norm_num) (by norm_num)]
    simp only [sharpVarBound]
    norm_num
  · exact TwoRegimeMarket.en_p2_le_sharp _
  · rw [rms_half_sigma_at_half (by norm_num)]
    norm_num

/-- Concrete nonvacuous witness at `g = 4/5`, `σ = 1`: attains `E_N[P²] = 1`, RMS `= 1 = σ`. -/
theorem witness_g_four_fifths_sigma_one :
    let M := highGMarket (g := 4 / 5) (sigma := 1) (by norm_num) (by norm_num)
    ∑ j, M.wN j * M.pN j ^ 2 = 1 ∧
      ∑ j, M.wN j * M.pN j ^ 2 ≤ sharpVarBound (4 / 5) 1 ∧
      sharpRmsBound (4 / 5) 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sharpness_high_g (by norm_num) (by norm_num)]
    simp only [sharpVarBound]
    norm_num
  · exact TwoRegimeMarket.en_p2_le_sharp _
  · rw [rms_one_sigma_at_four_fifths (by norm_num)]

/-! ### Section 5: Non-Degenerate Full-Variance (`E_N[V²] = σ²`) Sharpness Witnesses -/

/-- Non-degenerate low-prior sharpness construction (`0 ≤ g ≤ 1/2`): pairs each price
`P ∈ {σ/2, -σ/2, 0}` in `N` with an independent uniform draw `V ∈ {σ, -σ}`, giving
`E_N[V] = 0`, `E_N[V²] = σ²`, `E_N[VP] = 0`, overall `E[V²] = σ²`, and exact pointwise
calibration `E[V | P = p] = p`. -/
noncomputable def lowGMarketFullVar {g sigma : ℝ} (hg0 : 0 ≤ g) (hg_half : g ≤ 1 / 2) :
    TwoRegimeMarket 2 6 g sigma where
  wK := fun _ => 1 / 2
  vK := fun i => if i = 0 then sigma else -sigma
  pK := fun i => if i = 0 then sigma / 2 else -sigma / 2
  wN := fun j =>
    match j with
    | ⟨0, _⟩ => g / (4 * (1 - g))
    | ⟨1, _⟩ => g / (4 * (1 - g))
    | ⟨2, _⟩ => g / (4 * (1 - g))
    | ⟨3, _⟩ => g / (4 * (1 - g))
    | ⟨4, _⟩ => (1 - 2 * g) / (2 * (1 - g))
    | ⟨5, _⟩ => (1 - 2 * g) / (2 * (1 - g))
  vN := fun j =>
    match j with
    | ⟨0, _⟩ => sigma
    | ⟨1, _⟩ => -sigma
    | ⟨2, _⟩ => sigma
    | ⟨3, _⟩ => -sigma
    | ⟨4, _⟩ => sigma
    | ⟨5, _⟩ => -sigma
  pN := fun j =>
    match j with
    | ⟨0, _⟩ => sigma / 2
    | ⟨1, _⟩ => sigma / 2
    | ⟨2, _⟩ => -sigma / 2
    | ⟨3, _⟩ => -sigma / 2
    | ⟨4, _⟩ => 0
    | ⟨5, _⟩ => 0
  hg0 := hg0
  hg1 := by linarith
  hwK_nonneg := by intro i; norm_num
  hwK_sum := by
    rw [Fin.sum_univ_two]
    norm_num
  hwN_nonneg := by
    intro j
    have h1g : 0 < 1 - g := by linarith
    fin_cases j
    · exact div_nonneg hg0 (by linarith)
    · exact div_nonneg hg0 (by linarith)
    · exact div_nonneg hg0 (by linarith)
    · exact div_nonneg hg0 (by linarith)
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg (by linarith) (by linarith)
  hwN_sum := by
    have h1g : 1 - g ≠ 0 := by linarith
    rw [Fin.sum_univ_six]
    change
      g / (4 * (1 - g)) + g / (4 * (1 - g)) + g / (4 * (1 - g)) + g / (4 * (1 - g)) +
        (1 - 2 * g) / (2 * (1 - g)) + (1 - 2 * g) / (2 * (1 - g)) = 1
    field_simp [h1g]
    ring
  hvarK := by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    rw [neg_sq]
    linarith
  hzero_corrN := by
    rw [Fin.sum_univ_six]
    change
      g / (4 * (1 - g)) * (sigma * (sigma / 2)) +
      g / (4 * (1 - g)) * (-sigma * (sigma / 2)) +
      g / (4 * (1 - g)) * (sigma * (-sigma / 2)) +
      g / (4 * (1 - g)) * (-sigma * (-sigma / 2)) +
      (1 - 2 * g) / (2 * (1 - g)) * (sigma * 0) +
      (1 - 2 * g) / (2 * (1 - g)) * (-sigma * 0) = 0
    ring
  hcal := by
    have h1g : 1 - g ≠ 0 := by linarith
    rw [Fin.sum_univ_two, Fin.sum_univ_six]
    change
      g * ((1 / 2) * ((sigma - sigma / 2) * (sigma / 2)) +
           (1 / 2) * ((-sigma - -sigma / 2) * (-sigma / 2))) +
      (1 - g) * (g / (4 * (1 - g)) * ((sigma - sigma / 2) * (sigma / 2)) +
                 g / (4 * (1 - g)) * ((-sigma - sigma / 2) * (sigma / 2)) +
                 g / (4 * (1 - g)) * ((sigma - -sigma / 2) * (-sigma / 2)) +
                 g / (4 * (1 - g)) * ((-sigma - -sigma / 2) * (-sigma / 2)) +
                 (1 - 2 * g) / (2 * (1 - g)) * ((sigma - 0) * 0) +
                 (1 - 2 * g) / (2 * (1 - g)) * ((-sigma - 0) * 0)) = 0
    field_simp [h1g]
    ring

/-- For every `g ∈ [0, 1/2]`, `lowGMarketFullVar` attains the sharp bound with equality
while maintaining `E_N[V] = 0`, `E_N[V²] = σ²`, `E_N[VP] = 0`, and overall `E[V²] = σ²`. -/
theorem sharpness_low_g_full_var {g sigma : ℝ} (hg0 : 0 ≤ g) (hg_half : g ≤ 1 / 2) :
    let M := lowGMarketFullVar (sigma := sigma) hg0 hg_half
    ∑ j, M.wN j * M.pN j ^ 2 = sharpVarBound g sigma ∧
      ∑ j, M.wN j * M.vN j = 0 ∧
      ∑ j, M.wN j * M.vN j ^ 2 = sigma ^ 2 ∧
      ∑ j, M.wN j * (M.vN j * M.pN j) = 0 ∧
      g * (∑ i, M.wK i * M.vK i ^ 2) + (1 - g) * (∑ j, M.wN j * M.vN j ^ 2) = sigma ^ 2 := by
  have h1g : 1 - g ≠ 0 := by linarith
  have hvarN :
      ∑ j, (lowGMarketFullVar (sigma := sigma) hg0 hg_half).wN j *
        (lowGMarketFullVar (sigma := sigma) hg0 hg_half).vN j ^ 2 = sigma ^ 2 := by
    dsimp [lowGMarketFullVar]
    rw [Fin.sum_univ_six]
    change
      g / (4 * (1 - g)) * sigma ^ 2 +
      g / (4 * (1 - g)) * (-sigma) ^ 2 +
      g / (4 * (1 - g)) * sigma ^ 2 +
      g / (4 * (1 - g)) * (-sigma) ^ 2 +
      (1 - 2 * g) / (2 * (1 - g)) * sigma ^ 2 +
      (1 - 2 * g) / (2 * (1 - g)) * (-sigma) ^ 2 = sigma ^ 2
    field_simp [h1g]
    ring
  refine ⟨?_, ?_, hvarN, (lowGMarketFullVar (sigma := sigma) hg0 hg_half).hzero_corrN, ?_⟩
  · dsimp [lowGMarketFullVar, sharpVarBound]
    rw [Fin.sum_univ_six]
    change
      g / (4 * (1 - g)) * (sigma / 2) ^ 2 +
      g / (4 * (1 - g)) * (sigma / 2) ^ 2 +
      g / (4 * (1 - g)) * (-sigma / 2) ^ 2 +
      g / (4 * (1 - g)) * (-sigma / 2) ^ 2 +
      (1 - 2 * g) / (2 * (1 - g)) * 0 ^ 2 +
      (1 - 2 * g) / (2 * (1 - g)) * 0 ^ 2 =
      g / (4 * (1 - g)) * sigma ^ 2
    field_simp [h1g]
    ring
  · dsimp [lowGMarketFullVar]
    rw [Fin.sum_univ_six]
    change
      g / (4 * (1 - g)) * sigma +
      g / (4 * (1 - g)) * (-sigma) +
      g / (4 * (1 - g)) * sigma +
      g / (4 * (1 - g)) * (-sigma) +
      (1 - 2 * g) / (2 * (1 - g)) * sigma +
      (1 - 2 * g) / (2 * (1 - g)) * (-sigma) = 0
    ring
  · have hvarK :
        ∑ i, (lowGMarketFullVar (sigma := sigma) hg0 hg_half).wK i *
          (lowGMarketFullVar (sigma := sigma) hg0 hg_half).vK i ^ 2 = sigma ^ 2 := by
      dsimp [lowGMarketFullVar]
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      ring
    rw [hvarK, hvarN]
    ring

/-- Exact pointwise calibration `E[V | P = p] = p` for `lowGMarketFullVar` at every price `p`. -/
theorem lowGMarketFullVar_pointwise_cal {g sigma : ℝ} (hg0 : 0 ≤ g) (hg_half : g ≤ 1 / 2)
    (p : ℝ) :
    let M := lowGMarketFullVar (sigma := sigma) hg0 hg_half
    g * ∑ i, (if M.pK i = p then M.wK i * (M.vK i - p) else 0) +
      (1 - g) * ∑ j, (if M.pN j = p then M.wN j * (M.vN j - p) else 0) = 0 := by
  have h1g : 1 - g ≠ 0 := by linarith
  dsimp [lowGMarketFullVar]
  rw [Fin.sum_univ_two, Fin.sum_univ_six]
  simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  have ht1 :
      g * (if sigma / 2 = p then (1 / 2 : ℝ) * (sigma - p) else 0) +
        (1 - g) * ((if sigma / 2 = p then g / (4 * (1 - g)) * (sigma - p) else 0) +
                   (if sigma / 2 = p then g / (4 * (1 - g)) * (-sigma - p) else 0)) = 0 := by
    by_cases h : sigma / 2 = p
    · rw [← h]; simp; field_simp [h1g]; ring
    · simp only [h, ↓reduceIte]; ring
  have ht2 :
      g * (if -sigma / 2 = p then (1 / 2 : ℝ) * (-sigma - p) else 0) +
        (1 - g) * ((if -sigma / 2 = p then g / (4 * (1 - g)) * (sigma - p) else 0) +
                   (if -sigma / 2 = p then g / (4 * (1 - g)) * (-sigma - p) else 0)) = 0 := by
    by_cases h : -sigma / 2 = p
    · rw [← h]; simp; field_simp [h1g]; ring
    · simp only [h, ↓reduceIte]; ring
  have ht3 :
      (1 - g) * ((if 0 = p then (1 - 2 * g) / (2 * (1 - g)) * (sigma - p) else 0) +
                 (if 0 = p then (1 - 2 * g) / (2 * (1 - g)) * (-sigma - p) else 0)) = 0 := by
    by_cases h : 0 = p
    · rw [← h]; simp
    · simp only [h, ↓reduceIte]; ring
  change
    g * ((if sigma / 2 = p then (1 / 2 : ℝ) * (sigma - p) else 0) +
         (if -sigma / 2 = p then (1 / 2 : ℝ) * (-sigma - p) else 0)) +
    (1 - g) * ((if sigma / 2 = p then g / (4 * (1 - g)) * (sigma - p) else 0) +
               (if sigma / 2 = p then g / (4 * (1 - g)) * (-sigma - p) else 0) +
               (if -sigma / 2 = p then g / (4 * (1 - g)) * (sigma - p) else 0) +
               (if -sigma / 2 = p then g / (4 * (1 - g)) * (-sigma - p) else 0) +
               (if 0 = p then (1 - 2 * g) / (2 * (1 - g)) * (sigma - p) else 0) +
               (if 0 = p then (1 - 2 * g) / (2 * (1 - g)) * (-sigma - p) else 0)) = 0
  linarith [ht1, ht2, ht3]

/-- Non-degenerate high-prior sharpness construction (`1/2 < g < 1`): pairs each price
`P ∈ {±(σ/2) √(g/(1-g))}` in `N` with an independent uniform draw `V ∈ {σ, -σ}`, giving
`E_N[V] = 0`, `E_N[V²] = σ²`, `E_N[VP] = 0`, overall `E[V²] = σ²`, and exact pointwise
calibration `E[V | P = p] = p`. -/
noncomputable def highGMarketFullVar {g sigma : ℝ} (hg_half : 1 / 2 < g) (hg1 : g < 1) :
    TwoRegimeMarket 3 4 g sigma where
  wK := fun i =>
    match i with
    | ⟨0, _⟩ => (1 - g) / (2 * g)
    | ⟨1, _⟩ => (1 - g) / (2 * g)
    | ⟨2, _⟩ => (2 * g - 1) / g
  vK := fun i =>
    let a := Real.sqrt (g / (1 - g))
    match i with
    | ⟨0, _⟩ => sigma * a
    | ⟨1, _⟩ => -sigma * a
    | ⟨2, _⟩ => 0
  pK := fun i =>
    let a := Real.sqrt (g / (1 - g))
    match i with
    | ⟨0, _⟩ => sigma * a / 2
    | ⟨1, _⟩ => -sigma * a / 2
    | ⟨2, _⟩ => 0
  wN := fun _ => 1 / 4
  vN := fun j =>
    match j with
    | ⟨0, _⟩ => sigma
    | ⟨1, _⟩ => -sigma
    | ⟨2, _⟩ => sigma
    | ⟨3, _⟩ => -sigma
  pN := fun j =>
    let a := Real.sqrt (g / (1 - g))
    match j with
    | ⟨0, _⟩ => sigma * a / 2
    | ⟨1, _⟩ => sigma * a / 2
    | ⟨2, _⟩ => -sigma * a / 2
    | ⟨3, _⟩ => -sigma * a / 2
  hg0 := by linarith
  hg1 := hg1
  hwK_nonneg := by
    intro i
    have hgpos : 0 < g := by linarith
    have h1g : 0 < 1 - g := by linarith
    fin_cases i
    · exact div_nonneg h1g.le (by linarith)
    · exact div_nonneg h1g.le (by linarith)
    · exact div_nonneg (by linarith) hgpos.le
  hwK_sum := by
    have hgpos : g ≠ 0 := by linarith
    rw [Fin.sum_univ_three]
    change (1 - g) / (2 * g) + (1 - g) / (2 * g) + (2 * g - 1) / g = 1
    field_simp [hgpos]
    ring
  hwN_nonneg := by intro j; norm_num
  hwN_sum := by rw [Fin.sum_univ_four]; norm_num
  hvarK := by
    have hgpos : 0 < g := by linarith
    have h1g : 0 < 1 - g := by linarith
    have ha2 : Real.sqrt (g / (1 - g)) ^ 2 = g / (1 - g) :=
      Real.sq_sqrt (div_nonneg hgpos.le h1g.le)
    rw [Fin.sum_univ_three]
    change
      (1 - g) / (2 * g) * (sigma * Real.sqrt (g / (1 - g))) ^ 2 +
        (1 - g) / (2 * g) * (-sigma * Real.sqrt (g / (1 - g))) ^ 2 +
        (2 * g - 1) / g * 0 ^ 2 ≤ sigma ^ 2
    have heq :
        (1 - g) / (2 * g) * (sigma * Real.sqrt (g / (1 - g))) ^ 2 +
          (1 - g) / (2 * g) * (-sigma * Real.sqrt (g / (1 - g))) ^ 2 +
          (2 * g - 1) / g * 0 ^ 2 =
        ((1 - g) / g) * (sigma ^ 2 * Real.sqrt (g / (1 - g)) ^ 2) := by
      ring
    rw [heq, ha2]
    have hsimp : ((1 - g) / g) * (sigma ^ 2 * (g / (1 - g))) = sigma ^ 2 := by
      field_simp [hgpos.ne', h1g.ne']
    rw [hsimp]
  hzero_corrN := by
    rw [Fin.sum_univ_four]
    change
      (1 / 4 : ℝ) * (sigma * (sigma * Real.sqrt (g / (1 - g)) / 2)) +
      (1 / 4 : ℝ) * (-sigma * (sigma * Real.sqrt (g / (1 - g)) / 2)) +
      (1 / 4 : ℝ) * (sigma * (-sigma * Real.sqrt (g / (1 - g)) / 2)) +
      (1 / 4 : ℝ) * (-sigma * (-sigma * Real.sqrt (g / (1 - g)) / 2)) = 0
    ring
  hcal := by
    have hgpos : g ≠ 0 := by linarith
    have h1g : 1 - g ≠ 0 := by linarith
    rw [Fin.sum_univ_three, Fin.sum_univ_four]
    change
      g * ((1 - g) / (2 * g) * ((sigma * Real.sqrt (g / (1 - g)) - sigma * Real.sqrt (g / (1 - g)) / 2) *
            (sigma * Real.sqrt (g / (1 - g)) / 2)) +
           (1 - g) / (2 * g) * ((-sigma * Real.sqrt (g / (1 - g)) - -sigma * Real.sqrt (g / (1 - g)) / 2) *
            (-sigma * Real.sqrt (g / (1 - g)) / 2)) +
           (2 * g - 1) / g * ((0 - 0) * 0)) +
      (1 - g) * ((1 / 4) * ((sigma - sigma * Real.sqrt (g / (1 - g)) / 2) *
                    (sigma * Real.sqrt (g / (1 - g)) / 2)) +
                 (1 / 4) * ((-sigma - sigma * Real.sqrt (g / (1 - g)) / 2) *
                    (sigma * Real.sqrt (g / (1 - g)) / 2)) +
                 (1 / 4) * ((sigma - -sigma * Real.sqrt (g / (1 - g)) / 2) *
                    (-sigma * Real.sqrt (g / (1 - g)) / 2)) +
                 (1 / 4) * ((-sigma - -sigma * Real.sqrt (g / (1 - g)) / 2) *
                    (-sigma * Real.sqrt (g / (1 - g)) / 2))) = 0
    field_simp [hgpos, h1g]
    ring

/-- For every `g ∈ (1/2, 1)`, `highGMarketFullVar` attains the sharp bound with equality
while maintaining `E_N[V] = 0`, `E_N[V²] = σ²`, `E_N[VP] = 0`, and overall `E[V²] = σ²`. -/
theorem sharpness_high_g_full_var {g sigma : ℝ} (hg_half : 1 / 2 < g) (hg1 : g < 1) :
    let M := highGMarketFullVar (sigma := sigma) hg_half hg1
    ∑ j, M.wN j * M.pN j ^ 2 = sharpVarBound g sigma ∧
      ∑ j, M.wN j * M.vN j = 0 ∧
      ∑ j, M.wN j * M.vN j ^ 2 = sigma ^ 2 ∧
      ∑ j, M.wN j * (M.vN j * M.pN j) = 0 ∧
      g * (∑ i, M.wK i * M.vK i ^ 2) + (1 - g) * (∑ j, M.wN j * M.vN j ^ 2) = sigma ^ 2 := by
  have hgpos : 0 < g := by linarith
  have h1g : 0 < 1 - g := by linarith
  have ha2 : Real.sqrt (g / (1 - g)) ^ 2 = g / (1 - g) :=
    Real.sq_sqrt (div_nonneg hgpos.le h1g.le)
  have hvarN :
      ∑ j, (highGMarketFullVar (sigma := sigma) hg_half hg1).wN j *
        (highGMarketFullVar (sigma := sigma) hg_half hg1).vN j ^ 2 = sigma ^ 2 := by
    dsimp [highGMarketFullVar]
    rw [Fin.sum_univ_four]
    change
      (1 / 4 : ℝ) * sigma ^ 2 +
      (1 / 4 : ℝ) * (-sigma) ^ 2 +
      (1 / 4 : ℝ) * sigma ^ 2 +
      (1 / 4 : ℝ) * (-sigma) ^ 2 = sigma ^ 2
    ring
  refine ⟨?_, ?_, hvarN, (highGMarketFullVar (sigma := sigma) hg_half hg1).hzero_corrN, ?_⟩
  · dsimp [highGMarketFullVar, sharpVarBound]
    rw [Fin.sum_univ_four]
    change
      (1 / 4 : ℝ) * (sigma * Real.sqrt (g / (1 - g)) / 2) ^ 2 +
      (1 / 4 : ℝ) * (sigma * Real.sqrt (g / (1 - g)) / 2) ^ 2 +
      (1 / 4 : ℝ) * (-sigma * Real.sqrt (g / (1 - g)) / 2) ^ 2 +
      (1 / 4 : ℝ) * (-sigma * Real.sqrt (g / (1 - g)) / 2) ^ 2 =
      g / (4 * (1 - g)) * sigma ^ 2
    have heq :
        (1 / 4 : ℝ) * (sigma * Real.sqrt (g / (1 - g)) / 2) ^ 2 +
        (1 / 4 : ℝ) * (sigma * Real.sqrt (g / (1 - g)) / 2) ^ 2 +
        (1 / 4 : ℝ) * (-sigma * Real.sqrt (g / (1 - g)) / 2) ^ 2 +
        (1 / 4 : ℝ) * (-sigma * Real.sqrt (g / (1 - g)) / 2) ^ 2 =
        (1 / 4 : ℝ) * (sigma ^ 2 * Real.sqrt (g / (1 - g)) ^ 2) := by
      ring
    rw [heq, ha2]
    field_simp [h1g.ne']
  · dsimp [highGMarketFullVar]
    rw [Fin.sum_univ_four]
    change
      (1 / 4 : ℝ) * sigma +
      (1 / 4 : ℝ) * (-sigma) +
      (1 / 4 : ℝ) * sigma +
      (1 / 4 : ℝ) * (-sigma) = 0
    ring
  · have hvarK :
        ∑ i, (highGMarketFullVar (sigma := sigma) hg_half hg1).wK i *
          (highGMarketFullVar (sigma := sigma) hg_half hg1).vK i ^ 2 = sigma ^ 2 := by
      dsimp [highGMarketFullVar]
      rw [Fin.sum_univ_three]
      change
        (1 - g) / (2 * g) * (sigma * Real.sqrt (g / (1 - g))) ^ 2 +
          (1 - g) / (2 * g) * (-sigma * Real.sqrt (g / (1 - g))) ^ 2 +
          (2 * g - 1) / g * 0 ^ 2 = sigma ^ 2
      have heq :
          (1 - g) / (2 * g) * (sigma * Real.sqrt (g / (1 - g))) ^ 2 +
            (1 - g) / (2 * g) * (-sigma * Real.sqrt (g / (1 - g))) ^ 2 +
            (2 * g - 1) / g * 0 ^ 2 =
          ((1 - g) / g) * (sigma ^ 2 * Real.sqrt (g / (1 - g)) ^ 2) := by
        ring
      rw [heq, ha2]
      field_simp [hgpos.ne', h1g.ne']
    rw [hvarK, hvarN]
    ring

/-- Exact pointwise calibration `E[V | P = p] = p` for `highGMarketFullVar` at every price `p`. -/
theorem highGMarketFullVar_pointwise_cal {g sigma : ℝ} (hg_half : 1 / 2 < g) (hg1 : g < 1)
    (p : ℝ) :
    let M := highGMarketFullVar (sigma := sigma) hg_half hg1
    g * ∑ i, (if M.pK i = p then M.wK i * (M.vK i - p) else 0) +
      (1 - g) * ∑ j, (if M.pN j = p then M.wN j * (M.vN j - p) else 0) = 0 := by
  have hgpos : g ≠ 0 := by linarith
  dsimp [highGMarketFullVar]
  rw [Fin.sum_univ_three, Fin.sum_univ_four]
  have ht1 :
      g * (if sigma * Real.sqrt (g / (1 - g)) / 2 = p then
            (1 - g) / (2 * g) * (sigma * Real.sqrt (g / (1 - g)) - p) else 0) +
        (1 - g) * ((if sigma * Real.sqrt (g / (1 - g)) / 2 = p then (1 / 4 : ℝ) * (sigma - p) else 0) +
                   (if sigma * Real.sqrt (g / (1 - g)) / 2 = p then (1 / 4 : ℝ) * (-sigma - p) else 0)) = 0 := by
    by_cases h : sigma * Real.sqrt (g / (1 - g)) / 2 = p
    · rw [← h]; simp; field_simp [hgpos]; ring
    · simp only [h, ↓reduceIte]; ring
  have ht2 :
      g * (if -sigma * Real.sqrt (g / (1 - g)) / 2 = p then
            (1 - g) / (2 * g) * (-sigma * Real.sqrt (g / (1 - g)) - p) else 0) +
        (1 - g) * ((if -sigma * Real.sqrt (g / (1 - g)) / 2 = p then (1 / 4 : ℝ) * (sigma - p) else 0) +
                   (if -sigma * Real.sqrt (g / (1 - g)) / 2 = p then (1 / 4 : ℝ) * (-sigma - p) else 0)) = 0 := by
    by_cases h : -sigma * Real.sqrt (g / (1 - g)) / 2 = p
    · rw [← h]; simp; field_simp [hgpos]; ring
    · simp only [h, ↓reduceIte]; ring
  have ht3 :
      g * (if 0 = p then (2 * g - 1) / g * (0 - p) else 0) = 0 := by
    by_cases h : 0 = p
    · rw [← h]; simp
    · simp only [h, ↓reduceIte]; ring
  change
    g * ((if sigma * Real.sqrt (g / (1 - g)) / 2 = p then
            (1 - g) / (2 * g) * (sigma * Real.sqrt (g / (1 - g)) - p) else 0) +
         (if -sigma * Real.sqrt (g / (1 - g)) / 2 = p then
            (1 - g) / (2 * g) * (-sigma * Real.sqrt (g / (1 - g)) - p) else 0) +
         (if 0 = p then (2 * g - 1) / g * (0 - p) else 0)) +
    (1 - g) * ((if sigma * Real.sqrt (g / (1 - g)) / 2 = p then (1 / 4 : ℝ) * (sigma - p) else 0) +
               (if sigma * Real.sqrt (g / (1 - g)) / 2 = p then (1 / 4 : ℝ) * (-sigma - p) else 0) +
               (if -sigma * Real.sqrt (g / (1 - g)) / 2 = p then (1 / 4 : ℝ) * (sigma - p) else 0) +
               (if -sigma * Real.sqrt (g / (1 - g)) / 2 = p then (1 / 4 : ℝ) * (-sigma - p) else 0)) = 0
  linarith [ht1, ht2, ht3]

/-- Concrete non-degenerate witness at `g = 1/2`, `σ = 2`: attains `E_N[P²] = 1`,
`E_N[V] = 0`, `E_N[V²] = 4 = σ²`, `E_N[VP] = 0`, and overall `E[V²] = 4`. -/
theorem witness_full_var_g_half_sigma_two :
    let M := lowGMarketFullVar (g := 1 / 2) (sigma := 2) (by norm_num) (by norm_num)
    ∑ j, M.wN j * M.pN j ^ 2 = 1 ∧
      ∑ j, M.wN j * M.pN j ^ 2 ≤ sharpVarBound (1 / 2) 2 ∧
      ∑ j, M.wN j * M.vN j = 0 ∧
      ∑ j, M.wN j * M.vN j ^ 2 = 4 ∧
      ∑ j, M.wN j * (M.vN j * M.pN j) = 0 ∧
      sharpRmsBound (1 / 2) 2 = 1 := by
  have h := sharpness_low_g_full_var (g := 1 / 2) (sigma := 2) (by norm_num) (by norm_num)
  refine ⟨?_, TwoRegimeMarket.en_p2_le_sharp _, h.2.1, ?_, h.2.2.2.1, ?_⟩
  · rw [h.1]; simp only [sharpVarBound]; norm_num
  · rw [h.2.2.1]; norm_num
  · rw [rms_half_sigma_at_half (by norm_num)]; norm_num

/-- Concrete non-degenerate witness at `g = 4/5`, `σ = 1`: attains `E_N[P²] = 1`,
`E_N[V] = 0`, `E_N[V²] = 1 = σ²`, `E_N[VP] = 0`, and overall `E[V²] = 1`. -/
theorem witness_full_var_g_four_fifths_sigma_one :
    let M := highGMarketFullVar (g := 4 / 5) (sigma := 1) (by norm_num) (by norm_num)
    ∑ j, M.wN j * M.pN j ^ 2 = 1 ∧
      ∑ j, M.wN j * M.pN j ^ 2 ≤ sharpVarBound (4 / 5) 1 ∧
      ∑ j, M.wN j * M.vN j = 0 ∧
      ∑ j, M.wN j * M.vN j ^ 2 = 1 ∧
      ∑ j, M.wN j * (M.vN j * M.pN j) = 0 ∧
      sharpRmsBound (4 / 5) 1 = 1 := by
  have h := sharpness_high_g_full_var (g := 4 / 5) (sigma := 1) (by norm_num) (by norm_num)
  refine ⟨?_, TwoRegimeMarket.en_p2_le_sharp _, h.2.1, ?_, h.2.2.2.1, ?_⟩
  · rw [h.1]; simp only [sharpVarBound]; norm_num
  · rw [h.2.2.1]; norm_num
  · rw [rms_one_sigma_at_four_fifths (by norm_num)]

end Result23

/-! ### Axiom audit for every main theorem -/

#print axioms Result23.hasDerivAt_tanhR
#print axioms Result23.sigmaK_bounds
#print axioms Result23.sigmaK_riccati_ode
#print axioms Result23.varN_hasDerivAt_gainL_sq
#print axioms Result23.varN_asymptotic_bounds
#print axioms Result23.varN_pos
#print axioms Result23.completing_the_square
#print axioms Result23.completing_the_square_le
#print axioms Result23.completing_the_square_eq_iff
#print axioms Result23.calibration_split_identity
#print axioms Result23.sharp_calibration_bound_vstar
#print axioms Result23.sharp_calibration_bound
#print axioms Result23.all_market_share_bound
#print axioms Result23.shiller_factor_four
#print axioms Result23.shiller_rms_factor_two
#print axioms Result23.inverted_calibration_bound
#print axioms Result23.inverted_threshold_one_sigma
#print axioms Result23.inverted_threshold_two_sigma
#print axioms Result23.excursion_bound
#print axioms Result23.rms_half_sigma_at_half
#print axioms Result23.rms_one_sigma_at_four_fifths
#print axioms Result23.hcal_of_pointwise
#print axioms Result23.TwoRegimeMarket.en_p2_le_sharp
#print axioms Result23.sharpness_low_g
#print axioms Result23.sharpness_high_g
#print axioms Result23.witness_g_half_sigma_two
#print axioms Result23.witness_g_four_fifths_sigma_one
#print axioms Result23.sharpness_low_g_full_var
#print axioms Result23.lowGMarketFullVar_pointwise_cal
#print axioms Result23.sharpness_high_g_full_var
#print axioms Result23.highGMarketFullVar_pointwise_cal
#print axioms Result23.witness_full_var_g_half_sigma_two
#print axioms Result23.witness_full_var_g_four_fifths_sigma_one
