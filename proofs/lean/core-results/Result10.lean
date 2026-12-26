/-
Result 10: Ceiling on Knowledge Earnings (Theorem wi:thm:contract)
================================================================

Self-contained Lean 4.36 / Mathlib formalization draft of the deterministic,
algebraic, analytic, and discrete-probability core of Result 10 from
*The Price of Being Right* (Chapter 10, Section 10.7; *Who wins, and what can
be seen from outside*, Section 3, Theorem 3.2 `wi:thm:contract`, equation
`wi:eq:GN`, and contrast Theorem `wi:thm:ceiling`).

NOTE ON COMPILATION STATUS:
Drafted on M5 (no local Lean installation). Awaits compilation check via M4
`lean_slot.sh` against Lean 4.36 / Mathlib.

Design rules:
- Zero `sorry`, zero `admit`, zero `native_decide`, zero `axiom`.
- No reserved tokens (`Σ`, `Π`); pure ASCII identifiers throughout.
- Uses `push Not` where negation pushing is needed.
- Every main theorem is checked with `#print axioms` at the bottom.
- Continuous-time stochastic inputs (Ito isometry, martingale property of the
  order-flow surprise `N`, conditional expectation tower property, Levy's
  characterization, independent Brownian augmentation) are explicitly isolated
  as hypotheses in the model structures and theorem statements; every
  algebraic, Cauchy-Schwarz, Pythagorean, Neyman-Pearson/bathtub, normal-tail,
  monotonicity, and quadratic-optimization step is proved in full.
-/

import Mathlib

open scoped BigOperators Topology
open Filter MeasureTheory Set

namespace Result10

/-!
## Section 1: Exact algebraic core of Theorem `wi:thm:contract` (i)

On a finite probability space `(Omega, w)` with nonnegative weights summing to
`1`, we represent the payoff `xi`, opening forecast `p0`, final pre-settlement
forecast `p1`, and order-flow surprise `N` satisfying the orthogonality
conditions produced by Steps 1-3 of the continuous-time proof:
- `h_forecast_orth`: `E[(xi - p1) * N] = 0`   (i.e. `E[xi * N] = E[p1 * N]`)
- `h_N_mean_zero`:   `E[N] = 0`               (i.e. `E[p0 * N] = 0`)
- `h_pyth_orth`:     `E[(p1 - p0) * (xi - p1)] = 0`
-/

/-- Finite probability model capturing the post-martingale hypotheses of
Result 10, Theorem `wi:thm:contract` (i). -/
structure ContractModel (Omega : Type*) [Fintype Omega] where
  w : Omega → ℝ
  xi : Omega → ℝ
  p0 : ℝ
  p1 : Omega → ℝ
  N : Omega → ℝ
  hw_nonneg : ∀ ω, 0 ≤ w ω
  hw_sum : ∑ ω, w ω = 1
  h_forecast_orth : ∑ ω, w ω * (xi ω - p1 ω) * N ω = 0
  h_N_mean_zero : ∑ ω, w ω * N ω = 0
  h_pyth_orth : ∑ ω, w ω * (p1 ω - p0) * (xi ω - p1 ω) = 0

namespace ContractModel

variable {Omega : Type*} [Fintype Omega] (m : ContractModel Omega)

/-- Expected informed gain `G = E[xi * N]`. -/
noncomputable def G : ℝ := ∑ ω, m.w ω * m.xi ω * m.N ω

/-- Expected total noise variance `S^2 = E[N^2]`. -/
noncomputable def Ssq : ℝ := ∑ ω, m.w ω * m.N ω ^ 2

/-- Root expected total noise variance `S = sqrt(E[N^2])`. -/
noncomputable def S : ℝ := Real.sqrt m.Ssq

/-- Initial mean squared miss `M0 = E[(xi - p0)^2]`. -/
noncomputable def M0 : ℝ := ∑ ω, m.w ω * (m.xi ω - m.p0) ^ 2

/-- Final pre-settlement mean squared miss `M1 = E[(xi - p1)^2]`. -/
noncomputable def M1 : ℝ := ∑ ω, m.w ω * (m.xi ω - m.p1 ω) ^ 2

/-- Price-change variance `E[(p1 - p0)^2]`. -/
noncomputable def priceVar : ℝ := ∑ ω, m.w ω * (m.p1 ω - m.p0) ^ 2

lemma Ssq_nonneg : 0 ≤ m.Ssq :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (m.hw_nonneg ω) (sq_nonneg _)

lemma S_nonneg : 0 ≤ m.S :=
  Real.sqrt_nonneg _

lemma M0_nonneg : 0 ≤ m.M0 :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (m.hw_nonneg ω) (sq_nonneg _)

lemma M1_nonneg : 0 ≤ m.M1 :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (m.hw_nonneg ω) (sq_nonneg _)

lemma priceVar_nonneg : 0 ≤ m.priceVar :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (m.hw_nonneg ω) (sq_nonneg _)

/-- Exact identity `E[xi * N] = E[p1 * N]`. -/
lemma G_eq_final_price_cov :
    m.G = ∑ ω, m.w ω * m.p1 ω * m.N ω := by
  have h : ∑ ω, m.w ω * (m.xi ω - m.p1 ω) * m.N ω =
      (∑ ω, m.w ω * m.xi ω * m.N ω) - ∑ ω, m.w ω * m.p1 ω * m.N ω := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [m.h_forecast_orth] at h
  unfold G
  linarith

/-- Equation `wi:eq:GN`: `G = E[(p1 - p0) * N]`. -/
theorem expected_profit_eq_price_change_cov :
    m.G = ∑ ω, m.w ω * (m.p1 ω - m.p0) * m.N ω := by
  rw [m.G_eq_final_price_cov]
  have h0 : ∑ ω, m.w ω * m.p0 * m.N ω = 0 := by
    have : ∑ ω, m.w ω * m.p0 * m.N ω = m.p0 * ∑ ω, m.w ω * m.N ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      ring
    rw [this, m.h_N_mean_zero, mul_zero]
  have hsub : ∑ ω, m.w ω * (m.p1 ω - m.p0) * m.N ω =
      (∑ ω, m.w ω * m.p1 ω * m.N ω) - ∑ ω, m.w ω * m.p0 * m.N ω := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  linarith

/-- Pythagorean decomposition of squared forecast errors:
`M0 = M1 + E[(p1 - p0)^2]`. -/
theorem pythagorean_error_decomp :
    m.M0 = m.M1 + m.priceVar := by
  unfold M0 M1 priceVar
  have h_expand : ∀ ω : Omega,
      m.w ω * (m.xi ω - m.p0) ^ 2 =
        m.w ω * (m.xi ω - m.p1 ω) ^ 2 +
        m.w ω * (m.p1 ω - m.p0) ^ 2 +
        2 * (m.w ω * (m.p1 ω - m.p0) * (m.xi ω - m.p1 ω)) := by
    intro ω
    ring
  simp_rw [h_expand, Finset.sum_add_distrib, ← Finset.mul_sum, m.h_pyth_orth, mul_zero, add_zero]

/-- Variance reduction identity: `E[(p1 - p0)^2] = M0 - M1`. -/
lemma priceVar_eq_M0_sub_M1 : m.priceVar = m.M0 - m.M1 := by
  linarith [m.pythagorean_error_decomp]

/-- Resolution of uncertainty cannot increase mean squared miss: `M1 ≤ M0`. -/
theorem M1_le_M0 : m.M1 ≤ m.M0 := by
  linarith [m.pythagorean_error_decomp, m.priceVar_nonneg]

lemma M0_sub_M1_nonneg : 0 ≤ m.M0 - m.M1 :=
  sub_nonneg.mpr m.M1_le_M0

end ContractModel

/-- Weighted Cauchy-Schwarz inequality on a finite probability space. -/
theorem weighted_cauchy_schwarz_abs {Omega : Type*} [Fintype Omega]
    (w a b : Omega → ℝ) (hw : ∀ ω, 0 ≤ w ω) :
    |∑ ω, w ω * a ω * b ω| ≤
      Real.sqrt (∑ ω, w ω * a ω ^ 2) * Real.sqrt (∑ ω, w ω * b ω ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => Real.sqrt (w ω) * a ω)
    (fun ω => Real.sqrt (w ω) * b ω)
  have hlhs : ∑ ω, (Real.sqrt (w ω) * a ω) * (Real.sqrt (w ω) * b ω) =
      ∑ ω, w ω * a ω * b ω := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    calc (Real.sqrt (w ω) * a ω) * (Real.sqrt (w ω) * b ω)
        = (Real.sqrt (w ω) * Real.sqrt (w ω)) * (a ω * b ω) := by ring
      _ = w ω * (a ω * b ω) := by rw [Real.mul_self_sqrt (hw ω)]
      _ = w ω * a ω * b ω := by ring
  have hrhs1 : ∑ ω, (Real.sqrt (w ω) * a ω) ^ 2 = ∑ ω, w ω * a ω ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw ω)]
  have hrhs2 : ∑ ω, (Real.sqrt (w ω) * b ω) ^ 2 = ∑ ω, w ω * b ω ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw ω)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hnonneg1 : 0 ≤ ∑ ω, w ω * a ω ^ 2 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hnonneg1] at hsqrt
  exact hsqrt

/-- **Result 10, Theorem `wi:thm:contract` (i) (two-sided form)**:
`|G| ≤ S * sqrt(M0 - M1)`. -/
theorem theorem_wi_thm_contract_part1_abs {Omega : Type*} [Fintype Omega]
    (m : ContractModel Omega) :
    |m.G| ≤ m.S * Real.sqrt (m.M0 - m.M1) := by
  rw [m.expected_profit_eq_price_change_cov]
  have hcs := weighted_cauchy_schwarz_abs m.w (fun ω => m.p1 ω - m.p0) m.N m.hw_nonneg
  calc |∑ ω, m.w ω * (m.p1 ω - m.p0) * m.N ω|
      ≤ Real.sqrt m.priceVar * m.S := hcs
    _ = m.S * Real.sqrt m.priceVar := mul_comm _ _
    _ = m.S * Real.sqrt (m.M0 - m.M1) := by rw [m.priceVar_eq_M0_sub_M1]

/-- **Result 10, Theorem `wi:thm:contract` (i)**:
`G ≤ S * sqrt(M0 - M1)`. -/
theorem theorem_wi_thm_contract_part1 {Omega : Type*} [Fintype Omega]
    (m : ContractModel Omega) :
    m.G ≤ m.S * Real.sqrt (m.M0 - m.M1) :=
  (le_abs_self m.G).trans (theorem_wi_thm_contract_part1_abs m)

/-- Multi-period discrete trading bridge (Step 2 of the proof):
if combined expected profit is `sum_t E[X_t * (xi - p_t)]`, public
predictability gives `E[X_t * (xi - p_t)] = E[(X_t - Xhat_t) * xi]`, and
the cumulative order-flow surprise is `N = sum_t (X_t - Xhat_t) + noise` with
`E[xi * noise] = 0`, then `totalProfit = E[xi * N]`, hence bounded by
`S * sqrt(M0 - M1)`. -/
theorem theorem_wi_thm_contract_part1_of_trading
    {Omega Time : Type*} [Fintype Omega] [Fintype Time]
    (m : ContractModel Omega)
    (X Xhat p : Time → Omega → ℝ)
    (noise : Omega → ℝ)
    (h_pred : ∀ t : Time,
      ∑ ω, m.w ω * X t ω * (m.xi ω - p t ω) =
        ∑ ω, m.w ω * (X t ω - Xhat t ω) * m.xi ω)
    (h_N_def : ∀ ω : Omega,
      m.N ω = (∑ t : Time, (X t ω - Xhat t ω)) + noise ω)
    (h_noise_orth : ∑ ω, m.w ω * m.xi ω * noise ω = 0) :
    (∑ t : Time, ∑ ω, m.w ω * X t ω * (m.xi ω - p t ω)) ≤
      m.S * Real.sqrt (m.M0 - m.M1) := by
  have hG : (∑ t : Time, ∑ ω, m.w ω * X t ω * (m.xi ω - p t ω)) = m.G := by
    simp_rw [h_pred]
    rw [Finset.sum_comm]
    unfold ContractModel.G
    have hsplit : ∑ ω, m.w ω * m.xi ω * m.N ω =
        (∑ ω, m.w ω * m.xi ω * ∑ t : Time, (X t ω - Xhat t ω)) +
          ∑ ω, m.w ω * m.xi ω * noise ω := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [h_N_def ω]
      ring
    rw [hsplit, h_noise_orth, add_zero]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hG]
  exact theorem_wi_thm_contract_part1 m

/-!
## Section 2: Monotonicity, zero-noise, zero-learning, and binary payoff bounds
-/

/-- The ceiling `S * sqrt(M0 - M1)` is monotone nondecreasing in noise `S`. -/
theorem ceiling_mono_in_S {S1 S2 M0 M1 : ℝ} (hS : S1 ≤ S2) :
    S1 * Real.sqrt (M0 - M1) ≤ S2 * Real.sqrt (M0 - M1) :=
  mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg _)

/-- The ceiling `S * sqrt(M0 - M1)` is antitone in final miss `M1`. -/
theorem ceiling_antimono_in_M1 {S M0 M1 M1' : ℝ} (hS : 0 ≤ S) (hM : M1 ≤ M1') :
    S * Real.sqrt (M0 - M1') ≤ S * Real.sqrt (M0 - M1) :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hS

/-- Zero noise forces nonpositive combined expected informed profit. -/
theorem ceiling_le_zero_of_S_zero {Omega : Type*} [Fintype Omega]
    (m : ContractModel Omega) (hS : m.S = 0) :
    m.G ≤ 0 := by
  have h := theorem_wi_thm_contract_part1 m
  simpa [hS] using h

/-- Zero learning (`M1 = M0`) forces nonpositive combined expected informed profit. -/
theorem ceiling_le_zero_of_M1_eq_M0 {Omega : Type*} [Fintype Omega]
    (m : ContractModel Omega) (hM : m.M1 = m.M0) :
    m.G ≤ 0 := by
  have h := theorem_wi_thm_contract_part1 m
  simpa [hM] using h

/-- For a binary payoff `xi ∈ {0, 1}` with mean `p0`, the initial mean squared
miss is exactly `p0 * (1 - p0)`. -/
theorem binary_initial_miss_eq {Omega : Type*} [Fintype Omega]
    (m : ContractModel Omega)
    (h_binary : ∀ ω, m.xi ω = 0 ∨ m.xi ω = 1)
    (h_mean : ∑ ω, m.w ω * m.xi ω = m.p0) :
    m.M0 = m.p0 * (1 - m.p0) := by
  unfold ContractModel.M0
  have hxi2 : ∀ ω, m.xi ω ^ 2 = m.xi ω := by
    intro ω
    rcases h_binary ω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hexpand : ∀ ω,
      m.w ω * (m.xi ω - m.p0) ^ 2 =
        m.w ω * m.xi ω - 2 * m.p0 * (m.w ω * m.xi ω) + m.p0 ^ 2 * m.w ω := by
    intro ω
    calc m.w ω * (m.xi ω - m.p0) ^ 2
        = m.w ω * (m.xi ω ^ 2 - 2 * m.p0 * m.xi ω + m.p0 ^ 2) := by ring
      _ = m.w ω * (m.xi ω - 2 * m.p0 * m.xi ω + m.p0 ^ 2) := by rw [hxi2 ω]
      _ = m.w ω * m.xi ω - 2 * m.p0 * (m.w ω * m.xi ω) + m.p0 ^ 2 * m.w ω := by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h_mean, m.hw_sum]
  ring

/-- `p0 * (1 - p0) ≤ 1 / 4` for all real `p0`. -/
theorem binary_initial_miss_le_quarter (p0 : ℝ) :
    p0 * (1 - p0) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (p0 - 1 / 2)]

/-- Universal binary ceiling: `G ≤ S / 2` regardless of opening price `p0`. -/
theorem theorem_wi_thm_contract_part1_binary_le_half {Omega : Type*} [Fintype Omega]
    (m : ContractModel Omega)
    (h_binary : ∀ ω, m.xi ω = 0 ∨ m.xi ω = 1)
    (h_mean : ∑ ω, m.w ω * m.xi ω = m.p0) :
    m.G ≤ m.S / 2 := by
  have h1 := theorem_wi_thm_contract_part1 m
  have hM0 : m.M0 = m.p0 * (1 - m.p0) := binary_initial_miss_eq m h_binary h_mean
  have hle : m.M0 - m.M1 ≤ 1 / 4 := by
    have := binary_initial_miss_le_quarter m.p0
    linarith [m.M1_nonneg]
  have hsqrt : Real.sqrt (m.M0 - m.M1) ≤ 1 / 2 := by
    calc Real.sqrt (m.M0 - m.M1)
        ≤ Real.sqrt (1 / 4 : ℝ) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt ((1 / 2 : ℝ) ^ 2) := by norm_num
      _ = 1 / 2 := by rw [Real.sqrt_sq (by norm_num)]
  calc m.G
      ≤ m.S * Real.sqrt (m.M0 - m.M1) := h1
    _ ≤ m.S * (1 / 2) := mul_le_mul_of_nonneg_left hsqrt m.S_nonneg
    _ = m.S / 2 := by ring

/-!
## Section 3: Bathtub / Neyman-Pearson principle and standard normal cap (ii)
-/

/-- Pointwise bathtub (Neyman-Pearson) inequality: for any `p ∈ [0, 1]` and
threshold `t`, `p * (y - t) ≤ 1_{y > t} * (y - t)`. -/
theorem bathtub_pointwise {p y t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (y - t) ≤ (if t < y then (1 : ℝ) else 0) * (y - t) := by
  split_ifs with h
  · have hy : 0 < y - t := sub_pos.mpr h
    nlinarith
  · have hy : y - t ≤ 0 := by linarith
    nlinarith

/-- General finite-space bathtub bound for `E[p1 * N]`. -/
theorem bathtub_general_le {Omega : Type*} [Fintype Omega]
    (w p1 N : Omega → ℝ) (t : ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (hp0 : ∀ ω, 0 ≤ p1 ω)
    (hp1 : ∀ ω, p1 ω ≤ 1) :
    ∑ ω, w ω * p1 ω * N ω ≤
      (∑ ω, w ω * (if t < N ω then (1 : ℝ) else 0) * N ω) +
        t * ((∑ ω, w ω * p1 ω) - ∑ ω, w ω * (if t < N ω then (1 : ℝ) else 0)) := by
  have hsum :
      ∑ ω, w ω * (p1 ω * (N ω - t)) ≤
        ∑ ω, w ω * ((if t < N ω then (1 : ℝ) else 0) * (N ω - t)) :=
    Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (bathtub_pointwise (hp0 ω) (hp1 ω)) (hw ω)
  have hlhs : ∑ ω, w ω * (p1 ω * (N ω - t)) =
      (∑ ω, w ω * p1 ω * N ω) - t * ∑ ω, w ω * p1 ω := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  have hrhs : ∑ ω, w ω * ((if t < N ω then (1 : ℝ) else 0) * (N ω - t)) =
      (∑ ω, w ω * (if t < N ω then (1 : ℝ) else 0) * N ω) -
        t * ∑ ω, w ω * (if t < N ω then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  linarith

/-- Discrete Neyman-Pearson optimality: when `E[p1] = P(N > t)`, the threshold
rule `1_{N > t}` maximizes `E[p1 * N]` over all `[0, 1]`-valued `p1`. -/
theorem bathtub_expectation {Omega : Type*} [Fintype Omega]
    (w p1 N : Omega → ℝ) (t : ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (hp0 : ∀ ω, 0 ≤ p1 ω)
    (hp1 : ∀ ω, p1 ω ≤ 1)
    (hmean : ∑ ω, w ω * p1 ω = ∑ ω, w ω * (if t < N ω then (1 : ℝ) else 0)) :
    ∑ ω, w ω * p1 ω * N ω ≤
      ∑ ω, w ω * (if t < N ω then (1 : ℝ) else 0) * N ω := by
  have h := bathtub_general_le w p1 N t hw hp0 hp1
  rw [hmean, sub_self, mul_zero, add_zero] at h
  exact h

/-- Standard normal probability density function `phi(u) = exp(-u^2/2) / sqrt(2*pi)`. -/
noncomputable def stdNormalPdf (u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))

lemma stdNormalPdf_pos (u : ℝ) : 0 < stdNormalPdf u := by
  unfold stdNormalPdf
  have hpi : 0 < 2 * Real.pi := by positivity
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpi)) (Real.exp_pos _)

lemma stdNormalPdf_nonneg (u : ℝ) : 0 ≤ stdNormalPdf u :=
  (stdNormalPdf_pos u).le

lemma stdNormalPdf_even (u : ℝ) : stdNormalPdf (-u) = stdNormalPdf u := by
  unfold stdNormalPdf
  ring_nf

lemma stdNormalPdf_zero : stdNormalPdf 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold stdNormalPdf
  simp

lemma continuous_stdNormalPdf : Continuous stdNormalPdf := by
  unfold stdNormalPdf
  fun_prop

/-- Exact antiderivative: `d/du (-phi(u)) = u * phi(u)`. -/
theorem hasDerivAt_neg_stdNormalPdf (u : ℝ) :
    HasDerivAt (fun x : ℝ => -stdNormalPdf x) (u * stdNormalPdf u) u := by
  unfold stdNormalPdf
  have hpow : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-u) u := by
    have h1 := ((hasDerivAt_pow 2 u).div_const 2).neg
    convert h1 using 1
    ring
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))
      (Real.exp (-(u ^ 2 / 2)) * (-u)) u :=
    Real.hasDerivAt_exp _ |>.comp u hpow
  have hmul : HasDerivAt
      (fun x : ℝ => -((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))))
      (-((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(u ^ 2 / 2)) * (-u)))) u :=
    (hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg
  convert hmul using 1
  ring

lemma tendsto_neg_stdNormalPdf_atTop :
    Tendsto (fun x : ℝ => -stdNormalPdf x) atTop (nhds 0) := by
  unfold stdNormalPdf
  have h1 : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
    (Filter.tendsto_pow_atTop (n := 2) (by norm_num)).atTop_div_const (by norm_num)
  have h2 : Tendsto (fun x : ℝ => -(x ^ 2 / 2)) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp h1
  have h3 : Tendsto (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h2
  have h4 : Tendsto (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      atTop (nhds ((Real.sqrt (2 * Real.pi))⁻¹ * 0)) :=
    h3.const_mul _
  simpa using h4.neg

/-- Exact standard normal tail first moment for all `z : ℝ`:
`∫ u in Ioi z, u * phi(u) = phi(z)`. -/
theorem stdNormal_tail_first_moment (z : ℝ) :
    ∫ u in Ioi z, u * stdNormalPdf u = stdNormalPdf z := by
  have h0_int : IntegrableOn (fun u : ℝ => u * stdNormalPdf u) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ => hasDerivAt_neg_stdNormalPdf x)
      (fun x hx => mul_nonneg hx.le (stdNormalPdf_nonneg x))
      tendsto_neg_stdNormalPdf_atTop
  have h0_val : ∫ u in Ioi (0 : ℝ), u * stdNormalPdf u = stdNormalPdf 0 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg'
      (a := 0)
      (fun x _ => hasDerivAt_neg_stdNormalPdf x)
      (fun x hx => mul_nonneg (le_of_lt hx) (stdNormalPdf_nonneg x))
      tendsto_neg_stdNormalPdf_atTop
    simpa using h
  by_cases hz : 0 ≤ z
  · have h := integral_Ioi_of_hasDerivAt_of_nonneg'
      (a := z)
      (fun x _ => hasDerivAt_neg_stdNormalPdf x)
      (fun x hx => mul_nonneg (hz.trans (le_of_lt hx)) (stdNormalPdf_nonneg x))
      tendsto_neg_stdNormalPdf_atTop
    simpa using h
  · push Not at hz
    have hcont : Continuous (fun u : ℝ => u * stdNormalPdf u) :=
      continuous_id.mul continuous_stdNormalPdf
    have hIoc_int : IntegrableOn (fun u : ℝ => u * stdNormalPdf u) (Ioc z 0) :=
      (hcont.intervalIntegrable z 0).1
    have hunion : Ioi z = Ioc z 0 ∪ Ioi 0 := (Ioc_union_Ioi_eq_Ioi hz.le).symm
    have hdisj : Disjoint (Ioc z 0) (Ioi 0) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge hx1.2 hx2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hIoc_int h0_int, h0_val]
    have hIoc_val : ∫ u in Ioc z 0, u * stdNormalPdf u = stdNormalPdf z - stdNormalPdf 0 := by
      rw [← intervalIntegral.integral_of_le hz.le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => -stdNormalPdf x)
        (f' := fun x : ℝ => x * stdNormalPdf x)
        (fun x _ => hasDerivAt_neg_stdNormalPdf x)
        (hcont.intervalIntegrable z 0)
      linarith
    linarith

/-- **Result 10, Theorem `wi:thm:contract` (ii) (analytic consequence of Gaussian
augmentation)**: given the Gaussian-augmented bathtub bound
`G ≤ Sbar * ∫ u in Ioi z, u * phi(u)`, we obtain `G ≤ Sbar * phi(z)`. -/
theorem theorem_wi_thm_contract_part2_of_tail
    {G Sbar z : ℝ}
    (h_gauss_bathtub : G ≤ Sbar * ∫ u in Ioi z, u * stdNormalPdf u) :
    G ≤ Sbar * stdNormalPdf z := by
  rwa [stdNormal_tail_first_moment z] at h_gauss_bathtub

/-- At even odds (`p0 = 1/2`), the fixed-noise cap `phi(0) = 1/sqrt(2*pi)` is
strictly below the general bound `sqrt(M0) = 1/2` (since `pi > 2`). -/
theorem cap_two_strictly_below_half : stdNormalPdf 0 < 1 / 2 := by
  rw [stdNormalPdf_zero]
  have hpi : (4 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hsqrt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    calc (2 : ℝ)
        = Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < Real.sqrt (2 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) hpi
  rw [one_div]
  exact inv_strictAnti₀ (by norm_num) hsqrt

/-- Exact crossing threshold between bound (i) and bound (ii) at `p0 = 1/2`:
`phi(0) < sqrt(1/4 - M1) ↔ M1 < 1/4 - 1/(2*pi)`. -/
theorem threshold_crossing_iff {M1 : ℝ} (hM1 : M1 ≤ 1 / 4) :
    stdNormalPdf 0 < Real.sqrt (1 / 4 - M1) ↔ M1 < 1 / 4 - (2 * Real.pi)⁻¹ := by
  rw [stdNormalPdf_zero]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hsub_nonneg : 0 ≤ 1 / 4 - M1 := sub_nonneg.mpr hM1
  rw [← sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt h2pi_pos.le,
    Real.sq_sqrt hsub_nonneg]
  constructor <;> intro h <;> linarith

/-!
## Section 4: Lasting-news ceiling (Theorem `wi:thm:ceiling`)
-/

/-- **Theorem `wi:thm:ceiling` (algebraic optimization step)**:
if for all `lam ≥ 0`, `0 ≤ Sigma_val - 2*a*D + lam^2 * sigZ^2 - 2*lam*profitRate`
with `a ≥ 0`, `D ≥ V`, `sigZ ≥ 0`, `profitRate ≥ 0`, then
`profitRate ≤ sigZ * sqrt(max (Sigma_val - 2*a*V) 0)`. -/
theorem lasting_news_ceiling_from_quadratic
    {sigZ profitRate Sigma_val a D V : ℝ}
    (hsig : 0 ≤ sigZ) (hprof : 0 ≤ profitRate)
    (ha : 0 ≤ a) (hDV : V ≤ D)
    (hquad : ∀ lam : ℝ, 0 ≤ lam →
      0 ≤ Sigma_val - 2 * a * D + lam ^ 2 * sigZ ^ 2 - 2 * lam * profitRate) :
    profitRate ≤ sigZ * Real.sqrt (max (Sigma_val - 2 * a * V) 0) := by
  set A : ℝ := max (Sigma_val - 2 * a * V) 0
  have hA_nonneg : 0 ≤ A := le_max_right _ _
  have hle_A : Sigma_val - 2 * a * D ≤ A := by
    calc Sigma_val - 2 * a * D
        ≤ Sigma_val - 2 * a * V := by nlinarith
      _ ≤ A := le_max_left _ _
  have hquadA : ∀ lam : ℝ, 0 ≤ lam →
      0 ≤ A + lam ^ 2 * sigZ ^ 2 - 2 * lam * profitRate := by
    intro lam hlam
    linarith [hquad lam hlam]
  by_cases hs : sigZ = 0
  · subst hs
    by_contra hlt
    push Not at hlt
    have hp_pos : 0 < profitRate := by simpa using hlt
    have hbad := hquadA ((A + 1) / (2 * profitRate)) (by positivity)
    have heq : 2 * ((A + 1) / (2 * profitRate)) * profitRate = A + 1 := by
      field_simp
    linarith
  · have hs_pos : 0 < sigZ := lt_of_le_of_ne hsig (Ne.symm hs)
    have hlam := hquadA (profitRate / sigZ ^ 2) (by positivity)
    have hsq : profitRate ^ 2 ≤ sigZ ^ 2 * A := by
      have hcalc :
          A + (profitRate / sigZ ^ 2) ^ 2 * sigZ ^ 2 - 2 * (profitRate / sigZ ^ 2) * profitRate =
            (sigZ ^ 2 * A - profitRate ^ 2) / sigZ ^ 2 := by
        field_simp
        ring
      rw [hcalc] at hlam
      have hnum : 0 ≤ sigZ ^ 2 * A - profitRate ^ 2 :=
        (div_nonneg_iff.mp hlam).resolve_right (fun h => by linarith [sq_pos_of_pos hs_pos]) |>.1
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hprof, Real.sqrt_mul (sq_nonneg sigZ), Real.sqrt_sq hsig] at hsqrt
    exact hsqrt

/-- Tightness of Theorem `wi:thm:ceiling`: when `sigZ > 0` and `A ≥ 0`, the
quadratic achieves exact zero at `lam* = sqrt(A) / sigZ`. -/
theorem lasting_news_ceiling_tightness {sigZ A : ℝ}
    (hsig : 0 < sigZ) (hA : 0 ≤ A) :
    let lamStar := Real.sqrt A / sigZ
    let cV := sigZ * Real.sqrt A
    A + lamStar ^ 2 * sigZ ^ 2 - 2 * lamStar * cV = 0 := by
  dsimp
  have h1 : (Real.sqrt A / sigZ) ^ 2 * sigZ ^ 2 = A := by
    field_simp
    rw [Real.sq_sqrt hA]
  have h2 : 2 * (Real.sqrt A / sigZ) * (sigZ * Real.sqrt A) = 2 * A := by
    field_simp
    rw [Real.sq_sqrt hA]
  linarith

/-!
## Section 5: Concrete nonvacuous witnesses instantiating the main theorems
-/

/-- The monograph's headline worked example on `Fin 4`:
`p0 = 0.50`, `M0 = 0.25`, `M1 = 0.16` (symmetric final price `0.20` or `0.80`),
`S = 1000`, `G = 300`, achieving **exact equality** `G = S * sqrt(M0 - M1)`. -/
noncomputable def workedContractWitness : ContractModel (Fin 4) where
  w := ![2 / 5, 1 / 10, 1 / 10, 2 / 5]
  xi := ![0, 1, 0, 1]
  p0 := 1 / 2
  p1 := ![1 / 5, 1 / 5, 4 / 5, 4 / 5]
  N := ![-1000, -1000, 1000, 1000]
  hw_nonneg := by
    intro ω
    fin_cases ω <;> norm_num
  hw_sum := by
    simp [Fin.sum_univ_four]
    norm_num
  h_forecast_orth := by
    simp [Fin.sum_univ_four]
    norm_num
  h_N_mean_zero := by
    simp [Fin.sum_univ_four]
  h_pyth_orth := by
    simp [Fin.sum_univ_four]
    norm_num

theorem workedWitness_G : workedContractWitness.G = 300 := by
  unfold ContractModel.G workedContractWitness
  simp [Fin.sum_univ_four]
  norm_num

theorem workedWitness_S : workedContractWitness.S = 1000 := by
  unfold ContractModel.S ContractModel.Ssq workedContractWitness
  simp [Fin.sum_univ_four]
  norm_num

theorem workedWitness_M0 : workedContractWitness.M0 = 1 / 4 := by
  unfold ContractModel.M0 workedContractWitness
  simp [Fin.sum_univ_four]
  norm_num

theorem workedWitness_M1 : workedContractWitness.M1 = 4 / 25 := by
  unfold ContractModel.M1 workedContractWitness
  simp [Fin.sum_univ_four]
  norm_num

/-- Instantiates `theorem_wi_thm_contract_part1` on `workedContractWitness` and
shows exact tightness: `G = 300 = 1000 * sqrt(0.25 - 0.16)`. -/
theorem workedWitness_achieves_ceiling :
    workedContractWitness.G ≤
      workedContractWitness.S *
        Real.sqrt (workedContractWitness.M0 - workedContractWitness.M1) ∧
    workedContractWitness.G =
      workedContractWitness.S *
        Real.sqrt (workedContractWitness.M0 - workedContractWitness.M1) := by
  refine ⟨theorem_wi_thm_contract_part1 workedContractWitness, ?_⟩
  rw [workedWitness_G, workedWitness_S, workedWitness_M0, workedWitness_M1]
  have : (1 / 4 : ℝ) - 4 / 25 = (3 / 10 : ℝ) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete witness instantiating `lasting_news_ceiling_from_quadratic`:
`sigZ = 2`, `Sigma_val = 13`, `a = 1`, `D = V = 2`, `profitRate = 6`. -/
theorem lastingNewsWitness_tight : (6 : ℝ) ≤ 2 * Real.sqrt (max (13 - 2 * 1 * 2) 0) := by
  refine lasting_news_ceiling_from_quadratic (D := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro lam _
  nlinarith [sq_nonneg (2 * lam - 3)]

/-- Concrete witness instantiating `bathtub_general_le` (with threshold `t = 0`)
on `Fin 3`. -/
theorem bathtubWitness_le :
    (∑ ω : Fin 3,
      (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) ω *
      (![0, 1 / 2, 1] : Fin 3 → ℝ) ω *
      (![-1, 0, 1] : Fin 3 → ℝ) ω) ≤
    (∑ ω : Fin 3,
      (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) ω *
      (if (0 : ℝ) < (![-1, 0, 1] : Fin 3 → ℝ) ω then (1 : ℝ) else 0) *
      (![-1, 0, 1] : Fin 3 → ℝ) ω) := by
  have h := bathtub_general_le
    (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ)
    (![0, 1 / 2, 1] : Fin 3 → ℝ)
    (![-1, 0, 1] : Fin 3 → ℝ)
    0
    (by intro ω; fin_cases ω <;> norm_num)
    (by intro ω; fin_cases ω <;> norm_num)
    (by intro ω; fin_cases ω <;> norm_num)
  simpa using h

/-!
## Section 6: Random `F_0`-measurable opening price `p0` and Ito-isometry / trading bridges

Closes the finite-space scope gaps noted in `STATEMENT_CHECK.md`:
- `RandomOpenContractModel`: allows `p0 : Omega → ℝ` (`F_0`-measurable opening price)
  with `E[p0 * N] = 0`, embedding `ContractModel` as the constant-`p0` special case.
- `theorem_wi_thm_contract_part1_of_ito_isometry`: connects `m.Ssq = S_vol ^ 2`
  (the Ito-isometry noise-volatility definition of `S`) directly to the ceiling.
- `theorem_wi_thm_contract_part1_of_trading_split`: separates the two tower-property
  cancellations `E[Xhat_t * (xi - p_t)] = 0` and `E[(X_t - Xhat_t) * p_t] = 0`.
-/

/-- Finite probability model allowing an `F_0`-measurable (random) opening price
`p0 : Omega → ℝ` satisfying `E[p0 * N] = 0`. -/
structure RandomOpenContractModel (Omega : Type*) [Fintype Omega] where
  w : Omega → ℝ
  xi : Omega → ℝ
  p0 : Omega → ℝ
  p1 : Omega → ℝ
  N : Omega → ℝ
  hw_nonneg : ∀ ω, 0 ≤ w ω
  hw_sum : ∑ ω, w ω = 1
  h_forecast_orth : ∑ ω, w ω * (xi ω - p1 ω) * N ω = 0
  h_p0_N_orth : ∑ ω, w ω * p0 ω * N ω = 0
  h_pyth_orth : ∑ ω, w ω * (p1 ω - p0 ω) * (xi ω - p1 ω) = 0

/-- Every deterministic-`p0` `ContractModel` embeds into `RandomOpenContractModel`. -/
def ContractModel.toRandomOpen {Omega : Type*} [Fintype Omega]
    (m : ContractModel Omega) : RandomOpenContractModel Omega where
  w := m.w
  xi := m.xi
  p0 := fun _ => m.p0
  p1 := m.p1
  N := m.N
  hw_nonneg := m.hw_nonneg
  hw_sum := m.hw_sum
  h_forecast_orth := m.h_forecast_orth
  h_p0_N_orth := by
    have : ∑ ω, m.w ω * m.p0 * m.N ω = m.p0 * ∑ ω, m.w ω * m.N ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      ring
    rw [this, m.h_N_mean_zero, mul_zero]
  h_pyth_orth := m.h_pyth_orth

namespace RandomOpenContractModel

variable {Omega : Type*} [Fintype Omega] (m : RandomOpenContractModel Omega)

noncomputable def G : ℝ := ∑ ω, m.w ω * m.xi ω * m.N ω

noncomputable def Ssq : ℝ := ∑ ω, m.w ω * m.N ω ^ 2

noncomputable def S : ℝ := Real.sqrt m.Ssq

noncomputable def M0 : ℝ := ∑ ω, m.w ω * (m.xi ω - m.p0 ω) ^ 2

noncomputable def M1 : ℝ := ∑ ω, m.w ω * (m.xi ω - m.p1 ω) ^ 2

noncomputable def priceVar : ℝ := ∑ ω, m.w ω * (m.p1 ω - m.p0 ω) ^ 2

/-- Equation `wi:eq:GN` for random `F_0`-measurable opening price `p0`:
`G = E[(p1 - p0) * N]`. -/
theorem expected_profit_eq_price_change_cov_random_p0 :
    m.G = ∑ ω, m.w ω * (m.p1 ω - m.p0 ω) * m.N ω := by
  have h1 : ∑ ω, m.w ω * (m.xi ω - m.p1 ω) * m.N ω =
      (∑ ω, m.w ω * m.xi ω * m.N ω) - ∑ ω, m.w ω * m.p1 ω * m.N ω := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  have hG : m.G = ∑ ω, m.w ω * m.p1 ω * m.N ω := by
    rw [m.h_forecast_orth] at h1
    unfold G
    linarith
  have hsub : ∑ ω, m.w ω * (m.p1 ω - m.p0 ω) * m.N ω =
      (∑ ω, m.w ω * m.p1 ω * m.N ω) - ∑ ω, m.w ω * m.p0 ω * m.N ω := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hG, hsub, m.h_p0_N_orth, sub_zero]

/-- Pythagorean decomposition for random `F_0`-measurable opening price `p0`:
`M0 = M1 + E[(p1 - p0)^2]`. -/
theorem pythagorean_error_decomp_random_p0 :
    m.M0 = m.M1 + m.priceVar := by
  unfold M0 M1 priceVar
  have h_expand : ∀ ω : Omega,
      m.w ω * (m.xi ω - m.p0 ω) ^ 2 =
        m.w ω * (m.xi ω - m.p1 ω) ^ 2 +
        m.w ω * (m.p1 ω - m.p0 ω) ^ 2 +
        2 * (m.w ω * (m.p1 ω - m.p0 ω) * (m.xi ω - m.p1 ω)) := by
    intro ω
    ring
  simp_rw [h_expand, Finset.sum_add_distrib, ← Finset.mul_sum, m.h_pyth_orth, mul_zero, add_zero]

lemma priceVar_eq_M0_sub_M1 : m.priceVar = m.M0 - m.M1 := by
  linarith [m.pythagorean_error_decomp_random_p0]

end RandomOpenContractModel

/-- **Result 10, Theorem `wi:thm:contract` (i) with random `F_0`-measurable `p0`**:
`|G| ≤ S * sqrt(M0 - M1)`. -/
theorem theorem_wi_thm_contract_part1_random_p0_abs {Omega : Type*} [Fintype Omega]
    (m : RandomOpenContractModel Omega) :
    |m.G| ≤ m.S * Real.sqrt (m.M0 - m.M1) := by
  rw [m.expected_profit_eq_price_change_cov_random_p0]
  have hcs := weighted_cauchy_schwarz_abs m.w (fun ω => m.p1 ω - m.p0 ω) m.N m.hw_nonneg
  calc |∑ ω, m.w ω * (m.p1 ω - m.p0 ω) * m.N ω|
      ≤ Real.sqrt m.priceVar * m.S := hcs
    _ = m.S * Real.sqrt m.priceVar := mul_comm _ _
    _ = m.S * Real.sqrt (m.M0 - m.M1) := by rw [m.priceVar_eq_M0_sub_M1]

/-- **Result 10, Theorem `wi:thm:contract` (i) with random `F_0`-measurable `p0`**:
`G ≤ S * sqrt(M0 - M1)`. -/
theorem theorem_wi_thm_contract_part1_random_p0 {Omega : Type*} [Fintype Omega]
    (m : RandomOpenContractModel Omega) :
    m.G ≤ m.S * Real.sqrt (m.M0 - m.M1) :=
  (le_abs_self m.G).trans (theorem_wi_thm_contract_part1_random_p0_abs m)

/-- Noise-volatility / Ito-isometry bridge: if `E[N^2] = S_vol^2` with `S_vol ≥ 0`,
then `G ≤ S_vol * sqrt(M0 - M1)`. -/
theorem theorem_wi_thm_contract_part1_of_ito_isometry {Omega : Type*} [Fintype Omega]
    (m : ContractModel Omega) {S_vol : ℝ}
    (hS_vol : 0 ≤ S_vol)
    (h_ito : m.Ssq = S_vol ^ 2) :
    m.G ≤ S_vol * Real.sqrt (m.M0 - m.M1) := by
  have hS : m.S = S_vol := by
    unfold ContractModel.S
    rw [h_ito, Real.sqrt_sq hS_vol]
  simpa [hS] using theorem_wi_thm_contract_part1 m

/-- Multi-period trading bridge with the two tower-property cancellations separated:
`E[Xhat_t * (xi - p_t)] = 0` and `E[(X_t - Xhat_t) * p_t] = 0`. -/
theorem theorem_wi_thm_contract_part1_of_trading_split
    {Omega Time : Type*} [Fintype Omega] [Fintype Time]
    (m : ContractModel Omega)
    (X Xhat p : Time → Omega → ℝ)
    (noise : Omega → ℝ)
    (h_Xhat_orth : ∀ t : Time, ∑ ω, m.w ω * Xhat t ω * (m.xi ω - p t ω) = 0)
    (h_X_price_orth : ∀ t : Time, ∑ ω, m.w ω * (X t ω - Xhat t ω) * p t ω = 0)
    (h_N_def : ∀ ω : Omega,
      m.N ω = (∑ t : Time, (X t ω - Xhat t ω)) + noise ω)
    (h_noise_orth : ∑ ω, m.w ω * m.xi ω * noise ω = 0) :
    (∑ t : Time, ∑ ω, m.w ω * X t ω * (m.xi ω - p t ω)) ≤
      m.S * Real.sqrt (m.M0 - m.M1) := by
  refine theorem_wi_thm_contract_part1_of_trading m X Xhat p noise ?_ h_N_def h_noise_orth
  intro t
  have h1 : ∑ ω, m.w ω * X t ω * (m.xi ω - p t ω) =
      (∑ ω, m.w ω * (X t ω - Xhat t ω) * (m.xi ω - p t ω)) +
        ∑ ω, m.w ω * Xhat t ω * (m.xi ω - p t ω) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  have h2 : ∑ ω, m.w ω * (X t ω - Xhat t ω) * (m.xi ω - p t ω) =
      (∑ ω, m.w ω * (X t ω - Xhat t ω) * m.xi ω) -
        ∑ ω, m.w ω * (X t ω - Xhat t ω) * p t ω := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  linarith [h_Xhat_orth t, h_X_price_orth t]

/-!
## Section 7: Strengthened Part (ii) — continuous & discrete Gaussian bathtub bounds
and numerical bounds on `phi(0)`

Directly connects `bathtub_pointwise`, `bathtub_expectation`,
`stdNormal_tail_first_moment`, and `theorem_wi_thm_contract_part2_of_tail`.
-/

/-- The standard normal PDF `phi` is integrable on `ℝ`. -/
lemma integrable_stdNormalPdf : Integrable stdNormalPdf volume := by
  have h : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have heq : stdNormalPdf =
      fun u : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    funext u
    unfold stdNormalPdf
    congr 2
    ring
  rw [heq]
  exact h.const_mul _

/-- `u * phi(u)` is integrable on `ℝ` (proved by reflecting the `Ioi 0` integral). -/
lemma integrable_mul_stdNormalPdf :
    Integrable (fun u : ℝ => u * stdNormalPdf u) volume := by
  have hIoi : IntegrableOn (fun u : ℝ => u * stdNormalPdf u) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ => hasDerivAt_neg_stdNormalPdf x)
      (fun x hx => mul_nonneg hx.le (stdNormalPdf_nonneg x))
      tendsto_neg_stdNormalPdf_atTop
  have hind_Ioi : Integrable ((Ioi (0 : ℝ)).indicator (fun u : ℝ => u * stdNormalPdf u)) volume :=
    hIoi.integrable_indicator measurableSet_Ioi
  have hind_Iio :
      Integrable (fun u : ℝ => (Ioi (0 : ℝ)).indicator (fun v : ℝ => v * stdNormalPdf v) (-u))
        volume :=
    hind_Ioi.comp_neg
  have hsub :
      Integrable
        (fun u : ℝ =>
          (Ioi (0 : ℝ)).indicator (fun v : ℝ => v * stdNormalPdf v) u -
            (Ioi (0 : ℝ)).indicator (fun v : ℝ => v * stdNormalPdf v) (-u))
        volume :=
    hind_Ioi.sub hind_Iio
  have heq :
      (fun u : ℝ =>
        (Ioi (0 : ℝ)).indicator (fun v : ℝ => v * stdNormalPdf v) u -
          (Ioi (0 : ℝ)).indicator (fun v : ℝ => v * stdNormalPdf v) (-u)) =
      fun u : ℝ => u * stdNormalPdf u := by
    funext u
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · have h1 : u ∉ Ioi (0 : ℝ) := not_lt_of_ge hneg.le
      have h2 : -u ∈ Ioi (0 : ℝ) := by simp [hneg]
      simp [Set.indicator, h1, h2, stdNormalPdf_even]
    · simp [Set.indicator]
    · have h1 : u ∈ Ioi (0 : ℝ) := hpos
      have h2 : -u ∉ Ioi (0 : ℝ) := by simp [hpos.le]
      simp [Set.indicator, h1, h2]
  rwa [heq] at hsub

lemma integrable_sub_mul_stdNormalPdf (z : ℝ) :
    Integrable (fun u : ℝ => (u - z) * stdNormalPdf u) volume := by
  have h : (fun u : ℝ => (u - z) * stdNormalPdf u) =
      fun u : ℝ => u * stdNormalPdf u - z * stdNormalPdf u := by
    funext u; ring
  rw [h]
  exact integrable_mul_stdNormalPdf.sub (integrable_stdNormalPdf.const_mul z)

/-- **Continuous standard normal Neyman-Pearson / bathtub inequality**:
for any `[0, 1]`-valued measurable `p : ℝ → ℝ` with `E[p(U)] = P(U > z)` under
`U ~ N(0, 1)`, the upper-tail indicator `1_{u > z}` maximizes `E[p(U) * U]`. -/
theorem stdNormal_bathtub_expectation
    (p : ℝ → ℝ) (z : ℝ)
    (hp_meas : AEStronglyMeasurable p volume)
    (hp0 : ∀ u, 0 ≤ p u)
    (hp1 : ∀ u, p u ≤ 1)
    (hmean : ∫ u : ℝ, p u * stdNormalPdf u = ∫ u in Ioi z, stdNormalPdf u) :
    ∫ u : ℝ, p u * u * stdNormalPdf u ≤ ∫ u in Ioi z, u * stdNormalPdf u := by
  have hphi_int : Integrable stdNormalPdf volume := integrable_stdNormalPdf
  have huphi_int : Integrable (fun u : ℝ => u * stdNormalPdf u) volume := integrable_mul_stdNormalPdf
  have hp_phi_int : Integrable (fun u : ℝ => p u * stdNormalPdf u) volume := by
    refine hphi_int.mono' (hp_meas.mul hphi_int.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp0 u) (stdNormalPdf_nonneg u))]
    exact mul_le_of_le_one_left (stdNormalPdf_nonneg u) (hp1 u)
  have hp_uphi_int : Integrable (fun u : ℝ => p u * u * stdNormalPdf u) volume := by
    refine huphi_int.norm.mono'
      ((hp_meas.mul continuous_id.aestronglyMeasurable).mul hphi_int.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [mul_assoc, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp0 u)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hp1 u)
  have hp_sub_int : Integrable (fun u : ℝ => p u * (u - z) * stdNormalPdf u) volume := by
    have heq : (fun u : ℝ => p u * (u - z) * stdNormalPdf u) =
        fun u : ℝ => p u * u * stdNormalPdf u - z * (p u * stdNormalPdf u) := by
      funext u; ring
    rw [heq]
    exact hp_uphi_int.sub (hp_phi_int.const_mul z)
  have hind_sub_int :
      Integrable ((Ioi z).indicator (fun u : ℝ => (u - z) * stdNormalPdf u)) volume :=
    (integrable_sub_mul_stdNormalPdf z).integrableOn.integrable_indicator measurableSet_Ioi
  have hpt : ∀ u : ℝ,
      p u * (u - z) * stdNormalPdf u ≤
        (Ioi z).indicator (fun v : ℝ => (v - z) * stdNormalPdf v) u := by
    intro u
    have hbat := bathtub_pointwise (p := p u) (y := u) (t := z) (hp0 u) (hp1 u)
    have hmul := mul_le_mul_of_nonneg_right hbat (stdNormalPdf_nonneg u)
    by_cases hu : z < u
    · simpa [Set.indicator, hu] using hmul
    · simpa [Set.indicator, hu] using hmul
  have hmono :
      ∫ u : ℝ, p u * (u - z) * stdNormalPdf u ≤
        ∫ u : ℝ, (Ioi z).indicator (fun v : ℝ => (v - z) * stdNormalPdf v) u :=
    integral_mono hp_sub_int hind_sub_int hpt
  have hlhs :
      ∫ u : ℝ, p u * (u - z) * stdNormalPdf u =
        (∫ u : ℝ, p u * u * stdNormalPdf u) - z * ∫ u : ℝ, p u * stdNormalPdf u := by
    have heq : (fun u : ℝ => p u * (u - z) * stdNormalPdf u) =
        fun u : ℝ => p u * u * stdNormalPdf u - z * (p u * stdNormalPdf u) := by
      funext u; ring
    rw [heq, integral_sub hp_uphi_int (hp_phi_int.const_mul z), integral_const_mul]
  have hrhs :
      ∫ u : ℝ, (Ioi z).indicator (fun v : ℝ => (v - z) * stdNormalPdf v) u =
        (∫ u in Ioi z, u * stdNormalPdf u) - z * ∫ u in Ioi z, stdNormalPdf u := by
    rw [integral_indicator measurableSet_Ioi]
    have heq : (fun v : ℝ => (v - z) * stdNormalPdf v) =
        fun v : ℝ => v * stdNormalPdf v - z * stdNormalPdf v := by
      funext v; ring
    rw [heq, integral_sub huphi_int.integrableOn (hphi_int.integrableOn.const_mul z),
      integral_const_mul]
  rw [hmean] at hlhs
  linarith

/-- Closed-form standard normal bathtub cap:
`∫ u, p(u) * u * phi(u) du ≤ phi(z)` whenever `0 ≤ p ≤ 1` and `E[p(U)] = P(U > z)`. -/
theorem stdNormal_bathtub_le_pdf
    (p : ℝ → ℝ) (z : ℝ)
    (hp_meas : AEStronglyMeasurable p volume)
    (hp0 : ∀ u, 0 ≤ p u)
    (hp1 : ∀ u, p u ≤ 1)
    (hmean : ∫ u : ℝ, p u * stdNormalPdf u = ∫ u in Ioi z, stdNormalPdf u) :
    ∫ u : ℝ, p u * u * stdNormalPdf u ≤ stdNormalPdf z := by
  calc ∫ u : ℝ, p u * u * stdNormalPdf u
      ≤ ∫ u in Ioi z, u * stdNormalPdf u :=
        stdNormal_bathtub_expectation p z hp_meas hp0 hp1 hmean
    _ = stdNormalPdf z := stdNormal_tail_first_moment z

/-- **Result 10, Theorem `wi:thm:contract` (ii) via continuous Gaussian bathtub**:
if `G ≤ Sbar * ∫ u, p(u) * u * phi(u) du` with `Sbar ≥ 0`, `0 ≤ p ≤ 1`, and
`E[p(U)] = P(U > z)`, then `stdNormal_bathtub_expectation` and
`theorem_wi_thm_contract_part2_of_tail` yield `G ≤ Sbar * phi(z)`. -/
theorem theorem_wi_thm_contract_part2_of_gaussian_bathtub
    {G Sbar z : ℝ} (p : ℝ → ℝ)
    (hSbar : 0 ≤ Sbar)
    (hp_meas : AEStronglyMeasurable p volume)
    (hp0 : ∀ u, 0 ≤ p u)
    (hp1 : ∀ u, p u ≤ 1)
    (hmean : ∫ u : ℝ, p u * stdNormalPdf u = ∫ u in Ioi z, stdNormalPdf u)
    (h_gauss_cov : G ≤ Sbar * ∫ u : ℝ, p u * u * stdNormalPdf u) :
    G ≤ Sbar * stdNormalPdf z := by
  have hbat : ∫ u : ℝ, p u * u * stdNormalPdf u ≤ ∫ u in Ioi z, u * stdNormalPdf u :=
    stdNormal_bathtub_expectation p z hp_meas hp0 hp1 hmean
  exact theorem_wi_thm_contract_part2_of_tail
    (h_gauss_cov.trans (mul_le_mul_of_nonneg_left hbat hSbar))

/-- **Result 10, Theorem `wi:thm:contract` (ii) via discrete `bathtub_expectation`**:
connects `ContractModel.G`, `ContractModel.G_eq_final_price_cov`,
`bathtub_expectation`, and `theorem_wi_thm_contract_part2_of_tail` directly. -/
theorem theorem_wi_thm_contract_part2_of_discrete_bathtub
    {Omega : Type*} [Fintype Omega]
    (m : ContractModel Omega) (t Sbar z : ℝ)
    (hp0 : ∀ ω, 0 ≤ m.p1 ω)
    (hp1 : ∀ ω, m.p1 ω ≤ 1)
    (hmean : ∑ ω, m.w ω * m.p1 ω = ∑ ω, m.w ω * (if t < m.N ω then (1 : ℝ) else 0))
    (h_tail_le :
      (∑ ω, m.w ω * (if t < m.N ω then (1 : ℝ) else 0) * m.N ω) ≤
        Sbar * ∫ u in Ioi z, u * stdNormalPdf u) :
    m.G ≤ Sbar * stdNormalPdf z := by
  have hbat :
      m.G ≤ ∑ ω, m.w ω * (if t < m.N ω then (1 : ℝ) else 0) * m.N ω := by
    rw [m.G_eq_final_price_cov]
    exact bathtub_expectation m.w m.p1 m.N t m.hw_nonneg hp0 hp1 hmean
  exact theorem_wi_thm_contract_part2_of_tail (hbat.trans h_tail_le)

/-- Certified numerical enclosure for the monograph's even-odds constant
`phi(0) = 1 / sqrt(2 * pi) ≈ 0.39894`: `0.398 < phi(0) < 0.399`. -/
theorem stdNormalPdf_zero_bounds :
    (398 / 1000 : ℝ) < stdNormalPdf 0 ∧ stdNormalPdf 0 < (399 / 1000 : ℝ) := by
  rw [stdNormalPdf_zero]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr h2pi_pos
  constructor
  · have hlt_sq : (2 * Real.pi) < (1000 / 398 : ℝ) ^ 2 := by nlinarith
    have hlt : Real.sqrt (2 * Real.pi) < 1000 / 398 := by
      calc Real.sqrt (2 * Real.pi)
          < Real.sqrt ((1000 / 398 : ℝ) ^ 2) := Real.sqrt_lt_sqrt h2pi_pos.le hlt_sq
        _ = 1000 / 398 := Real.sqrt_sq (by norm_num)
    calc (398 / 1000 : ℝ)
        = (1000 / 398 : ℝ)⁻¹ := by norm_num
      _ < (Real.sqrt (2 * Real.pi))⁻¹ := inv_strictAnti₀ hsqrt_pos hlt
  · have hgt_sq : (1000 / 399 : ℝ) ^ 2 < 2 * Real.pi := by nlinarith
    have hgt : 1000 / 399 < Real.sqrt (2 * Real.pi) := by
      calc (1000 / 399 : ℝ)
          = Real.sqrt ((1000 / 399 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (2 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) hgt_sq
    calc (Real.sqrt (2 * Real.pi))⁻¹
        < (1000 / 399 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1000 / 399) hgt
      _ = 399 / 1000 := by norm_num

/-!
## Section 8: Additional concrete witnesses instantiating exact theorems
-/

/-- Concrete witness directly instantiating `bathtub_expectation` (with nonzero
threshold `t = -1/2`, interior `p1 = ![1/4, 7/8, 1]`, and exact mean constraint
`E[p1] = P(N > -1/2) = 3/4`), showing strict gain `3/16 < 1/4`. -/
theorem bathtubExpectationWitness_le :
    (∑ ω : Fin 3,
      (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) ω *
      (![1 / 4, 7 / 8, 1] : Fin 3 → ℝ) ω *
      (![-1, 0, 1] : Fin 3 → ℝ) ω) ≤
    (∑ ω : Fin 3,
      (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) ω *
      (if (-1 / 2 : ℝ) < (![-1, 0, 1] : Fin 3 → ℝ) ω then (1 : ℝ) else 0) *
      (![-1, 0, 1] : Fin 3 → ℝ) ω) := by
  exact bathtub_expectation
    (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ)
    (![1 / 4, 7 / 8, 1] : Fin 3 → ℝ)
    (![-1, 0, 1] : Fin 3 → ℝ)
    (-1 / 2)
    (by intro ω; fin_cases ω <;> norm_num)
    (by intro ω; fin_cases ω <;> norm_num)
    (by intro ω; fin_cases ω <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

/-- Concrete witness instantiating `theorem_wi_thm_contract_part2_of_discrete_bathtub`
on `workedContractWitness` (`t = 0`, `Sbar = 1300`, `z = 0`). -/
theorem part2DiscreteWitness_le :
    workedContractWitness.G ≤ (1300 : ℝ) * stdNormalPdf 0 := by
  refine theorem_wi_thm_contract_part2_of_discrete_bathtub
    workedContractWitness 0 1300 0
    (by intro ω; simp only [workedContractWitness]; fin_cases ω <;> norm_num)
    (by intro ω; simp only [workedContractWitness]; fin_cases ω <;> norm_num)
    (by simp [workedContractWitness, Fin.sum_univ_four]; norm_num)
    ?_
  rw [stdNormal_tail_first_moment 0]
  have hlo : (398 / 1000 : ℝ) < stdNormalPdf 0 := stdNormalPdf_zero_bounds.1
  have hsum : (∑ ω : Fin 4,
      workedContractWitness.w ω *
        (if (0 : ℝ) < workedContractWitness.N ω then (1 : ℝ) else 0) *
        workedContractWitness.N ω) = 500 := by
    simp [workedContractWitness, Fin.sum_univ_four]
    norm_num
  rw [hsum]
  linarith

/-- Concrete tight witness instantiating `theorem_wi_thm_contract_part2_of_gaussian_bathtub`
at `z = 0`, `Sbar = 1000` with the optimal threshold rule `p = 1_{Ioi 0}`. -/
theorem part2GaussianWitness_tight :
    let p : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ))
    (1000 : ℝ) * (∫ u : ℝ, p u * u * stdNormalPdf u) ≤ (1000 : ℝ) * stdNormalPdf 0 ∧
    (1000 : ℝ) * (∫ u : ℝ, p u * u * stdNormalPdf u) = (1000 : ℝ) * stdNormalPdf 0 := by
  dsimp
  have hp_eq : (fun u : ℝ => (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) u * stdNormalPdf u) =
      (Ioi (0 : ℝ)).indicator stdNormalPdf := by
    funext u
    by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [Set.indicator, hu]
  have hup_eq :
      (fun u : ℝ => (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) u * u * stdNormalPdf u) =
        (Ioi (0 : ℝ)).indicator (fun u : ℝ => u * stdNormalPdf u) := by
    funext u
    by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [Set.indicator, hu]
  constructor
  · refine theorem_wi_thm_contract_part2_of_gaussian_bathtub
      (p := (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)))
      (by norm_num)
      (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
      (fun u => Set.indicator_nonneg (fun _ _ => zero_le_one) u)
      (fun u => by by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [Set.indicator, hu])
      (by rw [hp_eq, integral_indicator measurableSet_Ioi])
      le_rfl
  · rw [hup_eq, integral_indicator measurableSet_Ioi, stdNormal_tail_first_moment 0]

/-- Non-constant `p0` witness with positive final miss `M1 = 1/64 > 0`
instantiating `theorem_wi_thm_contract_part1_random_p0` with exact equality
`G = 1/4 = 1 * sqrt(5/64 - 1/64)`. -/
noncomputable def randomOpenContractWitness : RandomOpenContractModel (Fin 4) where
  w := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
  xi := ![1 / 8, 5 / 8, 3 / 8, 7 / 8]
  p0 := ![1 / 4, 1 / 4, 3 / 4, 3 / 4]
  p1 := ![0, 1 / 2, 1 / 2, 1]
  N := ![-1, 1, -1, 1]
  hw_nonneg := by intro ω; fin_cases ω <;> norm_num
  hw_sum := by simp [Fin.sum_univ_four]; norm_num
  h_forecast_orth := by simp [Fin.sum_univ_four]; norm_num
  h_p0_N_orth := by simp [Fin.sum_univ_four]
  h_pyth_orth := by simp [Fin.sum_univ_four]; norm_num

theorem randomOpenWitness_achieves_ceiling :
    randomOpenContractWitness.p0 0 ≠ randomOpenContractWitness.p0 2 ∧
    randomOpenContractWitness.G ≤
      randomOpenContractWitness.S *
        Real.sqrt (randomOpenContractWitness.M0 - randomOpenContractWitness.M1) ∧
    randomOpenContractWitness.G =
      randomOpenContractWitness.S *
        Real.sqrt (randomOpenContractWitness.M0 - randomOpenContractWitness.M1) := by
  refine ⟨by simp [randomOpenContractWitness]; norm_num,
    theorem_wi_thm_contract_part1_random_p0 randomOpenContractWitness, ?_⟩
  have hG : randomOpenContractWitness.G = 1 / 4 := by
    unfold RandomOpenContractModel.G randomOpenContractWitness
    simp [Fin.sum_univ_four]; norm_num
  have hS : randomOpenContractWitness.S = 1 := by
    unfold RandomOpenContractModel.S RandomOpenContractModel.Ssq randomOpenContractWitness
    simp [Fin.sum_univ_four]; norm_num
  have hM0 : randomOpenContractWitness.M0 = 5 / 64 := by
    unfold RandomOpenContractModel.M0 randomOpenContractWitness
    simp [Fin.sum_univ_four]; norm_num
  have hM1 : randomOpenContractWitness.M1 = 1 / 64 := by
    unfold RandomOpenContractModel.M1 randomOpenContractWitness
    simp [Fin.sum_univ_four]; norm_num
  rw [hG, hS, hM0, hM1]
  have : (5 / 64 : ℝ) - 1 / 64 = (1 / 4 : ℝ) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete witness instantiating `theorem_wi_thm_contract_part1_of_trading_split`. -/
theorem tradingSplitWitness_le :
    (∑ _t : Fin 1, ∑ ω : Fin 4,
      workedContractWitness.w ω *
        (workedContractWitness.N ω + 1) *
        (workedContractWitness.xi ω - workedContractWitness.p0)) ≤
      workedContractWitness.S *
        Real.sqrt (workedContractWitness.M0 - workedContractWitness.M1) := by
  refine theorem_wi_thm_contract_part1_of_trading_split
    (Time := Fin 1)
    workedContractWitness
    (fun _ ω => workedContractWitness.N ω + 1)
    (fun _ _ => 1)
    (fun _ _ => workedContractWitness.p0)
    (fun _ => 0)
    (by intro _; simp [workedContractWitness, Fin.sum_univ_four]; norm_num)
    (by intro _; simp [workedContractWitness, Fin.sum_univ_four])
    (by intro ω; simp)
    (by simp)

/-- Concrete witness instantiating `theorem_wi_thm_contract_part1_of_ito_isometry`. -/
theorem itoIsometryWitness_le :
    workedContractWitness.G ≤
      (1000 : ℝ) * Real.sqrt (workedContractWitness.M0 - workedContractWitness.M1) := by
  refine theorem_wi_thm_contract_part1_of_ito_isometry
    workedContractWitness (S_vol := 1000) (by norm_num) ?_
  unfold ContractModel.Ssq workedContractWitness
  simp [Fin.sum_univ_four]
  norm_num

end Result10

/-!
## Axiom audit for every main theorem (original + upgraded)
-/

#print axioms Result10.ContractModel.expected_profit_eq_price_change_cov
#print axioms Result10.ContractModel.pythagorean_error_decomp
#print axioms Result10.ContractModel.M1_le_M0
#print axioms Result10.weighted_cauchy_schwarz_abs
#print axioms Result10.theorem_wi_thm_contract_part1_abs
#print axioms Result10.theorem_wi_thm_contract_part1
#print axioms Result10.theorem_wi_thm_contract_part1_of_trading
#print axioms Result10.ceiling_mono_in_S
#print axioms Result10.ceiling_antimono_in_M1
#print axioms Result10.ceiling_le_zero_of_S_zero
#print axioms Result10.ceiling_le_zero_of_M1_eq_M0
#print axioms Result10.binary_initial_miss_eq
#print axioms Result10.binary_initial_miss_le_quarter
#print axioms Result10.theorem_wi_thm_contract_part1_binary_le_half
#print axioms Result10.bathtub_pointwise
#print axioms Result10.bathtub_general_le
#print axioms Result10.bathtub_expectation
#print axioms Result10.hasDerivAt_neg_stdNormalPdf
#print axioms Result10.stdNormal_tail_first_moment
#print axioms Result10.theorem_wi_thm_contract_part2_of_tail
#print axioms Result10.cap_two_strictly_below_half
#print axioms Result10.threshold_crossing_iff
#print axioms Result10.lasting_news_ceiling_from_quadratic
#print axioms Result10.lasting_news_ceiling_tightness
#print axioms Result10.workedWitness_achieves_ceiling
#print axioms Result10.lastingNewsWitness_tight
#print axioms Result10.bathtubWitness_le
#print axioms Result10.ContractModel.toRandomOpen
#print axioms Result10.RandomOpenContractModel.expected_profit_eq_price_change_cov_random_p0
#print axioms Result10.RandomOpenContractModel.pythagorean_error_decomp_random_p0
#print axioms Result10.theorem_wi_thm_contract_part1_random_p0_abs
#print axioms Result10.theorem_wi_thm_contract_part1_random_p0
#print axioms Result10.theorem_wi_thm_contract_part1_of_ito_isometry
#print axioms Result10.theorem_wi_thm_contract_part1_of_trading_split
#print axioms Result10.integrable_stdNormalPdf
#print axioms Result10.integrable_mul_stdNormalPdf
#print axioms Result10.integrable_sub_mul_stdNormalPdf
#print axioms Result10.stdNormal_bathtub_expectation
#print axioms Result10.stdNormal_bathtub_le_pdf
#print axioms Result10.theorem_wi_thm_contract_part2_of_gaussian_bathtub
#print axioms Result10.theorem_wi_thm_contract_part2_of_discrete_bathtub
#print axioms Result10.stdNormalPdf_zero_bounds
#print axioms Result10.bathtubExpectationWitness_le
#print axioms Result10.part2DiscreteWitness_le
#print axioms Result10.part2GaussianWitness_tight
#print axioms Result10.randomOpenWitness_achieves_ceiling
#print axioms Result10.tradingSplitWitness_le
#print axioms Result10.itoIsometryWitness_le
