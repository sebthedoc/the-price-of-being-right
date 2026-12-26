import Mathlib

/-!
# Result 19: Proof Has a Least Wait, and Some Wrong Prices It Never Reaches

Draft Lean 4.36 / Mathlib formalization of the deterministic, algebraic, variational,
and information-theoretic core of Result 19 from *The Price of Being Right*
(Chapter 3, `lw:lem:delta`, `lw:thm:wait`, `ww:thm:kind`, `ww:cor:kind`).

**Status:** Upgraded draft prepared on M5 (Lean is not installed locally here).
Awaits compilation and verification via M4 `lean_slot.sh`.

## What is proved here
1. Gordon's growth formula `δ = d * (1 - 1 / M)`, equilibrium identity, strict
   saturation `0 < δ < d`, strict monotonicity in `M`, and special cases `M = 2, 1000`.
2. Minimum wait `T = (z * s / δ)^2`, strict floor `T > (z * s / d)^2`, exact
   excess factor `(M / (M - 1))^2`, and power-threshold equivalence for any
   strictly monotone CDF `Φ` with `Φ 0 = 1/2`.
3. Coupled-SDE drift cancellation (`dy`, `dp`) under the rival "right now" drift
   shift `m_t + (c * σ / s) * δ`, Girsanov log-likelihood algebraic identity, strict
   antitonicity in cumulative log-payout growth `y_T - y_0`, and Neyman-Pearson
   threshold standardization.
4. Multi-asset joint-hypothesis barrier (`ww:thm:kind`) for an arbitrary symmetric
   positive-definite precision form `PrecisionForm N`: exact Pythagorean completion
   of the square, global optimality & standalone uniqueness (`optimalShift_unique`) of `e*`,
   orthogonality FOC `1ᵀ K⁻¹ (δ - e* 1) = 0`, vanishing evidence `J = 0` when all `δ_i = δ₀`
   (giving power `≤ α`), and strictly positive evidence when `δ` is nonconstant.
5. Equicorrelated Corollary `ww:cor:kind`(b): explicit covariance matrix `equicorrCov`
   and Sherman-Morrison inverse matrix `equicorrInv` with `K * K⁻¹ = I`, `K⁻¹ * K = I`,
   and bilinear-form bridge `equicorrB_eq_dot_inv`; positive definiteness proved via
   Cauchy-Schwarz; closed-form `e* = δ₀ * m / N`, exact
   `J = δ₀^2 * m * (N - m) / (N * s^2 * (1 - c))`, exact wait formula
   `(z * s / δ₀)^2 * (1 - c) * (1 / m + 1 / (N - m))`, `m ↔ N - m` symmetry, and
   `m = N` impossibility.
6. Concrete nonvacuous numerical witnesses matching `check_result19.py`, including
   both `J` (`witness_equicorr_20`) and `z^2 / J` wait-time checks (`witness_equicorr_20_waits`).

## External stochastic inputs (not formalized in this file)
- Existence/uniqueness of the coupled SDEs (`lw:eq:y`, `lw:eq:p`),
- Girsanov's theorem for constant drift shift on Brownian motion `B`,
- Neyman-Pearson optimality lemma & optional-stopping reduction,
- Gaussian CDF properties of `Φ` (`Φ(z_α) = 1 - α`, `Φ(-z_α) = α`, `Φ(0) = 1/2`).
See `PROOF_MAP.md` for the exact boundary and Mathlib mapping.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace Result19

/-! ## Section 1: Gordon's Formula and Growth Saturation (`lw:lem:delta`) -/

/-- Required extra annual payout growth `δ = d * (1 - 1 / M)` for price multiple `M`. -/
def gordonDelta (d M : ℝ) : ℝ := d * (1 - 1 / M)

/-- Gordon equilibrium: at extra growth `δ = d * (1 - 1 / M)`, the justified
price-to-payout ratio `1 / (d - δ)` equals `M / d`. -/
theorem gordon_equilibrium {d M : ℝ} (hd : 0 < d) (hM : 1 < M) :
    1 / (d - gordonDelta d M) = M / d := by
  have hM0 : M ≠ 0 := by linarith
  have hd0 : d ≠ 0 := by linarith
  unfold gordonDelta
  field_simp [hM0, hd0]
  ring

/-- For `d > 0` and `M > 1`, the required extra growth is strictly positive. -/
theorem gordon_delta_pos {d M : ℝ} (hd : 0 < d) (hM : 1 < M) :
    0 < gordonDelta d M := by
  unfold gordonDelta
  have h1 : 1 / M < 1 := by
    rw [div_lt_one (by linarith : (0 : ℝ) < M)]
    exact hM
  nlinarith

/-- For `d > 0` and any finite `M > 1`, the required extra growth stays strictly below `d`. -/
theorem gordon_delta_lt_yield {d M : ℝ} (hd : 0 < d) (hM : 1 < M) :
    gordonDelta d M < d := by
  unfold gordonDelta
  have hpos : 0 < 1 / M := div_pos one_pos (by linarith : (0 : ℝ) < M)
  nlinarith

/-- Required extra growth is strictly increasing in the price multiple `M > 1`. -/
theorem gordon_delta_strictMono {d M₁ M₂ : ℝ} (hd : 0 < d) (hM₁ : 1 < M₁) (hM : M₁ < M₂) :
    gordonDelta d M₁ < gordonDelta d M₂ := by
  unfold gordonDelta
  have hpos₁ : (0 : ℝ) < M₁ := by linarith
  have hdiv : 1 / M₂ < 1 / M₁ := one_div_lt_one_div_of_lt hpos₁ hM
  nlinarith

/-- Doubling the price (`M = 2`) requires extra growth `d / 2`. -/
theorem gordon_delta_double (d : ℝ) : gordonDelta d 2 = d / 2 := by
  unfold gordonDelta
  ring

/-- Raising the price a thousandfold (`M = 1000`) requires `0.999 * d`, still below `d`. -/
theorem gordon_delta_thousand (d : ℝ) : gordonDelta d 1000 = d * (999 / 1000) := by
  unfold gordonDelta
  ring

/-! ## Section 2: Least Wait and Strict Floor (`lw:thm:wait`, core bounds) -/

/-- Minimum wait `T = (z * s / δ)^2` in years for even chance at level `α` (`z = Φ⁻¹(1-α)`). -/
def leastWait (z s δ : ℝ) : ℝ := (z * s / δ) ^ 2

/-- Absolute asymptotic floor `(z * s / d)^2` as `M → ∞`. -/
def waitFloor (z s d : ℝ) : ℝ := (z * s / d) ^ 2

/-- Exact relation between `leastWait` and `waitFloor`: factor `(M / (M - 1))^2`. -/
theorem leastWait_eq_floor_mul {z s d M : ℝ} (hd : 0 < d) (hM : 1 < M) :
    leastWait z s (gordonDelta d M) = waitFloor z s d * (M / (M - 1)) ^ 2 := by
  have hd0 : d ≠ 0 := by linarith
  have hM0 : M ≠ 0 := by linarith
  have hMm1 : M - 1 ≠ 0 := by linarith
  unfold leastWait waitFloor gordonDelta
  field_simp [hd0, hM0, hMm1]

/-- For every finite `M > 1`, the least wait strictly exceeds the floor `(z * s / d)^2`. -/
theorem leastWait_gt_floor {z s d M : ℝ}
    (hz : 0 < z) (hs : 0 < s) (hd : 0 < d) (hM : 1 < M) :
    waitFloor z s d < leastWait z s (gordonDelta d M) := by
  rw [leastWait_eq_floor_mul hd hM]
  have hfloor_pos : 0 < waitFloor z s d := by
    unfold waitFloor
    positivity
  have hratio : 1 < M / (M - 1) := by
    rw [one_lt_div (by linarith : (0 : ℝ) < M - 1)]
    linarith
  have hsq : 1 < (M / (M - 1)) ^ 2 := by nlinarith
  nlinarith

/-- Higher price multiples strictly reduce the least wait (yet never reach the floor). -/
theorem leastWait_strictAnti {z s d M₁ M₂ : ℝ}
    (hz : 0 < z) (hs : 0 < s) (hd : 0 < d) (hM₁ : 1 < M₁) (hM : M₁ < M₂) :
    leastWait z s (gordonDelta d M₂) < leastWait z s (gordonDelta d M₁) := by
  have hδ₁ : 0 < gordonDelta d M₁ := gordon_delta_pos hd hM₁
  have hδ₂ : 0 < gordonDelta d M₂ := gordon_delta_pos hd (by linarith)
  have hlt : gordonDelta d M₁ < gordonDelta d M₂ := gordon_delta_strictMono hd hM₁ hM
  unfold leastWait
  have hzs : 0 < z * s := mul_pos hz hs
  have hdiv : z * s / gordonDelta d M₂ < z * s / gordonDelta d M₁ :=
    div_lt_div_of_pos_left hzs hδ₁ hlt
  have hpos₂ : 0 < z * s / gordonDelta d M₂ := div_pos hzs hδ₂
  nlinarith

/-- Algebraic equivalence between nonnegative power-index `δ * √T / s - z ≥ 0`
and `T ≥ (z * s / δ)^2`. -/
theorem leastWait_iff_signal_ge_z {z s δ T : ℝ}
    (hz : 0 < z) (hs : 0 < s) (hδ : 0 < δ) (hT : 0 ≤ T) :
    0 ≤ δ * Real.sqrt T / s - z ↔ leastWait z s δ ≤ T := by
  have h1 : 0 ≤ δ * Real.sqrt T / s - z ↔ z * s / δ ≤ Real.sqrt T := by
    constructor
    · intro h
      have h' : z ≤ δ * Real.sqrt T / s := by linarith
      have h'' : z * s ≤ δ * Real.sqrt T := (le_div_iff₀ hs).mp h'
      rw [div_le_iff₀ hδ]
      linarith
    · intro h
      have h' : z * s ≤ δ * Real.sqrt T := by linarith [(div_le_iff₀ hδ).mp h]
      have h'' : z ≤ δ * Real.sqrt T / s := (le_div_iff₀ hs).mpr (by linarith)
      linarith
  rw [h1, Real.le_sqrt (by positivity : 0 ≤ z * s / δ) hT]
  rfl

/-- For any strictly increasing CDF `Φ` with `Φ 0 = 1/2`, achieving power `≥ 1/2`
requires `T ≥ leastWait z s (gordonDelta d M) > waitFloor z s d`. -/
theorem power_half_implies_wait_gt_floor {Φ : ℝ → ℝ} {z s d M T : ℝ}
    (hΦ_mono : StrictMono Φ) (hΦ_zero : Φ 0 = 1 / 2)
    (hz : 0 < z) (hs : 0 < s) (hd : 0 < d) (hM : 1 < M) (hT : 0 ≤ T)
    (hpow : 1 / 2 ≤ Φ (gordonDelta d M * Real.sqrt T / s - z)) :
    waitFloor z s d < T := by
  have harg : 0 ≤ gordonDelta d M * Real.sqrt T / s - z := by
    by_contra hlt
    push Not at hlt
    have : Φ (gordonDelta d M * Real.sqrt T / s - z) < Φ 0 := hΦ_mono hlt
    linarith
  have hδ : 0 < gordonDelta d M := gordon_delta_pos hd hM
  have hle : leastWait z s (gordonDelta d M) ≤ T :=
    (leastWait_iff_signal_ge_z hz hs hδ hT).mp harg
  exact lt_of_lt_of_le (leastWait_gt_floor hz hs hd hM) hle

/-! ## Section 3: Drift Cancellation and Girsanov Log-Likelihood Ratio -/

/-- Rival "right now" price drift shift `m_t + (c * σ / s) * δ`. -/
def rivalPriceDrift (m_t c σ s δ : ℝ) : ℝ := m_t + (c * σ / s) * δ

/-- Under `dB' = dB - (δ / s) * dt`, the rival payout drift reduces identically to `g`. -/
theorem drift_cancel_payout {g s δ : ℝ} (hs : s ≠ 0) :
    (g + δ) + s * (-(δ / s)) = g := by
  field_simp [hs]
  ring

/-- Under `dB' = dB - (δ / s) * dt`, the rival price drift reduces identically to `m_t`,
leaving `m_t` and the independent Brownian motion `W` unchanged. -/
theorem drift_cancel_price {m_t c σ s δ : ℝ} (hs : s ≠ 0) :
    rivalPriceDrift m_t c σ s δ + σ * c * (-(δ / s)) = m_t := by
  unfold rivalPriceDrift
  field_simp [hs]
  ring

/-- Girsanov log-likelihood ratio `log L_T` expressed in terms of cumulative payout growth
`y_diff = y_T - y_0`, where `s * B'_T = y_diff - (g + δ) * T`. -/
def girsanovLogLR (δ s g T y_diff : ℝ) : ℝ :=
  -(δ / s) * ((y_diff - (g + δ) * T) / s) - δ ^ 2 * T / (2 * s ^ 2)

/-- Equivalent simplified form of `girsanovLogLR` showing it depends only on `y_diff`. -/
theorem girsanov_log_lr_eq {δ s g T y_diff : ℝ} (hs : s ≠ 0) :
    girsanovLogLR δ s g T y_diff = -(δ / s ^ 2) * (y_diff - (g + δ / 2) * T) := by
  unfold girsanovLogLR
  field_simp [hs]
  ring

/-- For `δ > 0` and `s > 0`, `girsanovLogLR` is strictly decreasing in `y_diff = y_T - y_0`,
so the Neyman-Pearson rejection region is a lower tail of cumulative payout growth alone. -/
theorem girsanov_log_lr_strictAnti {δ s g T y₁ y₂ : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hy : y₁ < y₂) :
    girsanovLogLR δ s g T y₂ < girsanovLogLR δ s g T y₁ := by
  have hs0 : s ≠ 0 := by linarith
  rw [girsanov_log_lr_eq hs0, girsanov_log_lr_eq hs0]
  have hcoeff : 0 < δ / s ^ 2 := by positivity
  nlinarith

/-- Standardizing the Neyman-Pearson threshold under the mistake law `y_diff ~ N(g*T, s^2*T)`
yields the exact power index `δ * √T / s - z`. -/
theorem np_threshold_standardize {g δ s T z : ℝ} (hs : 0 < s) (hT : 0 < T) :
    ((g + δ) * T - z * s * Real.sqrt T - g * T) / (s * Real.sqrt T) =
      δ * Real.sqrt T / s - z := by
  have hs0 : s ≠ 0 := by linarith
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hsqrt0 : Real.sqrt T ≠ 0 := by linarith
  have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (by linarith)
  field_simp [hs0, hsqrt0]
  have h1 : Real.sqrt T * (δ * Real.sqrt T - z * s) =
      δ * (Real.sqrt T * Real.sqrt T) - z * s * Real.sqrt T := by ring
  rw [h1, hsq]
  ring

/-! ## Section 4: Multi-Asset Joint-Hypothesis Barrier (`ww:thm:kind`) -/

/-- Abstract symmetric positive-definite precision bilinear form `B(u, v) = uᵀ K⁻¹ v`
on `ℝ^N`. Using the bilinear form keeps the variational minimization theorem clean and
directly applicable to any positive-definite covariance matrix `K`. -/
structure PrecisionForm (N : ℕ) where
  B : (Fin N → ℝ) → (Fin N → ℝ) → ℝ
  symm : ∀ u v, B u v = B v u
  add_left : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v
  smul_left : ∀ (a : ℝ) u v, B (a • u) v = a * B u v
  pos_def : ∀ v, v ≠ 0 → 0 < B v v

namespace PrecisionForm

variable {N : ℕ} (P : PrecisionForm N)

lemma add_right (u v₁ v₂ : Fin N → ℝ) : P.B u (v₁ + v₂) = P.B u v₁ + P.B u v₂ := by
  rw [P.symm, P.add_left, P.symm v₁ u, P.symm v₂ u]

lemma smul_right (a : ℝ) (u v : Fin N → ℝ) : P.B u (a • v) = a * P.B u v := by
  rw [P.symm, P.smul_left, P.symm]

lemma sub_left (u₁ u₂ v : Fin N → ℝ) : P.B (u₁ - u₂) v = P.B u₁ v - P.B u₂ v := by
  have h : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by ext i; simp [sub_eq_add_neg]
  rw [h, P.add_left, P.smul_left]
  ring

lemma sub_right (u v₁ v₂ : Fin N → ℝ) : P.B u (v₁ - v₂) = P.B u v₁ - P.B u v₂ := by
  rw [P.symm, P.sub_left, P.symm v₁ u, P.symm v₂ u]

lemma nonneg (v : Fin N → ℝ) : 0 ≤ P.B v v := by
  by_cases hv : v = 0
  · subst hv
    have h0 : P.B (0 : Fin N → ℝ) 0 = 0 := by
      have := P.smul_left 0 0 0
      simpa using this
    rw [h0]
  · exact le_of_lt (P.pos_def v hv)

end PrecisionForm

/-- The all-ones vector `1 ∈ ℝ^N`. -/
def onesVec (N : ℕ) : Fin N → ℝ := fun _ => 1

lemma onesVec_ne_zero {N : ℕ} (hN : 0 < N) : onesVec N ≠ 0 := by
  intro h
  have := congr_fun h ⟨0, hN⟩
  simp [onesVec] at this

/-- Shortfall residual `δ - e · 1`. -/
def residual {N : ℕ} (δ : Fin N → ℝ) (e : ℝ) : Fin N → ℝ :=
  δ - e • onesVec N

/-- Yearly Gaussian evidence `(δ - e·1)ᵀ K⁻¹ (δ - e·1)` against rival common return `r' = r - e`. -/
def profileEvidence {N : ℕ} (P : PrecisionForm N) (δ : Fin N → ℝ) (e : ℝ) : ℝ :=
  P.B (residual δ e) (residual δ e)

/-- Closed-form least-favorable return shift `e* = (1ᵀ K⁻¹ δ) / (1ᵀ K⁻¹ 1)`. -/
def optimalShift {N : ℕ} (P : PrecisionForm N) (δ : Fin N → ℝ) : ℝ :=
  P.B (onesVec N) δ / P.B (onesVec N) (onesVec N)

/-- Profiled minimum evidence `J = min_e (δ - e·1)ᵀ K⁻¹ (δ - e·1)`. -/
def minProfileEvidence {N : ℕ} (P : PrecisionForm N) (δ : Fin N → ℝ) : ℝ :=
  profileEvidence P δ (optimalShift P δ)

/-- First-order optimality condition: `w = K⁻¹ (δ - e*·1)` satisfies `wᵀ 1 = 0`,
so the optimal linear combination of payout shortfalls cancels the unknown common return. -/
theorem foc_orthogonal_to_ones {N : ℕ} (hN : 0 < N) (P : PrecisionForm N) (δ : Fin N → ℝ) :
    P.B (onesVec N) (residual δ (optimalShift P δ)) = 0 := by
  have hden : 0 < P.B (onesVec N) (onesVec N) := P.pos_def (onesVec N) (onesVec_ne_zero hN)
  have hden0 : P.B (onesVec N) (onesVec N) ≠ 0 := ne_of_gt hden
  unfold residual optimalShift
  rw [P.sub_right, P.smul_right]
  field_simp [hden0]
  ring

/-- Exact Pythagorean decomposition around `e*`:
`profileEvidence P δ e = J + (e - e*)^2 * (1ᵀ K⁻¹ 1)`. -/
theorem profileEvidence_pythagoras {N : ℕ} (hN : 0 < N) (P : PrecisionForm N)
    (δ : Fin N → ℝ) (e : ℝ) :
    profileEvidence P δ e =
      minProfileEvidence P δ + (e - optimalShift P δ) ^ 2 * P.B (onesVec N) (onesVec N) := by
  dsimp only [minProfileEvidence, profileEvidence]
  have hdecomp : residual δ e =
      residual δ (optimalShift P δ) - (e - optimalShift P δ) • onesVec N := by
    ext i
    simp [residual, onesVec]
  rw [hdecomp]
  simp only [P.sub_left, P.sub_right, P.smul_left, P.smul_right]
  rw [P.symm (residual δ (optimalShift P δ)) (onesVec N),
      foc_orthogonal_to_ones hN P δ]
  ring

/-- `optimalShift` globally minimizes `profileEvidence`. -/
theorem minProfileEvidence_le {N : ℕ} (hN : 0 < N) (P : PrecisionForm N)
    (δ : Fin N → ℝ) (e : ℝ) :
    minProfileEvidence P δ ≤ profileEvidence P δ e := by
  rw [profileEvidence_pythagoras hN P δ e]
  have hden : 0 ≤ P.B (onesVec N) (onesVec N) := P.nonneg (onesVec N)
  have hsq : 0 ≤ (e - optimalShift P δ) ^ 2 := sq_nonneg _
  nlinarith

/-- Uniqueness of the least-favorable return shift `e*`: any shift attaining
evidence at most `J` equals `optimalShift P δ`. -/
theorem optimalShift_unique {N : ℕ} (hN : 0 < N) (P : PrecisionForm N)
    (δ : Fin N → ℝ) (e : ℝ)
    (hmin : profileEvidence P δ e ≤ minProfileEvidence P δ) :
    e = optimalShift P δ := by
  have hpyth := profileEvidence_pythagoras hN P δ e
  have hden : 0 < P.B (onesVec N) (onesVec N) := P.pos_def (onesVec N) (onesVec_ne_zero hN)
  have hprod_le : (e - optimalShift P δ) ^ 2 * P.B (onesVec N) (onesVec N) ≤ 0 := by
    linarith
  have hprod_nn : 0 ≤ (e - optimalShift P δ) ^ 2 * P.B (onesVec N) (onesVec N) :=
    mul_nonneg (sq_nonneg _) (le_of_lt hden)
  have hprod_eq : (e - optimalShift P δ) ^ 2 * P.B (onesVec N) (onesVec N) = 0 :=
    le_antisymm hprod_le hprod_nn
  have hsq : (e - optimalShift P δ) ^ 2 = 0 :=
    (mul_eq_zero.mp hprod_eq).resolve_right (ne_of_gt hden)
  linarith [sq_eq_zero_iff.mp hsq]

/-- Profiled evidence `J` is always nonnegative. -/
theorem minProfileEvidence_nonneg {N : ℕ} (P : PrecisionForm N) (δ : Fin N → ℝ) :
    0 ≤ minProfileEvidence P δ :=
  P.nonneg (residual δ (optimalShift P δ))

/-- **Part 2 main theorem (`ww:thm:kind`, vanishing evidence):**
If every asset requires the same extra growth `δ_i = δ₀`, then `e* = δ₀` and `J = 0`. -/
theorem common_delta_zero_evidence {N : ℕ} (hN : 0 < N) (P : PrecisionForm N)
    (δ : Fin N → ℝ) (δ₀ : ℝ) (hconst : ∀ i, δ i = δ₀) :
    optimalShift P δ = δ₀ ∧ minProfileEvidence P δ = 0 := by
  have hden : 0 < P.B (onesVec N) (onesVec N) := P.pos_def (onesVec N) (onesVec_ne_zero hN)
  have hden0 : P.B (onesVec N) (onesVec N) ≠ 0 := ne_of_gt hden
  have hδeq : δ = δ₀ • onesVec N := by
    ext i
    simp [hconst i, onesVec]
  have hopt : optimalShift P δ = δ₀ := by
    unfold optimalShift
    rw [hδeq, P.smul_right]
    field_simp [hden0]
  refine ⟨hopt, ?_⟩
  unfold minProfileEvidence profileEvidence
  rw [hopt]
  have hres : residual δ δ₀ = 0 := by
    ext i
    simp [residual, hconst i, onesVec]
  rw [hres]
  have := P.smul_left 0 0 0
  simpa using this

/-- **Part 2 power bound (`ww:thm:kind`):**
When all assets share the same extra growth `δ₀`, the power upper bound `Φ(√(J*T) - z)`
equals `Φ(-z) = α` for every record length `T ≥ 0`: no test ever beats its false-alarm rate. -/
theorem common_delta_power_eq_alpha {N : ℕ} (hN : 0 < N) (P : PrecisionForm N)
    (δ : Fin N → ℝ) (δ₀ z α T : ℝ) (Φ : ℝ → ℝ)
    (hconst : ∀ i, δ i = δ₀) (hΦ_alpha : Φ (-z) = α) :
    Φ (Real.sqrt (minProfileEvidence P δ * T) - z) = α := by
  have hJ : minProfileEvidence P δ = 0 := (common_delta_zero_evidence hN P δ δ₀ hconst).2
  rw [hJ, zero_mul, Real.sqrt_zero, zero_sub, hΦ_alpha]

/-- Conversely, if two assets have strictly different required extra growths `δ_i ≠ δ_j`,
then the profiled evidence `J` is strictly positive. -/
theorem nonconstant_delta_pos_evidence {N : ℕ} (P : PrecisionForm N)
    (δ : Fin N → ℝ) (hdiff : ∃ i j, δ i ≠ δ j) :
    0 < minProfileEvidence P δ := by
  unfold minProfileEvidence profileEvidence
  apply P.pos_def
  intro hzero
  rcases hdiff with ⟨i, j, hij⟩
  have hi : δ i - optimalShift P δ = 0 := by
    have := congr_fun hzero i
    simpa [residual, onesVec] using this
  have hj : δ j - optimalShift P δ = 0 := by
    have := congr_fun hzero j
    simpa [residual, onesVec] using this
  exact hij (by linarith)

/-! ## Section 5: Equicorrelated Corollary (`ww:cor:kind`(b)) -/

/-- Equicorrelated covariance matrix `K = s^2 * ((1 - c) I + c 1 1ᵀ)`. -/
def equicorrCov (N : ℕ) (s c : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun i j => s ^ 2 * ((if i = j then 1 - c else 0) + c))

/-- Explicit Sherman-Morrison inverse matrix
`K⁻¹ = (1 / (s^2 * (1 - c))) * (I - (c / (1 + (N - 1) * c)) 1 1ᵀ)`. -/
def equicorrInv (N : ℕ) (s c : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun i j =>
    (1 / (s ^ 2 * (1 - c))) *
      ((if i = j then (1 : ℝ) else 0) - c / (1 + ((N : ℝ) - 1) * c)))

/-- Exact Sherman-Morrison bilinear form for `K = s^2 * ((1 - c) I + c 1 1ᵀ)`:
`K⁻¹ = (1 / (s^2 * (1 - c))) * (I - (c / (1 + (N - 1) * c)) 1 1ᵀ)`. -/
def equicorrB (N : ℕ) (s c : ℝ) (u v : Fin N → ℝ) : ℝ :=
  (1 / (s ^ 2 * (1 - c))) *
    (Finset.sum Finset.univ (fun i => u i * v i) -
      (c / (1 + ((N : ℝ) - 1) * c)) *
        (Finset.sum Finset.univ u) * (Finset.sum Finset.univ v))

/-- `equicorrB` is the bilinear form induced by the explicit matrix `equicorrInv`. -/
theorem equicorrB_eq_dot_inv {N : ℕ} (s c : ℝ) (u v : Fin N → ℝ) :
    equicorrB N s c u v =
      Finset.sum Finset.univ (fun i =>
        Finset.sum Finset.univ (fun j => u i * equicorrInv N s c i j * v j)) := by
  unfold equicorrB equicorrInv
  simp only [Matrix.of_apply]
  have hexp : ∀ i j : Fin N,
      u i * (1 / (s ^ 2 * (1 - c)) *
          ((if i = j then (1 : ℝ) else 0) - c / (1 + ((N : ℝ) - 1) * c))) * v j =
        (1 / (s ^ 2 * (1 - c))) *
          ((if i = j then u i * v j else 0) -
           (c / (1 + ((N : ℝ) - 1) * c)) * u i * v j) := by
    intro i j
    split_ifs <;> ring
  simp_rw [hexp]
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have h1 : Finset.sum Finset.univ (fun i : Fin N =>
      Finset.sum Finset.univ (fun j : Fin N => if i = j then u i * v j else 0)) =
      Finset.sum Finset.univ (fun i : Fin N => u i * v i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_ite_eq]
  have h2 : Finset.sum Finset.univ (fun i : Fin N =>
      Finset.sum Finset.univ (fun j : Fin N =>
        c / (1 + ((N : ℝ) - 1) * c) * u i * v j)) =
      c / (1 + ((N : ℝ) - 1) * c) *
        Finset.sum Finset.univ u * Finset.sum Finset.univ v := by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h2]

/-- Explicit Sherman-Morrison right-inverse identity `K * K⁻¹ = I`. -/
theorem equicorrCov_mul_inv {N : ℕ} {s c : ℝ}
    (hs : 0 < s) (hc : c < 1) (hpd : 0 < 1 + ((N : ℝ) - 1) * c) :
    equicorrCov N s c * equicorrInv N s c = 1 := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have h1mc0 : 1 - c ≠ 0 := by linarith
  have hpd0 : 1 + ((N : ℝ) - 1) * c ≠ 0 := ne_of_gt hpd
  set b : ℝ := c / (1 + ((N : ℝ) - 1) * c) with hb
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hexpand : ∀ j : Fin N,
      equicorrCov N s c i j * equicorrInv N s c j k =
        (1 / (1 - c)) *
          ((if i = j then (1 - c) * (if j = k then (1 : ℝ) else 0) else 0) -
           (if i = j then (1 - c) * b else 0) +
           (if j = k then c else 0) -
           c * b) := by
    intro j
    simp only [equicorrCov, equicorrInv, Matrix.of_apply, ← hb]
    split_ifs <;> field_simp [hs0, h1mc0] <;> ring
  simp_rw [hexpand]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : Finset.sum Finset.univ
      (fun j : Fin N => if i = j then (1 - c) * (if j = k then (1 : ℝ) else 0) else 0) =
      (1 - c) * (if i = k then (1 : ℝ) else 0) := by
    simp [Finset.sum_ite_eq]
  have h2 : Finset.sum Finset.univ (fun j : Fin N => if i = j then (1 - c) * b else 0) =
      (1 - c) * b := by
    simp [Finset.sum_ite_eq]
  have h3 : Finset.sum Finset.univ (fun j : Fin N => if j = k then c else 0) = c := by
    simp [Finset.sum_ite_eq']
  have h4 : Finset.sum Finset.univ (fun _ : Fin N => c * b) = (N : ℝ) * (c * b) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcancel : (1 - c) * b + (N : ℝ) * (c * b) = c := by
    have : (1 - c) * b + (N : ℝ) * (c * b) =
        c * (1 + ((N : ℝ) - 1) * c) / (1 + ((N : ℝ) - 1) * c) := by
      rw [hb]; simp only [div_eq_mul_inv]; ring
    rw [this, mul_div_cancel_right₀ _ hpd0]
  rw [h1, h2, h3, h4]
  split_ifs
  · rw [show (1 - c) * (1 : ℝ) - (1 - c) * b + c - (N : ℝ) * (c * b) = 1 - c by linarith]
    field_simp [h1mc0]
  · rw [show (1 - c) * (0 : ℝ) - (1 - c) * b + c - (N : ℝ) * (c * b) = 0 by linarith]
    simp

/-- Explicit Sherman-Morrison left-inverse identity `K⁻¹ * K = I`. -/
theorem equicorrInv_mul_cov {N : ℕ} {s c : ℝ}
    (hs : 0 < s) (hc : c < 1) (hpd : 0 < 1 + ((N : ℝ) - 1) * c) :
    equicorrInv N s c * equicorrCov N s c = 1 := by
  have h := congr_arg Matrix.transpose (equicorrCov_mul_inv hs hc hpd)
  rw [Matrix.transpose_mul, Matrix.transpose_one] at h
  have hK : (equicorrCov N s c).transpose = equicorrCov N s c := by
    ext i j
    simp [equicorrCov, Matrix.transpose_apply, eq_comm]
  have hM : (equicorrInv N s c).transpose = equicorrInv N s c := by
    ext i j
    simp [equicorrInv, Matrix.transpose_apply, eq_comm]
  rw [hK, hM] at h
  exact h

/-- Positive definiteness of `equicorrB` for `s > 0`, `c < 1`, `1 + (N - 1) * c > 0`,
proved directly using Cauchy-Schwarz (`sq_sum_le_card_mul_sum_sq`). -/
def equicorrPrecision (N : ℕ) (s c : ℝ) (_hN : 0 < N) (hs : 0 < s)
    (hc : c < 1) (hpd : 0 < 1 + ((N : ℝ) - 1) * c) : PrecisionForm N where
  B := equicorrB N s c
  symm := by
    intro u v
    unfold equicorrB
    have hsum : Finset.sum Finset.univ (fun i => u i * v i) =
        Finset.sum Finset.univ (fun i => v i * u i) := by
      congr 1; ext i; ring
    rw [hsum]; ring
  add_left := by
    intro u₁ u₂ v
    unfold equicorrB
    have h1 : Finset.sum Finset.univ (fun i => (u₁ + u₂) i * v i) =
        Finset.sum Finset.univ (fun i => u₁ i * v i) +
        Finset.sum Finset.univ (fun i => u₂ i * v i) := by
      rw [← Finset.sum_add_distrib]
      congr 1; ext i; simp [add_mul]
    have h2 : Finset.sum Finset.univ (u₁ + u₂) =
        Finset.sum Finset.univ u₁ + Finset.sum Finset.univ u₂ := by
      rw [← Finset.sum_add_distrib]
      rfl
    rw [h1, h2]; ring
  smul_left := by
    intro a u v
    unfold equicorrB
    have h1 : Finset.sum Finset.univ (fun i => (a • u) i * v i) =
        a * Finset.sum Finset.univ (fun i => u i * v i) := by
      rw [Finset.mul_sum]
      congr 1; ext i; simp [mul_assoc]
    have h2 : Finset.sum Finset.univ (a • u) = a * Finset.sum Finset.univ u := by
      rw [Finset.mul_sum]
      rfl
    rw [h1, h2]; ring
  pos_def := by
    intro v hv
    unfold equicorrB
    have hlead : 0 < 1 / (s ^ 2 * (1 - c)) := by
      have h1mc : 0 < 1 - c := by linarith
      positivity
    apply mul_pos hlead
    have hsq_pos : 0 < Finset.sum Finset.univ (fun i => v i * v i) := by
      have hne : ∃ i : Fin N, v i ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext h)
      rcases hne with ⟨i₀, hi₀⟩
      have hi₀_pos : 0 < v i₀ * v i₀ := by nlinarith [sq_pos_of_ne_zero hi₀]
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
    have hcs : (Finset.sum Finset.univ v) ^ 2 ≤
        (N : ℝ) * Finset.sum Finset.univ (fun i => v i * v i) := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := v)
      simpa [sq] using h
    have hterm : Finset.sum Finset.univ v * Finset.sum Finset.univ v =
        (Finset.sum Finset.univ v) ^ 2 := by ring
    rw [mul_assoc, hterm]
    by_cases hc0 : 0 ≤ c
    · have hb_nonneg : 0 ≤ c / (1 + ((N : ℝ) - 1) * c) := div_nonneg hc0 (le_of_lt hpd)
      have hupper : c / (1 + ((N : ℝ) - 1) * c) * (Finset.sum Finset.univ v) ^ 2 ≤
          c / (1 + ((N : ℝ) - 1) * c) * ((N : ℝ) * Finset.sum Finset.univ (fun i => v i * v i)) :=
        mul_le_mul_of_nonneg_left hcs hb_nonneg
      have hcoef : 0 < 1 - c / (1 + ((N : ℝ) - 1) * c) * (N : ℝ) := by
        have hpd0 : 1 + ((N : ℝ) - 1) * c ≠ 0 := ne_of_gt hpd
        have : 1 - c / (1 + ((N : ℝ) - 1) * c) * (N : ℝ) =
            (1 - c) / (1 + ((N : ℝ) - 1) * c) := by
          rw [show (1 : ℝ) - c / (1 + ((N : ℝ) - 1) * c) * (N : ℝ) =
              ((1 + ((N : ℝ) - 1) * c) - c * (N : ℝ)) / (1 + ((N : ℝ) - 1) * c) by
            rw [sub_div, div_self hpd0, div_mul_eq_mul_div]]
          congr 1; ring
        rw [this]
        exact div_pos (by linarith) hpd
      have hlower : (1 - c / (1 + ((N : ℝ) - 1) * c) * (N : ℝ)) *
          Finset.sum Finset.univ (fun i => v i * v i) ≤
          Finset.sum Finset.univ (fun i => v i * v i) -
            c / (1 + ((N : ℝ) - 1) * c) * (Finset.sum Finset.univ v) ^ 2 := by
        linarith
      exact lt_of_lt_of_le (mul_pos hcoef hsq_pos) hlower
    · push Not at hc0
      have hb_neg : c / (1 + ((N : ℝ) - 1) * c) < 0 := div_neg_of_neg_of_pos hc0 hpd
      have hsq_sum_nn : 0 ≤ (Finset.sum Finset.univ v) ^ 2 := sq_nonneg _
      nlinarith

/-- Indicator vector where `m` of `N` assets share extra growth `δ₀` and the rest are right. -/
def partialDelta (N m : ℕ) (δ₀ : ℝ) : Fin N → ℝ :=
  fun i => if i.val < m then δ₀ else 0

private lemma card_lt_fin {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter (fun i : Fin N => i.val < m)).card = m := by
  have h : (Finset.univ.filter (fun i : Fin N => i.val < m)).card = (Finset.range m).card := by
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
    · intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hkm hm⟩, by simp [hkm], rfl⟩
  rw [h, Finset.card_range]

private lemma sum_onesVec (N : ℕ) : Finset.sum Finset.univ (onesVec N) = (N : ℝ) := by
  unfold onesVec
  simp

private lemma sum_partialDelta {N m : ℕ} (hm : m ≤ N) (δ₀ : ℝ) :
    Finset.sum Finset.univ (partialDelta N m δ₀) = (m : ℝ) * δ₀ := by
  unfold partialDelta
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_lt_fin hm]
  simp

private lemma sum_partialDelta_sq {N m : ℕ} (hm : m ≤ N) (δ₀ : ℝ) :
    Finset.sum Finset.univ (fun i => partialDelta N m δ₀ i * partialDelta N m δ₀ i) =
      (m : ℝ) * δ₀ ^ 2 := by
  have h : (fun i : Fin N => partialDelta N m δ₀ i * partialDelta N m δ₀ i) =
      partialDelta N m (δ₀ ^ 2) := by
    ext i
    unfold partialDelta
    split_ifs <;> ring
  rw [h, sum_partialDelta hm (δ₀ ^ 2)]

/-- By symmetry, the optimal return shift for `m` of `N` equicorrelated assets is `δ₀ * m / N`. -/
theorem equicorr_optimal_shift {N m : ℕ} {s c δ₀ : ℝ}
    (hN : 0 < N) (hm : m ≤ N) (hs : 0 < s) (hc : c < 1) (hpd : 0 < 1 + ((N : ℝ) - 1) * c) :
    optimalShift (equicorrPrecision N s c hN hs hc hpd) (partialDelta N m δ₀) =
      δ₀ * (m : ℝ) / (N : ℝ) := by
  unfold optimalShift equicorrPrecision equicorrB
  simp only
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs0 : s ≠ 0 := ne_of_gt hs
  have h1mc0 : 1 - c ≠ 0 := by linarith
  have hpd0 : 1 + ((N : ℝ) - 1) * c ≠ 0 := ne_of_gt hpd
  have hdot1 : Finset.sum Finset.univ (fun i : Fin N => onesVec N i * onesVec N i) = (N : ℝ) := by
    simp [onesVec]
  have hdot2 : Finset.sum Finset.univ (fun i : Fin N => onesVec N i * partialDelta N m δ₀ i) =
      (m : ℝ) * δ₀ := by
    simpa [onesVec] using sum_partialDelta hm δ₀
  rw [hdot1, hdot2, sum_onesVec N, sum_partialDelta hm δ₀]
  have hpd1 : 1 - c + c * (N : ℝ) ≠ 0 := by linarith
  have hpd2 : 1 + (N : ℝ) * c - c ≠ 0 := by linarith
  have hpd3 : 1 + c * ((N : ℝ) - 1) ≠ 0 := by linarith
  have hfactor : (N : ℝ) - c / (1 + ((N : ℝ) - 1) * c) * (N : ℝ) * (N : ℝ) =
      (N : ℝ) * (1 - c) / (1 + ((N : ℝ) - 1) * c) := by
    field_simp [hpd0, hpd1, hpd2]
    ring
  have hnum : (m : ℝ) * δ₀ - c / (1 + ((N : ℝ) - 1) * c) * (N : ℝ) * ((m : ℝ) * δ₀) =
      (m : ℝ) * δ₀ * (1 - c) / (1 + ((N : ℝ) - 1) * c) := by
    field_simp [hpd0, hpd1, hpd2]
    ring
  rw [hfactor, hnum]
  field_simp [hN0, hs0, h1mc0, hpd0, hpd1, hpd2, hpd3]

/-- **Corollary `ww:cor:kind`(b):**
When `m` of `N` equicorrelated assets share extra growth `δ₀` and `N - m` are right,
the exact yearly evidence is `J = δ₀^2 * m * (N - m) / (N * s^2 * (1 - c))`. -/
theorem equicorr_min_evidence {N m : ℕ} {s c δ₀ : ℝ}
    (hN : 0 < N) (hm : m ≤ N) (hs : 0 < s) (hc : c < 1) (hpd : 0 < 1 + ((N : ℝ) - 1) * c) :
    minProfileEvidence (equicorrPrecision N s c hN hs hc hpd) (partialDelta N m δ₀) =
      δ₀ ^ 2 * (m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) * s ^ 2 * (1 - c)) := by
  have hopt := equicorr_optimal_shift (δ₀ := δ₀) hN hm hs hc hpd
  unfold minProfileEvidence profileEvidence
  rw [hopt]
  unfold equicorrPrecision equicorrB
  simp only
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs0 : s ≠ 0 := ne_of_gt hs
  have h1mc0 : 1 - c ≠ 0 := by linarith
  have hpd0 : 1 + ((N : ℝ) - 1) * c ≠ 0 := ne_of_gt hpd
  set e : ℝ := δ₀ * (m : ℝ) / (N : ℝ)
  have hsum_res : Finset.sum Finset.univ (residual (partialDelta N m δ₀) e) = 0 := by
    have hsplit : Finset.sum Finset.univ (residual (partialDelta N m δ₀) e) =
        Finset.sum Finset.univ (partialDelta N m δ₀) -
          e * Finset.sum Finset.univ (onesVec N) := by
      unfold residual
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    rw [hsplit, sum_partialDelta hm δ₀, sum_onesVec N]
    simp only [e]
    field_simp [hN0]
    ring
  have hsum_sq : Finset.sum Finset.univ
      (fun i => residual (partialDelta N m δ₀) e i * residual (partialDelta N m δ₀) e i) =
      (m : ℝ) * δ₀ ^ 2 - 2 * e * ((m : ℝ) * δ₀) + e ^ 2 * (N : ℝ) := by
    have hpt : ∀ i : Fin N,
        residual (partialDelta N m δ₀) e i * residual (partialDelta N m δ₀) e i =
          partialDelta N m δ₀ i * partialDelta N m δ₀ i -
            2 * e * partialDelta N m δ₀ i + e ^ 2 := by
      intro i
      simp [residual, onesVec]
      ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sum_partialDelta_sq hm δ₀, ← Finset.mul_sum, sum_partialDelta hm δ₀]
    simp
    ring
  rw [hsum_res, hsum_sq]
  simp only [e]
  field_simp [hN0, hs0, h1mc0, hpd0]
  ring

/-- Equivalent least-wait formula for Corollary `ww:cor:kind`(b):
`z^2 / J = (z * s / δ₀)^2 * (1 - c) * (1 / m + 1 / (N - m))`. -/
theorem equicorr_least_wait {N m : ℕ} {z s c δ₀ : ℝ}
    (hN : 0 < N) (hm0 : 0 < m) (hmN : m < N)
    (hs : 0 < s) (hc : c < 1) (hpd : 0 < 1 + ((N : ℝ) - 1) * c) (hδ : δ₀ ≠ 0) :
    z ^ 2 / minProfileEvidence (equicorrPrecision N s c hN hs hc hpd) (partialDelta N m δ₀) =
      leastWait z s δ₀ * (1 - c) * (1 / (m : ℝ) + 1 / ((N : ℝ) - (m : ℝ))) := by
  rw [equicorr_min_evidence hN (le_of_lt hmN) hs hc hpd]
  unfold leastWait
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm_ne : (N : ℝ) - (m : ℝ) ≠ 0 := by
    have : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hmN
    linarith
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have h1mc_ne : 1 - c ≠ 0 := by linarith
  field_simp [hm_ne, hNm_ne, hN_ne, hs_ne, h1mc_ne, hδ]
  ring

/-- When all `N` equicorrelated assets are overpriced alike (`m = N`), `J = 0`. -/
theorem equicorr_all_overpriced_zero {N : ℕ} {s c δ₀ : ℝ}
    (hN : 0 < N) (hs : 0 < s) (hc : c < 1) (hpd : 0 < 1 + ((N : ℝ) - 1) * c) :
    minProfileEvidence (equicorrPrecision N s c hN hs hc hpd) (partialDelta N N δ₀) = 0 := by
  rw [equicorr_min_evidence hN le_rfl hs hc hpd]
  simp

/-- Symmetry of evidence between `m` and `N - m` overpriced assets. -/
theorem equicorr_symmetry {N m : ℕ} {s c δ₀ : ℝ}
    (hN : 0 < N) (hm : m ≤ N) (hs : 0 < s) (hc : c < 1) (hpd : 0 < 1 + ((N : ℝ) - 1) * c) :
    minProfileEvidence (equicorrPrecision N s c hN hs hc hpd) (partialDelta N m δ₀) =
      minProfileEvidence (equicorrPrecision N s c hN hs hc hpd) (partialDelta N (N - m) δ₀) := by
  rw [equicorr_min_evidence hN hm hs hc hpd,
      equicorr_min_evidence hN (Nat.sub_le N m) hs hc hpd]
  have hsub : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hm
  rw [hsub]
  ring

/-! ## Section 6: Concrete Nonvacuous Witnesses (matching `check_result19.py`) -/

/-- Headline market witness: `d = 4%`, `s = 10%`, `M = 2`, `z = 1.645` (`α = 0.05`). -/
theorem witness_headline_single :
    gordonDelta (4 / 100) 2 = 2 / 100 ∧
    leastWait (1645 / 1000) (10 / 100) (2 / 100) = 67650625 / 1000000 ∧
    waitFloor (1645 / 1000) (10 / 100) (4 / 100) = 1691265625 / 100000000 ∧
    waitFloor (1645 / 1000) (10 / 100) (4 / 100) <
      leastWait (1645 / 1000) (10 / 100) (gordonDelta (4 / 100) 2) := by
  refine ⟨by norm_num [gordonDelta], by norm_num [leastWait], by norm_num [waitFloor], ?_⟩
  exact leastWait_gt_floor (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete instantiation of the `N = 20, c = 0.8, s = 10%, δ₀ = 2%` corollary example:
`m = 1` and `m = 19` give `J = 19/100` (`T ≈ 14.24 yr`), `m = 10` gives `J = 1` (`T ≈ 2.71 yr`),
and `m = 20` gives `J = 0` (never refuted). -/
theorem witness_equicorr_20 :
    let P := equicorrPrecision 20 (1 / 10) (4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    minProfileEvidence P (partialDelta 20 1 (1 / 50)) = 19 / 100 ∧
    minProfileEvidence P (partialDelta 20 10 (1 / 50)) = 1 ∧
    minProfileEvidence P (partialDelta 20 19 (1 / 50)) = 19 / 100 ∧
    minProfileEvidence P (partialDelta 20 20 (1 / 50)) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [equicorr_min_evidence (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [equicorr_min_evidence (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [equicorr_min_evidence (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · exact equicorr_all_overpriced_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete wait-time (`z^2 / J`) checks for the `N = 20, c = 0.8, s = 10%, δ₀ = 2%, z = 1.645`
corollary example: `m = 1` and `m = 19` give `108241 / 7600 ≈ 14.24 yr`, and `m = 10` gives
`108241 / 40000 = 2.706025 yr`. -/
theorem witness_equicorr_20_waits :
    let P := equicorrPrecision 20 (1 / 10) (4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (1645 / 1000 : ℝ) ^ 2 / minProfileEvidence P (partialDelta 20 1 (1 / 50)) = 108241 / 7600 ∧
    (1645 / 1000 : ℝ) ^ 2 / minProfileEvidence P (partialDelta 20 10 (1 / 50)) = 108241 / 40000 ∧
    (1645 / 1000 : ℝ) ^ 2 / minProfileEvidence P (partialDelta 20 19 (1 / 50)) = 108241 / 7600 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [equicorr_least_wait (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [leastWait]
  · rw [equicorr_least_wait (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [leastWait]
  · rw [equicorr_least_wait (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [leastWait]

end Result19

#print axioms Result19.gordon_equilibrium
#print axioms Result19.gordon_delta_pos
#print axioms Result19.gordon_delta_lt_yield
#print axioms Result19.gordon_delta_strictMono
#print axioms Result19.gordon_delta_double
#print axioms Result19.gordon_delta_thousand
#print axioms Result19.leastWait_eq_floor_mul
#print axioms Result19.leastWait_gt_floor
#print axioms Result19.leastWait_strictAnti
#print axioms Result19.leastWait_iff_signal_ge_z
#print axioms Result19.power_half_implies_wait_gt_floor
#print axioms Result19.drift_cancel_payout
#print axioms Result19.drift_cancel_price
#print axioms Result19.girsanov_log_lr_eq
#print axioms Result19.girsanov_log_lr_strictAnti
#print axioms Result19.np_threshold_standardize
#print axioms Result19.foc_orthogonal_to_ones
#print axioms Result19.profileEvidence_pythagoras
#print axioms Result19.minProfileEvidence_le
#print axioms Result19.optimalShift_unique
#print axioms Result19.minProfileEvidence_nonneg
#print axioms Result19.common_delta_zero_evidence
#print axioms Result19.common_delta_power_eq_alpha
#print axioms Result19.nonconstant_delta_pos_evidence
#print axioms Result19.equicorrB_eq_dot_inv
#print axioms Result19.equicorrCov_mul_inv
#print axioms Result19.equicorrInv_mul_cov
#print axioms Result19.equicorr_optimal_shift
#print axioms Result19.equicorr_min_evidence
#print axioms Result19.equicorr_least_wait
#print axioms Result19.equicorr_all_overpriced_zero
#print axioms Result19.equicorr_symmetry
#print axioms Result19.witness_headline_single
#print axioms Result19.witness_equicorr_20
#print axioms Result19.witness_equicorr_20_waits
