import Mathlib

/-!
# Result 21: A smaller mistake can last longer, and add up to more

Self-contained Lean 4.36 / Mathlib formalization of the deterministic, algebraic,
and calculus core of Result 21 from *The Price of Being Right* (Chapter 12: Remedies):

- **Theorem 2.1 (`s:thm:ineq`)**: Long-run mean error `M(e) = e / (1 + R (δ + a e))`
  via renewal-reward, exact derivative, the threshold condition
  `1 / R + δ > e * a'(e) - a(e)`, the single-error limit (`R → ∞`), and the
  power-law hazard check `a(e) = k * e^p`.
- **Proposition 2.2 (`s:prop:variants`)**:
  (i) Finite-step discrete threshold for a single error.
  (ii) Learning from ends via geometric series `∑' k, (1 - x)^k = 1/x`.
  (iii) Size-dependent pause `R = R(e)`.
  (iv) Foreseen sure end `e = h / δ`.
  (v) Concurrent errors scaling by arrival rate `ν`.
- **Proposition 5.1 (`s:prop:loans`)**:
  - Loan limit ↔ debt bijection `b(L) = L y / (1 - L)`.
  - Characteristic equation `(σ² / 2) w (w + 1) = δ` and unique positive root `w`.
  - Strict concavity, strictly decreasing first derivative, and unique global peak
    for cumulative error in both `δ = 0` (`f0 c b = (b - c) ln (1 / b)`) and
    `δ > 0` (`fDelta c w b = (b - c) (1 - b^w)`), with strict monotonicity on each
    side of the peak.
- **Concrete nonvacuous witnesses**:
  - Power-law reversal witness for Theorem 2.1 (`k = 1, p = 2, R = 1, δ = 0, e = 2`).
  - Worked numerical example for Proposition 5.1 (`y = 3/4, c = 1/4, σ = 1/10, δ = 0`),
    instantiating `prop_5_1_delta_zero_unique_peak` and proving the exact hump-shaped
    comparisons across `L = 50% (b = 3/4)`, `L = 40% (b = 1/2)`, and `L = 1/3 (b = 3/8)`.
  - Positive-hazard witness for Proposition 5.1 (`y = 3/4, c = 1/4, σ = 1, δ = 1, w = 1`),
    with exact unique peak `b* = 5/8`.

**External stochastic inputs (not re-proved here):**
1. The renewal-reward theorem identifying the long-run time-average error with `e T / (T + R)`.
2. Little's law identifying expected active error count with `ν T`.
3. Itô's formula and optional stopping for driftless geometric Brownian motion yielding
   `T = (2 / σ²) ln (1 / b)` (`δ = 0`) and `T_δ = (1 - b^w) / δ` (`δ > 0`).

**Status:** Verified with Lean 4.36 / Mathlib via `lean_slot.sh` (Wave 3 upgraded version:
zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms; all 47 `#print axioms` checks depend only on `[propext, Classical.choice, Quot.sound]`).
-/

namespace Result21

open scoped BigOperators
open Set

/-! ## Section 1: Renewal-Reward Mean Error (Theorem 2.1, `s:thm:ineq`) -/

/-- Mean duration of an active phase with total constant hazard `δ + a e`. -/
noncomputable def meanLife (δ : ℝ) (a : ℝ → ℝ) (e : ℝ) : ℝ :=
  1 / (δ + a e)

/-- Long-run time-average error `M(e) = e / (1 + R (δ + a e))`. -/
noncomputable def meanError (R δ : ℝ) (a : ℝ → ℝ) (e : ℝ) : ℝ :=
  e / (1 + R * (δ + a e))

/-- Cumulative error for a single error without return (`R → ∞`): `e / (δ + a e)`. -/
noncomputable def singleError (δ : ℝ) (a : ℝ → ℝ) (e : ℝ) : ℝ :=
  e / (δ + a e)

/-- Renewal-reward algebraic identity: `e T / (T + R) = e / (1 + R (δ + a e))`. -/
theorem meanError_eq_renewal_reward (R δ : ℝ) (a : ℝ → ℝ) (e : ℝ)
    (hlam : δ + a e ≠ 0) (_hden : 1 + R * (δ + a e) ≠ 0) :
    e * meanLife δ a e / (meanLife δ a e + R) = meanError R δ a e := by
  unfold meanLife meanError
  field_simp [hlam]

/-- Exact derivative of the long-run mean error `M(e)`. -/
theorem hasDerivAt_meanError {R δ e a' : ℝ} {a : ℝ → ℝ}
    (ha : HasDerivAt a a' e) (hden : 1 + R * (δ + a e) ≠ 0) :
    HasDerivAt (meanError R δ a)
      ((1 + R * (δ + a e) - R * e * a') / (1 + R * (δ + a e)) ^ 2) e := by
  have h1 : HasDerivAt (fun x => 1 + R * (δ + a x)) (R * a') e := by
    have hadd : HasDerivAt (fun x => δ + a x) a' e := ha.const_add δ
    have hmul : HasDerivAt (fun x => R * (δ + a x)) (R * a') e := hadd.const_mul R
    exact hmul.const_add 1
  have hdiv : HasDerivAt (fun x => x / (1 + R * (δ + a x)))
      ((1 * (1 + R * (δ + a e)) - e * (R * a')) / (1 + R * (δ + a e)) ^ 2) e :=
    (hasDerivAt_id e).div h1 hden
  unfold meanError
  convert hdiv using 1
  ring

/-- Theorem 2.1 (`s:thm:ineq`), positive direction:
    `M'(e) > 0` iff `1 / R + δ > e * a'(e) - a(e)`. -/
theorem theorem_2_1_pos_iff {R δ e a' : ℝ} {a : ℝ → ℝ}
    (hR : 0 < R) (hden : 0 < 1 + R * (δ + a e)) (ha : HasDerivAt a a' e) :
    0 < deriv (meanError R δ a) e ↔ 1 / R + δ > e * a' - a e := by
  rw [(hasDerivAt_meanError ha hden.ne').deriv]
  have hsq : 0 < (1 + R * (δ + a e)) ^ 2 := sq_pos_of_pos hden
  rw [div_pos_iff_of_pos_right hsq]
  constructor
  · intro h
    have h' : R * (e * a' - a e) < R * (1 / R + δ) := by
      field_simp [hR.ne']
      linarith
    exact lt_of_mul_lt_mul_left h' hR.le
  · intro h
    have h' : R * (e * a' - a e) < R * (1 / R + δ) := mul_lt_mul_of_pos_left h hR
    field_simp [hR.ne'] at h'
    linarith

/-- Theorem 2.1 (`s:thm:ineq`), negative direction:
    `M'(e) < 0` iff `1 / R + δ < e * a'(e) - a(e)`. -/
theorem theorem_2_1_neg_iff {R δ e a' : ℝ} {a : ℝ → ℝ}
    (hR : 0 < R) (hden : 0 < 1 + R * (δ + a e)) (ha : HasDerivAt a a' e) :
    deriv (meanError R δ a) e < 0 ↔ 1 / R + δ < e * a' - a e := by
  rw [(hasDerivAt_meanError ha hden.ne').deriv]
  have hsq : 0 < (1 + R * (δ + a e)) ^ 2 := sq_pos_of_pos hden
  rw [div_neg_iff]
  constructor
  · intro h
    have hnum : 1 + R * (δ + a e) - R * e * a' < 0 := by
      rcases h with ⟨_, hbad⟩ | ⟨hneg, _⟩
      · exact absurd hsq (not_lt.mpr hbad.le)
      · exact hneg
    have h' : R * (1 / R + δ) < R * (e * a' - a e) := by
      field_simp [hR.ne']
      linarith
    exact lt_of_mul_lt_mul_left h' hR.le
  · intro h
    right
    refine ⟨?_, hsq⟩
    have h' : R * (1 / R + δ) < R * (e * a' - a e) := mul_lt_mul_of_pos_left h hR
    field_simp [hR.ne'] at h'
    linarith

/-- Theorem 2.1 (`s:thm:ineq`), boundary equality:
    `M'(e) = 0` iff `1 / R + δ = e * a'(e) - a(e)`. -/
theorem theorem_2_1_zero_iff {R δ e a' : ℝ} {a : ℝ → ℝ}
    (hR : 0 < R) (hden : 0 < 1 + R * (δ + a e)) (ha : HasDerivAt a a' e) :
    deriv (meanError R δ a) e = 0 ↔ 1 / R + δ = e * a' - a e := by
  rw [(hasDerivAt_meanError ha hden.ne').deriv]
  have hsq : (1 + R * (δ + a e)) ^ 2 ≠ 0 := (sq_pos_of_pos hden).ne'
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with hnum | hbad
    · have h' : R * (1 / R + δ) = R * (e * a' - a e) := by
        field_simp [hR.ne']
        linarith
      exact mul_left_cancel₀ hR.ne' h'
    · exact absurd hbad hsq
  · intro h
    left
    have h' : R * (1 / R + δ) = R * (e * a' - a e) := congrArg (R * ·) h
    field_simp [hR.ne'] at h'
    linarith

/-- Exact derivative of the single-error cumulative sum `e / (δ + a e)`. -/
theorem hasDerivAt_singleError {δ e a' : ℝ} {a : ℝ → ℝ}
    (ha : HasDerivAt a a' e) (hlam : δ + a e ≠ 0) :
    HasDerivAt (singleError δ a)
      ((δ + a e - e * a') / (δ + a e) ^ 2) e := by
  have hden : HasDerivAt (fun x => δ + a x) a' e := ha.const_add δ
  have hdiv : HasDerivAt (fun x => x / (δ + a x))
      ((1 * (δ + a e) - e * a') / (δ + a e) ^ 2) e :=
    (hasDerivAt_id e).div hden hlam
  unfold singleError
  convert hdiv using 1
  ring

/-- Single-error limit (`R → ∞`): positive derivative iff `δ > e * a'(e) - a(e)`. -/
theorem singleError_pos_iff {δ e a' : ℝ} {a : ℝ → ℝ}
    (hlam : 0 < δ + a e) (ha : HasDerivAt a a' e) :
    0 < deriv (singleError δ a) e ↔ δ > e * a' - a e := by
  rw [(hasDerivAt_singleError ha hlam.ne').deriv]
  rw [div_pos_iff_of_pos_right (sq_pos_of_pos hlam)]
  constructor <;> intro h <;> linarith

/-- Single-error limit (`R → ∞`): negative derivative iff `δ < e * a'(e) - a(e)`. -/
theorem singleError_neg_iff {δ e a' : ℝ} {a : ℝ → ℝ}
    (hlam : 0 < δ + a e) (ha : HasDerivAt a a' e) :
    deriv (singleError δ a) e < 0 ↔ δ < e * a' - a e := by
  rw [(hasDerivAt_singleError ha hlam.ne').deriv]
  have hsq : 0 < (δ + a e) ^ 2 := sq_pos_of_pos hlam
  rw [div_neg_iff]
  constructor
  · intro h
    rcases h with ⟨_, hbad⟩ | ⟨hneg, _⟩
    · exact absurd hsq (not_lt.mpr hbad.le)
    · linarith
  · intro h
    right
    exact ⟨by linarith, hsq⟩

/-- Power-law self-ending hazard `a(e) = k * e^p`. -/
noncomputable def powerHazard (k p : ℝ) (e : ℝ) : ℝ :=
  k * e ^ p

/-- Derivative of `powerHazard k p` at any `e > 0`. -/
theorem hasDerivAt_powerHazard {k p e : ℝ} (he : 0 < e) :
    HasDerivAt (powerHazard k p) (k * (p * e ^ (p - 1))) e := by
  unfold powerHazard
  exact (Real.hasDerivAt_rpow_const (Or.inl he.ne')).const_mul k

/-- Power-law identity: `e * a'(e) - a(e) = (p - 1) * a(e)`. -/
theorem powerHazard_elasticity {k p e : ℝ} (he : 0 < e) :
    e * (k * (p * e ^ (p - 1))) - powerHazard k p e = (p - 1) * powerHazard k p e := by
  unfold powerHazard
  have hpow : e * e ^ (p - 1) = e ^ p := by
    calc
      e * e ^ (p - 1) = e ^ (1 : ℝ) * e ^ (p - 1) := by rw [Real.rpow_one]
      _ = e ^ ((1 : ℝ) + (p - 1)) := by rw [← Real.rpow_add he]
      _ = e ^ p := by ring_nf
  calc
    e * (k * (p * e ^ (p - 1))) - k * e ^ p
        = k * p * (e * e ^ (p - 1)) - k * e ^ p := by ring
    _ = k * p * e ^ p - k * e ^ p := by rw [hpow]
    _ = (p - 1) * (k * e ^ p) := by ring

/-- When `p ≤ 1` and `k ≥ 0`, a power-law hazard satisfies `e * a'(e) - a(e) ≤ 0`. -/
theorem powerHazard_rhs_nonpos {k p e : ℝ} (he : 0 < e) (hk : 0 ≤ k) (hp : p ≤ 1) :
    e * (k * (p * e ^ (p - 1))) - powerHazard k p e ≤ 0 := by
  rw [powerHazard_elasticity he]
  have ha : 0 ≤ powerHazard k p e := mul_nonneg hk (Real.rpow_pos_of_pos he p).le
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ha

/-- Corollary of Theorem 2.1: for any linear or sublinear power law (`p ≤ 1`),
    shrinking `e` always strictly lowers long-run mean error. -/
theorem theorem_2_1_power_law_safe {R δ k p e : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hk : 0 ≤ k) (hp : p ≤ 1) (he : 0 < e) :
    0 < deriv (meanError R δ (powerHazard k p)) e := by
  have ha_nonneg : 0 ≤ powerHazard k p e := mul_nonneg hk (Real.rpow_pos_of_pos he p).le
  have hden : 0 < 1 + R * (δ + powerHazard k p e) := by
    have : 0 ≤ R * (δ + powerHazard k p e) := mul_nonneg hR.le (add_nonneg hδ ha_nonneg)
    linarith
  rw [theorem_2_1_pos_iff hR hden (hasDerivAt_powerHazard he)]
  have hrhs := powerHazard_rhs_nonpos he hk hp
  have hlhs : 0 < 1 / R + δ := by
    have : 0 < 1 / R := one_div_pos.mpr hR
    linarith
  linarith

/-- General corollary of Theorem 2.1: for any hazard `a(e)` rising proportionally or more
    slowly (`e * a'(e) ≤ a(e)`), shrinking `e` strictly lowers long-run mean error. -/
theorem theorem_2_1_safe_of_elasticity_nonpos {R δ e a' : ℝ} {a : ℝ → ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hden : 0 < 1 + R * (δ + a e))
    (ha : HasDerivAt a a' e) (hel : e * a' - a e ≤ 0) :
    0 < deriv (meanError R δ a) e := by
  rw [theorem_2_1_pos_iff hR hden ha]
  have hlhs : 0 < 1 / R + δ := by
    have : 0 < 1 / R := one_div_pos.mpr hR
    linarith
  linarith

/-! ## Section 2: Discrete Steps and Variants (Proposition 2.2, `s:prop:variants`) -/

/-- Proposition 2.2(i): Finite-step comparison for a single error without return. -/
theorem finite_step_singleError_iff {δ e₁ e₂ : ℝ} {a : ℝ → ℝ}
    (he : e₁ < e₂) (hlam₁ : 0 < δ + a e₁) (hlam₂ : 0 < δ + a e₂) :
    singleError δ a e₁ < singleError δ a e₂ ↔
      δ > (e₁ * a e₂ - e₂ * a e₁) / (e₂ - e₁) := by
  unfold singleError
  have hdiff : 0 < e₂ - e₁ := by linarith
  rw [div_lt_div_iff₀ hlam₁ hlam₂]
  constructor
  · intro h
    rw [gt_iff_lt, div_lt_iff₀ hdiff]
    linarith
  · intro h
    rw [gt_iff_lt, div_lt_iff₀ hdiff] at h
    linarith

/-- Proposition 2.2(ii): Learning from ends with permanent-exit probability `x ∈ (0, 1]`. -/
theorem learning_from_ends_tsum {e T x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (∑' k : ℕ, (e * T) * (1 - x) ^ k) = e * T / x := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by linarith) (by linarith)]
  ring

/-- Proposition 2.2(ii): Dividing by `x > 0` preserves strict comparisons. -/
theorem learning_from_ends_lt_iff {e₁ T₁ e₂ T₂ x : ℝ} (hx : 0 < x) :
    e₁ * T₁ / x < e₂ * T₂ / x ↔ e₁ * T₁ < e₂ * T₂ :=
  div_lt_div_iff_of_pos_right hx

/-- Proposition 2.2(iii): Derivative of mean error with size-dependent pause `R(e)`. -/
theorem hasDerivAt_meanError_sizeDepPause {δ e a' R' : ℝ} {a R : ℝ → ℝ}
    (ha : HasDerivAt a a' e) (hR : HasDerivAt R R' e)
    (hden : 1 + R e * (δ + a e) ≠ 0) :
    HasDerivAt (fun x => x / (1 + R x * (δ + a x)))
      ((1 + R e * (δ + a e) - e * (R' * (δ + a e) + R e * a')) /
        (1 + R e * (δ + a e)) ^ 2) e := by
  have hadd : HasDerivAt (fun x => δ + a x) a' e := ha.const_add δ
  have hprod : HasDerivAt (fun x => R x * (δ + a x)) (R' * (δ + a e) + R e * a') e :=
    hR.mul hadd
  have hd : HasDerivAt (fun x => 1 + R x * (δ + a x)) (R' * (δ + a e) + R e * a') e :=
    hprod.const_add 1
  have hdiv : HasDerivAt (fun x => x / (1 + R x * (δ + a x)))
      ((1 * (1 + R e * (δ + a e)) - e * (R' * (δ + a e) + R e * a')) /
        (1 + R e * (δ + a e)) ^ 2) e :=
    (hasDerivAt_id e).div hd hden
  convert hdiv using 1
  ring

/-- Proposition 2.2(iii): Size-dependent pause threshold inequality. -/
theorem theorem_2_2_iii_pos_iff {δ e a' R' : ℝ} {a R : ℝ → ℝ}
    (hRe : 0 < R e) (hden : 0 < 1 + R e * (δ + a e))
    (ha : HasDerivAt a a' e) (hR : HasDerivAt R R' e) :
    0 < deriv (fun x => x / (1 + R x * (δ + a x))) e ↔
      1 / R e + δ > e * a' - a e + e * (R' / R e) * (δ + a e) := by
  rw [(hasDerivAt_meanError_sizeDepPause ha hR hden.ne').deriv]
  rw [div_pos_iff_of_pos_right (sq_pos_of_pos hden)]
  constructor
  · intro h
    have h' : R e * (e * a' - a e + e * (R' / R e) * (δ + a e)) < R e * (1 / R e + δ) := by
      field_simp [hRe.ne']
      linarith
    exact lt_of_mul_lt_mul_left h' hRe.le
  · intro h
    have h' : R e * (e * a' - a e + e * (R' / R e) * (δ + a e)) < R e * (1 / R e + δ) :=
      mul_lt_mul_of_pos_left h hRe
    field_simp [hRe.ne'] at h'
    linarith

/-- Proposition 2.2(iv): Derivative with respect to `δ` when `e(δ) = h / δ` (foreseen sure end). -/
theorem hasDerivAt_meanError_foreseen {h R δ a' : ℝ} {a : ℝ → ℝ}
    (hδ : δ ≠ 0) (ha : HasDerivAt a a' (h / δ))
    (hden : 1 + R * (δ + a (h / δ)) ≠ 0) :
    HasDerivAt (fun d => (h / d) / (1 + R * (d + a (h / d))))
      (-((h / δ) * (1 + R * (2 * δ + a (h / δ) - (h / δ) * a'))) /
        (δ * (1 + R * (δ + a (h / δ))) ^ 2)) δ := by
  have he : HasDerivAt (fun d => h / d) (-(h / δ ^ 2)) δ := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hδ).const_mul h
  have hac : HasDerivAt (fun d => a (h / d)) (a' * (-(h / δ ^ 2))) δ :=
    ha.comp δ he
  have hsum : HasDerivAt (fun d => d + a (h / d)) (1 + a' * (-(h / δ ^ 2))) δ :=
    (hasDerivAt_id δ).add hac
  have hmul : HasDerivAt (fun d => R * (d + a (h / d))) (R * (1 + a' * (-(h / δ ^ 2)))) δ :=
    hsum.const_mul R
  have h1 : HasDerivAt (fun d => 1 + R * (d + a (h / d))) (R * (1 + a' * (-(h / δ ^ 2)))) δ :=
    hmul.const_add 1
  have hdiv := he.div h1 hden
  convert hdiv using 1
  field_simp [hδ, hden]
  ring

/-- Proposition 2.2(iv): Raising `δ` slightly lowers `M` iff `1 / R + 2 δ > e * a'(e) - a(e)`. -/
theorem theorem_2_2_iv_neg_iff {h R δ a' : ℝ} {a : ℝ → ℝ}
    (hh : 0 < h) (hR : 0 < R) (hδ : 0 < δ)
    (ha : HasDerivAt a a' (h / δ)) (hden : 0 < 1 + R * (δ + a (h / δ))) :
    deriv (fun d => (h / d) / (1 + R * (d + a (h / d)))) δ < 0 ↔
      1 / R + 2 * δ > (h / δ) * a' - a (h / δ) := by
  rw [(hasDerivAt_meanError_foreseen hδ.ne' ha hden.ne').deriv]
  set e := h / δ
  have he_pos : 0 < e := div_pos hh hδ
  have hd_pos : 0 < δ * (1 + R * (δ + a e)) ^ 2 := mul_pos hδ (sq_pos_of_pos hden)
  rw [div_neg_iff]
  constructor
  · intro hcmp
    have hnum : -(e * (1 + R * (2 * δ + a e - e * a'))) < 0 := by
      rcases hcmp with ⟨_, hbad⟩ | ⟨hneg, _⟩
      · exact absurd hd_pos (not_lt.mpr hbad.le)
      · exact hneg
    have hpos : 0 < 1 + R * (2 * δ + a e - e * a') := by
      have : 0 < e * (1 + R * (2 * δ + a e - e * a')) := by linarith
      exact pos_of_mul_pos_right this he_pos.le
    have h' : R * (e * a' - a e) < R * (1 / R + 2 * δ) := by
      field_simp [hR.ne']
      linarith
    exact lt_of_mul_lt_mul_left h' hR.le
  · intro hcmp
    right
    refine ⟨?_, hd_pos⟩
    have h' : R * (e * a' - a e) < R * (1 / R + 2 * δ) := mul_lt_mul_of_pos_left hcmp hR
    field_simp [hR.ne'] at h'
    have hpos : 0 < 1 + R * (2 * δ + a e - e * a') := by linarith
    have : 0 < e * (1 + R * (2 * δ + a e - e * a')) := mul_pos he_pos hpos
    linarith

/-- Proposition 2.2(v): Concurrent errors scale expected total error by `ν > 0`. -/
theorem concurrent_errors_lt_iff {ν e₁ T₁ e₂ T₂ : ℝ} (hν : 0 < ν) :
    ν * (e₁ * T₁) < ν * (e₂ * T₂) ↔ e₁ * T₁ < e₂ * T₂ :=
  mul_lt_mul_iff_of_pos_left hν

/-! ## Section 3: Leveraged Buyers (Proposition 5.1, `s:prop:loans`) -/

/-- Debt `b` as a function of buyer equity `y` and loan-to-value limit `L`. -/
noncomputable def loanOfLimit (y L : ℝ) : ℝ :=
  L * y / (1 - L)

/-- Loan-to-value limit `L` as a function of buyer equity `y` and debt `b`. -/
noncomputable def limitOfLoan (y b : ℝ) : ℝ :=
  b / (y + b)

/-- `loanOfLimit y` is strictly increasing on `(-∞, 1)` for `y > 0`. -/
theorem loanOfLimit_strictMonoOn {y : ℝ} (hy : 0 < y) :
    StrictMonoOn (loanOfLimit y) (Set.Iio 1) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  unfold loanOfLimit
  have h1 : 0 < 1 - L₁ := by linarith [hL₁.out]
  have h2 : 0 < 1 - L₂ := by linarith [hL₂.out]
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- Inverse identity: `limitOfLoan y (loanOfLimit y L) = L`. -/
theorem limitOfLoan_loanOfLimit {y L : ℝ} (hy : y ≠ 0) (hL : 1 - L ≠ 0) :
    limitOfLoan y (loanOfLimit y L) = L := by
  unfold limitOfLoan loanOfLimit
  field_simp [hy, hL]
  ring

/-- Inverse identity: `loanOfLimit y (limitOfLoan y b) = b`. -/
theorem loanOfLimit_limitOfLoan {y b : ℝ} (hy : y ≠ 0) (hsum : y + b ≠ 0) :
    loanOfLimit y (limitOfLoan y b) = b := by
  unfold loanOfLimit limitOfLoan
  field_simp [hy, hsum]
  ring

/-- Positive root `w = -1/2 + √(1/4 + 2δ/σ²)` of `(σ²/2) w (w + 1) = δ`. -/
noncomputable def charRoot (σ δ : ℝ) : ℝ :=
  -(1 / 2) + Real.sqrt (1 / 4 + 2 * δ / σ ^ 2)

/-- `charRoot σ δ > 0` for `σ > 0` and `δ > 0`. -/
theorem charRoot_pos {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    0 < charRoot σ δ := by
  unfold charRoot
  have hfrac : 0 < 2 * δ / σ ^ 2 := div_pos (by linarith) (sq_pos_of_pos hσ)
  have hlt : (1 / 2 : ℝ) < Real.sqrt (1 / 4 + 2 * δ / σ ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  linarith

/-- `charRoot σ δ` satisfies the characteristic equation `(σ²/2) w (w + 1) = δ`. -/
theorem charRoot_spec {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    (σ ^ 2 / 2) * charRoot σ δ * (charRoot σ δ + 1) = δ := by
  unfold charRoot
  have hnonneg : 0 ≤ (1 / 4 : ℝ) + 2 * δ / σ ^ 2 := by
    have : 0 ≤ 2 * δ / σ ^ 2 := div_nonneg (by linarith) (sq_nonneg σ)
    linarith
  have hsq : Real.sqrt (1 / 4 + 2 * δ / σ ^ 2) ^ 2 = 1 / 4 + 2 * δ / σ ^ 2 :=
    Real.sq_sqrt hnonneg
  have hprod : (-(1 / 2) + Real.sqrt (1 / 4 + 2 * δ / σ ^ 2)) *
      (-(1 / 2) + Real.sqrt (1 / 4 + 2 * δ / σ ^ 2) + 1) = 2 * δ / σ ^ 2 := by
    nlinarith [hsq]
  calc
    (σ ^ 2 / 2) * (-(1 / 2) + Real.sqrt (1 / 4 + 2 * δ / σ ^ 2)) *
        (-(1 / 2) + Real.sqrt (1 / 4 + 2 * δ / σ ^ 2) + 1)
        = (σ ^ 2 / 2) * ((-(1 / 2) + Real.sqrt (1 / 4 + 2 * δ / σ ^ 2)) *
            (-(1 / 2) + Real.sqrt (1 / 4 + 2 * δ / σ ^ 2) + 1)) := by ring
    _ = (σ ^ 2 / 2) * (2 * δ / σ ^ 2) := by rw [hprod]
    _ = δ := by field_simp [hσ.ne']

/-- Uniqueness of the positive root of `(σ²/2) w (w + 1) = δ`. -/
theorem charRoot_unique_pos {σ δ w : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hw : 0 < w) (heq : (σ ^ 2 / 2) * w * (w + 1) = δ) :
    w = charRoot σ δ := by
  have hspec := charRoot_spec hσ hδ
  have hw' := charRoot_pos hσ hδ
  have hfactor : (σ ^ 2 / 2) * (w - charRoot σ δ) * (w + charRoot σ δ + 1) = 0 := by
    linarith
  have hσ2 : σ ^ 2 / 2 ≠ 0 := (div_pos (sq_pos_of_pos hσ) (by norm_num)).ne'
  have hsum : w + charRoot σ δ + 1 ≠ 0 := by linarith
  rcases mul_eq_zero.mp hfactor with hleft | hbad
  · rcases mul_eq_zero.mp hleft with hbad2 | hdiff
    · exact absurd hbad2 hσ2
    · linarith
  · exact absurd hbad hsum

/-- Mean default time for `δ = 0`: `T(b) = (2 / σ²) ln (1 / b)`. -/
noncomputable def defaultMeanLife (σ b : ℝ) : ℝ :=
  (2 / σ ^ 2) * Real.log (1 / b)

/-- Mean life for `δ > 0`: `T_δ(b) = (1 - b^w) / δ`. -/
noncomputable def defaultMeanLifeDelta (w δ b : ℝ) : ℝ :=
  (1 - b ^ w) / δ

/-! ### Case `δ = 0`: `f0 c b = (b - c) * ln (1 / b)` -/

/-- Scaled cumulative error for `δ = 0`, with `c = 1 - y`. -/
noncomputable def f0 (c b : ℝ) : ℝ :=
  (b - c) * Real.log (1 / b)

/-- First derivative of `f0 c`: `ln (1 / b) - (1 - c / b)`. -/
noncomputable def f0' (c b : ℝ) : ℝ :=
  Real.log (1 / b) - (1 - c / b)

/-- Second derivative of `f0 c`: `-1 / b - c / b²`. -/
noncomputable def f0'' (c b : ℝ) : ℝ :=
  -(1 / b) - c / b ^ 2

theorem f0_eq_neg_log (c b : ℝ) : f0 c b = -(b - c) * Real.log b := by
  unfold f0
  rw [one_div, Real.log_inv]
  ring

theorem f0'_eq_neg_log (c b : ℝ) : f0' c b = -Real.log b - 1 + c / b := by
  unfold f0'
  rw [one_div, Real.log_inv]
  ring

theorem hasDerivAt_f0 {c b : ℝ} (hb : 0 < b) : HasDerivAt (f0 c) (f0' c b) b := by
  have hfun : f0 c = fun x => -(x - c) * Real.log x := funext (f0_eq_neg_log c)
  rw [hfun, f0'_eq_neg_log]
  have hlin : HasDerivAt (fun x => -(x - c)) (-1) b := ((hasDerivAt_id b).sub_const c).neg
  have hlog : HasDerivAt Real.log b⁻¹ b := Real.hasDerivAt_log hb.ne'
  convert hlin.mul hlog using 1
  field_simp [hb.ne']
  ring

theorem hasDerivAt_f0' {c b : ℝ} (hb : 0 < b) : HasDerivAt (f0' c) (f0'' c b) b := by
  have hfun : f0' c = fun x => -Real.log x - 1 + c / x := funext (f0'_eq_neg_log c)
  rw [hfun]
  unfold f0''
  have h1 : HasDerivAt (fun x => -Real.log x - 1) (-b⁻¹) b :=
    ((Real.hasDerivAt_log hb.ne').neg).sub_const 1
  have h2 : HasDerivAt (fun x => c / x) (-(c / b ^ 2)) b := by
    have hinv := (hasDerivAt_inv hb.ne').const_mul c
    convert hinv using 1
    · funext x; ring
    · ring
  convert h1.add h2 using 1
  field_simp [hb.ne']
  ring

theorem f0''_neg {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b) : f0'' c b < 0 := by
  unfold f0''
  have h1 : 0 < 1 / b := one_div_pos.mpr hb
  have h2 : 0 ≤ c / b ^ 2 := div_nonneg hc (sq_nonneg b)
  linarith

theorem f0'_strictAntiOn {c : ℝ} (hc : 0 ≤ c) : StrictAntiOn (f0' c) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro b hb
    exact (hasDerivAt_f0' hb).continuousAt.continuousWithinAt
  · intro b hb
    have hb' : 0 < b := by simpa [interior_Ioi] using hb
    rw [(hasDerivAt_f0' hb').deriv]
    exact f0''_neg hc hb'

theorem f0_strictConcaveOn {c : ℝ} (hc : 0 ≤ c) : StrictConcaveOn ℝ (Set.Ioi 0) (f0 c) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ioi 0)
  · intro b hb
    exact (hasDerivAt_f0 hb).continuousAt.continuousWithinAt
  · intro b hb
    have hb' : 0 < b := by simpa [interior_Ioi] using hb
    have hderiv_eq : deriv (f0 c) =ᶠ[nhds b] f0' c := by
      filter_upwards [eventually_gt_nhds hb'] with x hx
      exact (hasDerivAt_f0 hx).deriv
    have hd2 : HasDerivAt (deriv (f0 c)) (f0'' c b) b :=
      (hasDerivAt_f0' hb').congr_of_eventuallyEq hderiv_eq
    change deriv (deriv (f0 c)) b < 0
    rw [hd2.deriv]
    exact f0''_neg hc hb'

/-- Proposition 5.1(ii) (`s:prop:loans`), `δ = 0`:
    For `0 < c < 1` (i.e. `0 < y < 1`), `f0 c` has a unique peak `b* ∈ (c, 1)` solving
    `ln (1 / b*) = 1 - c / b*`, is strictly increasing on `[c, b*]`, strictly decreasing
    on `[b*, 1]`, and uniquely maximized at `b*` on `[c, 1]`. -/
theorem prop_5_1_delta_zero_unique_peak {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃! bstar : ℝ,
      bstar ∈ Set.Ioo c 1 ∧
      f0' c bstar = 0 ∧
      StrictMonoOn (f0 c) (Set.Icc c bstar) ∧
      StrictAntiOn (f0 c) (Set.Icc bstar 1) ∧
      ∀ b ∈ Set.Icc c 1, b ≠ bstar → f0 c b < f0 c bstar := by
  have hcont_f0' : ContinuousOn (f0' c) (Set.Icc c 1) := by
    intro b hb
    exact (hasDerivAt_f0' (lt_of_lt_of_le hc0 hb.1)).continuousAt.continuousWithinAt
  have hfc_pos : 0 < f0' c c := by
    unfold f0'
    rw [div_self hc0.ne', sub_self, sub_zero]
    exact Real.log_pos (by rw [one_lt_div hc0]; exact hc1)
  have hf1_neg : f0' c 1 < 0 := by
    unfold f0'
    simp [Real.log_one]
    linarith
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (f0' c 1) (f0' c c) := ⟨hf1_neg.le, hfc_pos.le⟩
  obtain ⟨bstar, hbstar_mem, hbstar_zero⟩ := intermediate_value_Icc' hc1.le hcont_f0' hzero_mem
  have hbstar_pos : 0 < bstar := lt_of_lt_of_le hc0 hbstar_mem.1
  have hbstar_gt : c < bstar := by
    refine lt_of_le_of_ne hbstar_mem.1 ?_
    intro heq
    rw [← heq] at hbstar_zero
    linarith
  have hbstar_lt : bstar < 1 := by
    refine lt_of_le_of_ne hbstar_mem.2 ?_
    intro heq
    rw [heq] at hbstar_zero
    linarith
  have hmono : StrictMonoOn (f0 c) (Set.Icc c bstar) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc c bstar)
    · intro b hb
      exact (hasDerivAt_f0 (lt_of_lt_of_le hc0 hb.1)).continuousAt.continuousWithinAt
    · intro b hb
      have hb' : b ∈ Set.Ioo c bstar := by simpa [interior_Icc] using hb
      have hb_pos : 0 < b := lt_trans hc0 hb'.1
      rw [(hasDerivAt_f0 hb_pos).deriv, ← hbstar_zero]
      exact f0'_strictAntiOn hc0.le hb_pos hbstar_pos hb'.2
  have hanti : StrictAntiOn (f0 c) (Set.Icc bstar 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc bstar 1)
    · intro b hb
      exact (hasDerivAt_f0 (lt_of_lt_of_le hbstar_pos hb.1)).continuousAt.continuousWithinAt
    · intro b hb
      have hb' : b ∈ Set.Ioo bstar 1 := by simpa [interior_Icc] using hb
      have hb_pos : 0 < b := lt_trans hbstar_pos hb'.1
      rw [(hasDerivAt_f0 hb_pos).deriv, ← hbstar_zero]
      exact f0'_strictAntiOn hc0.le hbstar_pos hb_pos hb'.1
  have hmax : ∀ b ∈ Set.Icc c 1, b ≠ bstar → f0 c b < f0 c bstar := by
    intro b hb hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hb.1, hlt.le⟩ ⟨hbstar_gt.le, le_rfl⟩ hlt
    · exact hanti ⟨le_rfl, hbstar_lt.le⟩ ⟨hgt.le, hb.2⟩ hgt
  refine ⟨bstar, ⟨⟨hbstar_gt, hbstar_lt⟩, hbstar_zero, hmono, hanti, hmax⟩, ?_⟩
  intro b' hb'
  by_contra hne
  have h1 := hmax b' ⟨hb'.1.1.le, hb'.1.2.le⟩ hne
  have h2 := hb'.2.2.2.2 bstar ⟨hbstar_gt.le, hbstar_lt.le⟩ (Ne.symm hne)
  linarith

/-- Proposition 5.1(ii) (`s:prop:loans`), boundary case `c = 0` (`y = 1`), `δ = 0`:
    `f0 0 b = b * ln (1 / b)` has a unique peak at `b* = exp (-1) ∈ (0, 1)`, is strictly
    increasing on `(0, exp (-1)]`, strictly decreasing on `[exp (-1), 1]`, and uniquely
    maximized at `exp (-1)` on `[0, 1]`. -/
theorem prop_5_1_delta_zero_c_zero_unique_peak :
    ∃! bstar : ℝ,
      bstar = Real.exp (-1) ∧
      bstar ∈ Set.Ioo (0 : ℝ) 1 ∧
      f0' 0 bstar = 0 ∧
      StrictMonoOn (f0 0) (Set.Ioc 0 bstar) ∧
      StrictAntiOn (f0 0) (Set.Icc bstar 1) ∧
      ∀ b ∈ Set.Icc (0 : ℝ) 1, b ≠ bstar → f0 0 b < f0 0 bstar := by
  set bstar : ℝ := Real.exp (-1)
  have hbstar_pos : 0 < bstar := Real.exp_pos (-1)
  have hbstar_lt : bstar < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hbstar_zero : f0' 0 bstar = 0 := by
    unfold f0'
    rw [zero_div, sub_zero, one_div, Real.log_inv, Real.log_exp]
    ring
  have hf0_bstar_pos : 0 < f0 0 bstar := by
    unfold f0
    rw [sub_zero, one_div, Real.log_inv, Real.log_exp]
    linarith
  have hmono : StrictMonoOn (f0 0) (Set.Ioc 0 bstar) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 bstar)
    · intro b hb
      exact (hasDerivAt_f0 hb.1).continuousAt.continuousWithinAt
    · intro b hb
      have hb' : b ∈ Set.Ioo 0 bstar := by simpa [interior_Ioc] using hb
      rw [(hasDerivAt_f0 hb'.1).deriv]
      exact lt_of_eq_of_lt hbstar_zero.symm (f0'_strictAntiOn le_rfl hb'.1 hbstar_pos hb'.2)
  have hanti : StrictAntiOn (f0 0) (Set.Icc bstar 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc bstar 1)
    · intro b hb
      exact (hasDerivAt_f0 (lt_of_lt_of_le hbstar_pos hb.1)).continuousAt.continuousWithinAt
    · intro b hb
      have hb' : b ∈ Set.Ioo bstar 1 := by simpa [interior_Icc] using hb
      have hb_pos : 0 < b := lt_trans hbstar_pos hb'.1
      rw [(hasDerivAt_f0 hb_pos).deriv]
      exact lt_of_lt_of_eq (f0'_strictAntiOn le_rfl hbstar_pos hb_pos hb'.1) hbstar_zero
  have hmax : ∀ b ∈ Set.Icc (0 : ℝ) 1, b ≠ bstar → f0 0 b < f0 0 bstar := by
    intro b hb hne
    rcases eq_or_lt_of_le hb.1 with rfl | hb_pos
    · unfold f0
      rw [sub_self, zero_mul]
      exact hf0_bstar_pos
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmono ⟨hb_pos, hlt.le⟩ ⟨hbstar_pos, le_rfl⟩ hlt
      · exact hanti ⟨le_rfl, hbstar_lt.le⟩ ⟨hgt.le, hb.2⟩ hgt
  refine ⟨bstar, ⟨rfl, ⟨hbstar_pos, hbstar_lt⟩, hbstar_zero, hmono, hanti, hmax⟩, ?_⟩
  intro b' hb'
  exact hb'.1

/-! ### Case `δ > 0`: `fDelta c w b = (b - c) * (1 - b^w)` -/

/-- Scaled cumulative error for `δ > 0`, with `c = 1 - y` and characteristic root `w > 0`. -/
noncomputable def fDelta (c w b : ℝ) : ℝ :=
  (b - c) * (1 - b ^ w)

/-- First derivative of `fDelta c w`. -/
noncomputable def fDelta' (c w b : ℝ) : ℝ :=
  1 - (w + 1) * b ^ w + w * c * b ^ (w - 1)

/-- Second derivative of `fDelta c w`. -/
noncomputable def fDelta'' (c w b : ℝ) : ℝ :=
  -w * b ^ (w - 2) * ((w + 1) * b - (w - 1) * c)

theorem hasDerivAt_fDelta {c w b : ℝ} (hb : 0 < b) :
    HasDerivAt (fDelta c w) (fDelta' c w b) b := by
  unfold fDelta fDelta'
  have h1 : HasDerivAt (fun x => x - c) 1 b := (hasDerivAt_id b).sub_const c
  have h2 : HasDerivAt (fun x => 1 - x ^ w) (-(w * b ^ (w - 1))) b := by
    have hr : HasDerivAt (fun x => x ^ w) (w * b ^ (w - 1)) b :=
      Real.hasDerivAt_rpow_const (Or.inl hb.ne')
    exact hr.const_sub 1
  have hmul := h1.mul h2
  convert hmul using 1
  have hpow : b * b ^ (w - 1) = b ^ w := by
    calc
      b * b ^ (w - 1) = b ^ (1 : ℝ) * b ^ (w - 1) := by rw [Real.rpow_one]
      _ = b ^ ((1 : ℝ) + (w - 1)) := by rw [← Real.rpow_add hb]
      _ = b ^ w := by ring_nf
  calc
    1 - (w + 1) * b ^ w + w * c * b ^ (w - 1)
        = 1 - b ^ w - w * b ^ w + w * c * b ^ (w - 1) := by ring
    _ = 1 - b ^ w - w * (b * b ^ (w - 1)) + w * c * b ^ (w - 1) := by rw [hpow]
    _ = 1 * (1 - b ^ w) + (b - c) * -(w * b ^ (w - 1)) := by ring

theorem hasDerivAt_fDelta' {c w b : ℝ} (hb : 0 < b) :
    HasDerivAt (fDelta' c w) (fDelta'' c w b) b := by
  unfold fDelta' fDelta''
  have h1 : HasDerivAt (fun x => 1 - (w + 1) * x ^ w)
      (-((w + 1) * (w * b ^ (w - 1)))) b := by
    have hr : HasDerivAt (fun x => x ^ w) (w * b ^ (w - 1)) b :=
      Real.hasDerivAt_rpow_const (Or.inl hb.ne')
    exact (hr.const_mul (w + 1)).const_sub 1
  have h2 : HasDerivAt (fun x => w * c * x ^ (w - 1))
      (w * c * ((w - 1) * b ^ ((w - 1) - 1))) b := by
    have hr : HasDerivAt (fun x => x ^ (w - 1)) ((w - 1) * b ^ ((w - 1) - 1)) b :=
      Real.hasDerivAt_rpow_const (Or.inl hb.ne')
    exact hr.const_mul (w * c)
  convert h1.add h2 using 1
  have hpow : b * b ^ (w - 2) = b ^ (w - 1) := by
    calc
      b * b ^ (w - 2) = b ^ (1 : ℝ) * b ^ (w - 2) := by rw [Real.rpow_one]
      _ = b ^ ((1 : ℝ) + (w - 2)) := by rw [← Real.rpow_add hb]
      _ = b ^ (w - 1) := by ring_nf
  have hsub : (w - 1) - 1 = w - 2 := by ring
  rw [hsub]
  calc
    -w * b ^ (w - 2) * ((w + 1) * b - (w - 1) * c)
        = -w * (w + 1) * (b * b ^ (w - 2)) + w * c * ((w - 1) * b ^ (w - 2)) := by ring
    _ = -w * (w + 1) * b ^ (w - 1) + w * c * ((w - 1) * b ^ (w - 2)) := by rw [hpow]
    _ = -((w + 1) * (w * b ^ (w - 1))) + w * c * ((w - 1) * b ^ (w - 2)) := by ring

theorem fDelta''_neg {c w b : ℝ} (hc : 0 ≤ c) (hw : 0 < w) (hcb : c < b) :
    fDelta'' c w b < 0 := by
  unfold fDelta''
  have hb : 0 < b := lt_of_le_of_lt hc hcb
  have hbr : 0 < (w + 1) * b - (w - 1) * c := by
    have : (w + 1) * b - (w - 1) * c = (w + 1) * (b - c) + 2 * c := by ring
    rw [this]
    have h1 : 0 < (w + 1) * (b - c) := mul_pos (by linarith) (by linarith)
    linarith
  have hpow : 0 < b ^ (w - 2) := Real.rpow_pos_of_pos hb (w - 2)
  have hpos : 0 < w * b ^ (w - 2) * ((w + 1) * b - (w - 1) * c) :=
    mul_pos (mul_pos hw hpow) hbr
  linarith

theorem fDelta'_strictAntiOn {c w : ℝ} (hc : 0 ≤ c) (hw : 0 < w) :
    StrictAntiOn (fDelta' c w) (Set.Ioi c) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi c)
  · intro b hb
    exact (hasDerivAt_fDelta' (lt_of_le_of_lt hc hb)).continuousAt.continuousWithinAt
  · intro b hb
    have hb' : c < b := by simpa [interior_Ioi] using hb
    have hb_pos : 0 < b := lt_of_le_of_lt hc hb'
    rw [(hasDerivAt_fDelta' hb_pos).deriv]
    exact fDelta''_neg hc hw hb'

theorem fDelta_strictConcaveOn {c w : ℝ} (hc : 0 ≤ c) (hw : 0 < w) :
    StrictConcaveOn ℝ (Set.Ioi c) (fDelta c w) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ioi c)
  · intro b hb
    exact (hasDerivAt_fDelta (lt_of_le_of_lt hc hb)).continuousAt.continuousWithinAt
  · intro b hb
    have hb' : c < b := by simpa [interior_Ioi] using hb
    have hb_pos : 0 < b := lt_of_le_of_lt hc hb'
    have hderiv_eq : deriv (fDelta c w) =ᶠ[nhds b] fDelta' c w := by
      filter_upwards [eventually_gt_nhds hb_pos] with x hx
      exact (hasDerivAt_fDelta hx).deriv
    have hd2 : HasDerivAt (deriv (fDelta c w)) (fDelta'' c w b) b :=
      (hasDerivAt_fDelta' hb_pos).congr_of_eventuallyEq hderiv_eq
    change deriv (deriv (fDelta c w)) b < 0
    rw [hd2.deriv]
    exact fDelta''_neg hc hw hb'

/-- Proposition 5.1(iii) (`s:prop:loans`), `δ > 0`:
    For `0 < c < 1` and `w > 0`, `fDelta c w` has a unique peak `b* ∈ (c, 1)`,
    is strictly increasing on `[c, b*]`, strictly decreasing on `[b*, 1]`,
    and uniquely maximized at `b*` on `[c, 1]`. -/
theorem prop_5_1_delta_pos_unique_peak {c w : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hw : 0 < w) :
    ∃! bstar : ℝ,
      bstar ∈ Set.Ioo c 1 ∧
      fDelta' c w bstar = 0 ∧
      StrictMonoOn (fDelta c w) (Set.Icc c bstar) ∧
      StrictAntiOn (fDelta c w) (Set.Icc bstar 1) ∧
      ∀ b ∈ Set.Icc c 1, b ≠ bstar → fDelta c w b < fDelta c w bstar := by
  have hcont : ContinuousOn (fDelta' c w) (Set.Icc c 1) := by
    intro b hb
    exact (hasDerivAt_fDelta' (lt_of_lt_of_le hc0 hb.1)).continuousAt.continuousWithinAt
  have hfc_pos : 0 < fDelta' c w c := by
    unfold fDelta'
    have hpow : c * c ^ (w - 1) = c ^ w := by
      calc
        c * c ^ (w - 1) = c ^ (1 : ℝ) * c ^ (w - 1) := by rw [Real.rpow_one]
        _ = c ^ ((1 : ℝ) + (w - 1)) := by rw [← Real.rpow_add hc0]
        _ = c ^ w := by ring_nf
    have heq : 1 - (w + 1) * c ^ w + w * c * c ^ (w - 1) = 1 - c ^ w := by
      calc
        1 - (w + 1) * c ^ w + w * c * c ^ (w - 1)
            = 1 - (w + 1) * c ^ w + w * (c * c ^ (w - 1)) := by ring
        _ = 1 - (w + 1) * c ^ w + w * c ^ w := by rw [hpow]
        _ = 1 - c ^ w := by ring
    rw [heq]
    have hlt : c ^ w < 1 := Real.rpow_lt_one hc0.le hc1 hw
    linarith
  have hf1_neg : fDelta' c w 1 < 0 := by
    unfold fDelta'
    simp only [Real.one_rpow, mul_one]
    have : w * (1 - c) > 0 := mul_pos hw (by linarith)
    linarith
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (fDelta' c w 1) (fDelta' c w c) := ⟨hf1_neg.le, hfc_pos.le⟩
  obtain ⟨bstar, hbstar_mem, hbstar_zero⟩ := intermediate_value_Icc' hc1.le hcont hzero_mem
  have hbstar_gt : c < bstar := by
    refine lt_of_le_of_ne hbstar_mem.1 ?_
    intro heq
    rw [← heq] at hbstar_zero
    linarith
  have hbstar_lt : bstar < 1 := by
    refine lt_of_le_of_ne hbstar_mem.2 ?_
    intro heq
    rw [heq] at hbstar_zero
    linarith
  have hbstar_pos : 0 < bstar := lt_trans hc0 hbstar_gt
  have hmono : StrictMonoOn (fDelta c w) (Set.Icc c bstar) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc c bstar)
    · intro b hb
      exact (hasDerivAt_fDelta (lt_of_lt_of_le hc0 hb.1)).continuousAt.continuousWithinAt
    · intro b hb
      have hb' : b ∈ Set.Ioo c bstar := by simpa [interior_Icc] using hb
      have hb_pos : 0 < b := lt_trans hc0 hb'.1
      rw [(hasDerivAt_fDelta hb_pos).deriv, ← hbstar_zero]
      exact fDelta'_strictAntiOn hc0.le hw hb'.1 hbstar_gt hb'.2
  have hanti : StrictAntiOn (fDelta c w) (Set.Icc bstar 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc bstar 1)
    · intro b hb
      exact (hasDerivAt_fDelta (lt_of_lt_of_le hbstar_pos hb.1)).continuousAt.continuousWithinAt
    · intro b hb
      have hb' : b ∈ Set.Ioo bstar 1 := by simpa [interior_Icc] using hb
      have hb_pos : 0 < b := lt_trans hbstar_pos hb'.1
      rw [(hasDerivAt_fDelta hb_pos).deriv, ← hbstar_zero]
      exact fDelta'_strictAntiOn hc0.le hw hbstar_gt (lt_trans hbstar_gt hb'.1) hb'.1
  have hmax : ∀ b ∈ Set.Icc c 1, b ≠ bstar → fDelta c w b < fDelta c w bstar := by
    intro b hb hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hb.1, hlt.le⟩ ⟨hbstar_gt.le, le_rfl⟩ hlt
    · exact hanti ⟨le_rfl, hbstar_lt.le⟩ ⟨hgt.le, hb.2⟩ hgt
  refine ⟨bstar, ⟨⟨hbstar_gt, hbstar_lt⟩, hbstar_zero, hmono, hanti, hmax⟩, ?_⟩
  intro b' hb'
  by_contra hne
  have h1 := hmax b' ⟨hb'.1.1.le, hb'.1.2.le⟩ hne
  have h2 := hb'.2.2.2.2 bstar ⟨hbstar_gt.le, hbstar_lt.le⟩ (Ne.symm hne)
  linarith

/-- Proposition 5.1(iii) (`s:prop:loans`), boundary case `c = 0` (`y = 1`), `δ > 0`:
    `fDelta 0 w b = b * (1 - b^w)` has a unique peak at `b* = (1 / (w + 1)) ^ (1 / w) ∈ (0, 1)`,
    is strictly increasing on `(0, b*]`, strictly decreasing on `[b*, 1]`, and uniquely
    maximized at `b*` on `[0, 1]`. -/
theorem prop_5_1_delta_pos_c_zero_unique_peak {w : ℝ} (hw : 0 < w) :
    ∃! bstar : ℝ,
      bstar = (1 / (w + 1)) ^ (1 / w) ∧
      bstar ∈ Set.Ioo (0 : ℝ) 1 ∧
      fDelta' 0 w bstar = 0 ∧
      StrictMonoOn (fDelta 0 w) (Set.Ioc 0 bstar) ∧
      StrictAntiOn (fDelta 0 w) (Set.Icc bstar 1) ∧
      ∀ b ∈ Set.Icc (0 : ℝ) 1, b ≠ bstar → fDelta 0 w b < fDelta 0 w bstar := by
  have hwp1_pos : 0 < w + 1 := by linarith
  have hfrac_pos : 0 < 1 / (w + 1) := one_div_pos.mpr hwp1_pos
  have hfrac_lt : 1 / (w + 1) < 1 := by
    rw [div_lt_one hwp1_pos]
    linarith
  set bstar : ℝ := (1 / (w + 1)) ^ (1 / w)
  have hbstar_pos : 0 < bstar := Real.rpow_pos_of_pos hfrac_pos (1 / w)
  have hbstar_lt : bstar < 1 := Real.rpow_lt_one hfrac_pos.le hfrac_lt (one_div_pos.mpr hw)
  have hbstar_pow : bstar ^ w = 1 / (w + 1) := by
    rw [show bstar = (1 / (w + 1)) ^ (1 / w) from rfl,
      ← Real.rpow_mul hfrac_pos.le, one_div_mul_cancel hw.ne', Real.rpow_one]
  have hbstar_zero : fDelta' 0 w bstar = 0 := by
    unfold fDelta'
    rw [hbstar_pow]
    field_simp [hwp1_pos.ne']
    ring
  have hf_bstar_pos : 0 < fDelta 0 w bstar := by
    unfold fDelta
    rw [sub_zero, hbstar_pow]
    have h1 : 0 < 1 - 1 / (w + 1) := by linarith
    exact mul_pos hbstar_pos h1
  have hmono : StrictMonoOn (fDelta 0 w) (Set.Ioc 0 bstar) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 bstar)
    · intro b hb
      exact (hasDerivAt_fDelta hb.1).continuousAt.continuousWithinAt
    · intro b hb
      have hb' : b ∈ Set.Ioo 0 bstar := by simpa [interior_Ioc] using hb
      rw [(hasDerivAt_fDelta hb'.1).deriv]
      exact lt_of_eq_of_lt hbstar_zero.symm (fDelta'_strictAntiOn le_rfl hw hb'.1 hbstar_pos hb'.2)
  have hanti : StrictAntiOn (fDelta 0 w) (Set.Icc bstar 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc bstar 1)
    · intro b hb
      exact (hasDerivAt_fDelta (lt_of_lt_of_le hbstar_pos hb.1)).continuousAt.continuousWithinAt
    · intro b hb
      have hb' : b ∈ Set.Ioo bstar 1 := by simpa [interior_Icc] using hb
      have hb_pos : 0 < b := lt_trans hbstar_pos hb'.1
      rw [(hasDerivAt_fDelta hb_pos).deriv]
      exact lt_of_lt_of_eq (fDelta'_strictAntiOn le_rfl hw hbstar_pos hb_pos hb'.1) hbstar_zero
  have hmax : ∀ b ∈ Set.Icc (0 : ℝ) 1, b ≠ bstar → fDelta 0 w b < fDelta 0 w bstar := by
    intro b hb hne
    rcases eq_or_lt_of_le hb.1 with rfl | hb_pos
    · unfold fDelta
      rw [sub_self, zero_mul]
      exact hf_bstar_pos
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmono ⟨hb_pos, hlt.le⟩ ⟨hbstar_pos, le_rfl⟩ hlt
      · exact hanti ⟨le_rfl, hbstar_lt.le⟩ ⟨hgt.le, hb.2⟩ hgt
  refine ⟨bstar, ⟨rfl, ⟨hbstar_pos, hbstar_lt⟩, hbstar_zero, hmono, hanti, hmax⟩, ?_⟩
  intro b' hb'
  exact hb'.1

/-! ## Section 4: Concrete Nonvacuous Witnesses -/

/-- Witness 1 (Theorem 2.1 reversal): `a(e) = e²`, `R = 1`, `δ = 0`, `e = 2`.
    Here `1 / R + δ = 1 < 4 = e * a'(e) - a(e)`, so `M'(2) < 0` and `M(1) > M(2)`. -/
theorem witness_theorem_2_1_reversal :
    deriv (meanError 1 0 (powerHazard 1 2)) 2 < 0 ∧
    meanError 1 0 (powerHazard 1 2) 2 < meanError 1 0 (powerHazard 1 2) 1 := by
  constructor
  · have ha : HasDerivAt (powerHazard 1 2) (1 * (2 * (2 : ℝ) ^ ((2 : ℝ) - 1))) 2 :=
      hasDerivAt_powerHazard (by norm_num)
    have hden : 0 < 1 + (1 : ℝ) * (0 + powerHazard 1 2 2) := by
      unfold powerHazard
      norm_num
    rw [theorem_2_1_neg_iff (by norm_num) hden ha]
    unfold powerHazard
    norm_num
  · unfold meanError powerHazard
    norm_num

/-- Witness 2 (Proposition 5.1 worked example: `y = 3/4, c = 1/4, σ = 1/10, δ = 0`):
    Instantiates `prop_5_1_delta_zero_unique_peak` and proves the exact headline comparisons
    across `L = 50% (b = 3/4)`, `L = 40% (b = 1/2)`, and `L = 1/3 (b = 3/8)`. -/
theorem witness_prop_5_1_worked_example :
    (loanOfLimit (3 / 4) (1 / 2) = 3 / 4 ∧
      loanOfLimit (3 / 4) (2 / 5) = 1 / 2 ∧
      loanOfLimit (3 / 4) (1 / 3) = 3 / 8) ∧
    (∃! bstar : ℝ,
      bstar ∈ Set.Ioo (1 / 4) 1 ∧
      f0' (1 / 4) bstar = 0 ∧
      StrictMonoOn (f0 (1 / 4)) (Set.Icc (1 / 4) bstar) ∧
      StrictAntiOn (f0 (1 / 4)) (Set.Icc bstar 1) ∧
      ∀ b ∈ Set.Icc (1 / 4) 1, b ≠ bstar → f0 (1 / 4) b < f0 (1 / 4) bstar) ∧
    ((3 / 4 - 1 / 4) * defaultMeanLife (1 / 10) (3 / 4) <
      (1 / 2 - 1 / 4) * defaultMeanLife (1 / 10) (1 / 2)) ∧
    ((3 / 8 - 1 / 4) * defaultMeanLife (1 / 10) (3 / 8) <
      (1 / 2 - 1 / 4) * defaultMeanLife (1 / 10) (1 / 2)) ∧
    ((3 / 8 - 1 / 4) * defaultMeanLife (1 / 10) (3 / 8) <
      (3 / 4 - 1 / 4) * defaultMeanLife (1 / 10) (3 / 4)) := by
  refine ⟨⟨?_, ?_, ?_⟩, prop_5_1_delta_zero_unique_peak (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · unfold loanOfLimit; norm_num
  · unfold loanOfLimit; norm_num
  · unfold loanOfLimit; norm_num
  · -- L=50% (b=3/4) vs L=40% (b=1/2): difference = 200 * (1/4) * ln(9/8) > 0
    unfold defaultMeanLife
    have hlog98 : 0 < Real.log ((9 : ℝ) / 8) := Real.log_pos (by norm_num)
    have h2 : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    have h98 : Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
        show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
        Real.log_pow, Real.log_pow]
      ring
    have h12 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    have h43 : (1 : ℝ) / (3 / 4) = 4 / 3 := by norm_num
    rw [h12, h43, h2]
    linarith
  · -- L=1/3 (b=3/8) vs L=40% (b=1/2): difference = 200 * (1/8) * ln(3/2) > 0
    unfold defaultMeanLife
    have hlog32 : 0 < Real.log ((3 : ℝ) / 2) := Real.log_pos (by norm_num)
    have h83 : Real.log ((8 : ℝ) / 3) = 3 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      ring
    have h32 : Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    have h12 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    have h83_eq : (1 : ℝ) / (3 / 8) = 8 / 3 := by norm_num
    rw [h12, h83_eq, h83]
    linarith
  · -- L=1/3 (b=3/8) vs L=50% (b=3/4): difference = 200 * (1/8) * ln(32/27) > 0
    unfold defaultMeanLife
    have hlog : 0 < Real.log ((32 : ℝ) / 27) := Real.log_pos (by norm_num)
    have h43 : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    have h83 : Real.log ((8 : ℝ) / 3) = 3 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      ring
    have h3227 : Real.log ((32 : ℝ) / 27) = 5 * Real.log 2 - 3 * Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num,
        show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num,
        Real.log_pow, Real.log_pow]
      ring
    have h43_eq : (1 : ℝ) / (3 / 4) = 4 / 3 := by norm_num
    have h83_eq : (1 : ℝ) / (3 / 8) = 8 / 3 := by norm_num
    rw [h43_eq, h83_eq, h43, h83]
    linarith

/-- Witness 3 (Proposition 5.1, `δ > 0`): `σ = 1, δ = 1, y = 3/4, c = 1/4`.
    Here `charRoot 1 1 = 1`, `prop_5_1_delta_pos_unique_peak` certifies uniqueness of the
    peak on `[1/4, 1]`, and the exact unique peak is `b* = 5/8`. -/
theorem witness_prop_5_1_delta_pos :
    charRoot 1 1 = 1 ∧
    (∃! bstar : ℝ,
      bstar ∈ Set.Ioo (1 / 4) 1 ∧
      fDelta' (1 / 4) 1 bstar = 0 ∧
      StrictMonoOn (fDelta (1 / 4) 1) (Set.Icc (1 / 4) bstar) ∧
      StrictAntiOn (fDelta (1 / 4) 1) (Set.Icc bstar 1) ∧
      ∀ b ∈ Set.Icc (1 / 4) 1, b ≠ bstar → fDelta (1 / 4) 1 b < fDelta (1 / 4) 1 bstar) ∧
    fDelta' (1 / 4) 1 (5 / 8) = 0 ∧
    fDelta (1 / 4) 1 (1 / 2) < fDelta (1 / 4) 1 (5 / 8) ∧
    fDelta (1 / 4) 1 (3 / 4) < fDelta (1 / 4) 1 (5 / 8) := by
  refine ⟨?_, prop_5_1_delta_pos_unique_peak (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, ?_⟩
  · symm
    exact charRoot_unique_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · unfold fDelta'
    simp only [Real.rpow_one, sub_self, Real.rpow_zero]
    norm_num
  · unfold fDelta
    simp only [Real.rpow_one]
    norm_num
  · unfold fDelta
    simp only [Real.rpow_one]
    norm_num

/-- In Witness 3 (`c = 1/4, w = 1`), any peak certified by `prop_5_1_delta_pos_unique_peak`
    equals `5/8`. -/
theorem witness_prop_5_1_delta_pos_peak_eq {bstar : ℝ}
    (h : bstar ∈ Set.Ioo (1 / 4) 1 ∧
      fDelta' (1 / 4) 1 bstar = 0 ∧
      StrictMonoOn (fDelta (1 / 4) 1) (Set.Icc (1 / 4) bstar) ∧
      StrictAntiOn (fDelta (1 / 4) 1) (Set.Icc bstar 1) ∧
      ∀ b ∈ Set.Icc (1 / 4) 1, b ≠ bstar → fDelta (1 / 4) 1 b < fDelta (1 / 4) 1 bstar) :
    bstar = 5 / 8 := by
  have h58_zero : fDelta' (1 / 4) 1 (5 / 8) = 0 := by
    unfold fDelta'
    simp only [Real.rpow_one, sub_self, Real.rpow_zero]
    norm_num
  by_contra hne
  have hanti := fDelta'_strictAntiOn (c := 1 / 4) (w := 1) (by norm_num) (by norm_num)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' := hanti h.1.1 (by norm_num : (1 / 4 : ℝ) < 5 / 8) hlt
    linarith [h.2.1, h58_zero]
  · have hlt' := hanti (by norm_num : (1 / 4 : ℝ) < 5 / 8) h.1.1 hgt
    linarith [h.2.1, h58_zero]

/-! ## Axiom Audit -/

#print axioms meanError_eq_renewal_reward
#print axioms hasDerivAt_meanError
#print axioms theorem_2_1_pos_iff
#print axioms theorem_2_1_neg_iff
#print axioms theorem_2_1_zero_iff
#print axioms hasDerivAt_singleError
#print axioms singleError_pos_iff
#print axioms singleError_neg_iff
#print axioms hasDerivAt_powerHazard
#print axioms powerHazard_elasticity
#print axioms powerHazard_rhs_nonpos
#print axioms theorem_2_1_power_law_safe
#print axioms theorem_2_1_safe_of_elasticity_nonpos
#print axioms finite_step_singleError_iff
#print axioms learning_from_ends_tsum
#print axioms learning_from_ends_lt_iff
#print axioms hasDerivAt_meanError_sizeDepPause
#print axioms theorem_2_2_iii_pos_iff
#print axioms hasDerivAt_meanError_foreseen
#print axioms theorem_2_2_iv_neg_iff
#print axioms concurrent_errors_lt_iff
#print axioms loanOfLimit_strictMonoOn
#print axioms limitOfLoan_loanOfLimit
#print axioms loanOfLimit_limitOfLoan
#print axioms charRoot_pos
#print axioms charRoot_spec
#print axioms charRoot_unique_pos
#print axioms f0_eq_neg_log
#print axioms f0'_eq_neg_log
#print axioms hasDerivAt_f0
#print axioms hasDerivAt_f0'
#print axioms f0''_neg
#print axioms f0'_strictAntiOn
#print axioms f0_strictConcaveOn
#print axioms prop_5_1_delta_zero_unique_peak
#print axioms prop_5_1_delta_zero_c_zero_unique_peak
#print axioms hasDerivAt_fDelta
#print axioms hasDerivAt_fDelta'
#print axioms fDelta''_neg
#print axioms fDelta'_strictAntiOn
#print axioms fDelta_strictConcaveOn
#print axioms prop_5_1_delta_pos_unique_peak
#print axioms prop_5_1_delta_pos_c_zero_unique_peak
#print axioms witness_theorem_2_1_reversal
#print axioms witness_prop_5_1_worked_example
#print axioms witness_prop_5_1_delta_pos
#print axioms witness_prop_5_1_delta_pos_peak_eq

end Result21
