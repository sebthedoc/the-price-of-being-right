/-
Result 5: Returns alone cannot certify a price
Theorem cr:thm:tests in "A billion investors" (Section 11, s11_tests.tex),
with companion Proposition cr:prop:terminal and Proposition cr:prop:panel.

Status: Upgraded draft prepared on M1PRO16 (no local Lean installation).
Extends Result5.lean without altering any existing theorem signature:
- Adds `errCorrMatrix_trace_zero` and `errCorrMatrix_isHermitian`.
- Adds `theorem5_kl_bound_of_eigenvectors`, deriving `|e j| ≤ 1/2` from
  `2 * (1 - theta) * v ≤ sigmaXi2` via `eigenvalue_abs_le_half` and routing
  through `theorem5_kl_bound` / `errCorrMatrix_half_frobenius_le_klBound`.
- Adds `theorem5_power_bound_of_eigenvectors`, tying Pinsker's `D` directly
  to the spectral KL divergence `-(1/2) * ∑ j, Real.log (1 + e j)`.
- Clarifies `theorem5_choice` docstring to match its exact Lean signature.
- Adds concrete witnesses for previously unwitnessed main theorems.
- Adds `#print axioms` for every new lemma, theorem, and witness.
Awaits compilation and axiom check on M4 via lean_slot.sh.

Design:
- Self-contained Lean 4.36 / Mathlib (`import Mathlib`).
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`.
- No reserved notation tokens (Σ, Π) used as variable names.
- No deprecated tactics (`push_neg` avoided).
- `#print axioms` on every main theorem at the bottom.
-/

import Mathlib

open scoped BigOperators
open Finset

namespace Result5

/-! ## Section 1: Autocovariance identities for a differenced AR(1) error -/

/-- Return variance σ_r² = σ_ξ² + 2(1 - ϑ)v. -/
noncomputable def returnVar (sigmaXi2 v theta : ℝ) : ℝ :=
  sigmaXi2 + 2 * (1 - theta) * v

/-- The exact KL upper bound from Theorem cr:thm:tests:
    n * (v / σ_r²)² * (1 - ϑ)³ / (1 + ϑ). -/
noncomputable def klBound (n : ℕ) (sigmaXi2 v theta : ℝ) : ℝ :=
  (n : ℝ) * (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / (1 + theta)

/-- Variance of the first difference Δd_t = d_t - d_{t-1} for stationary AR(1). -/
lemma ar1_diff_var (v theta : ℝ) :
    v + v - 2 * v * theta = 2 * (1 - theta) * v := by
  ring

/-- Lag-h covariance γ_h = Cov(d_t - d_{t-1}, d_{t-h} - d_{t-h-1}) for h ≥ 1. -/
lemma ar1_diff_cov (v theta : ℝ) (h : ℕ) (hh : 1 ≤ h) :
    v * (2 * theta ^ h - theta ^ (h - 1) - theta ^ (h + 1)) =
      -v * (1 - theta) ^ 2 * theta ^ (h - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  simp only [Nat.add_sub_cancel]
  ring

lemma returnVar_pos {sigmaXi2 v theta : ℝ}
    (hsx : 0 < sigmaXi2) (hv : 0 ≤ v) (ht1 : theta < 1) :
    0 < returnVar sigmaXi2 v theta := by
  unfold returnVar
  have h1 : 0 ≤ 2 * (1 - theta) * v := by
    have : 0 ≤ 1 - theta := sub_nonneg.mpr ht1.le
    positivity
  linarith

lemma returnVar_ge_sigmaXi2 {sigmaXi2 v theta : ℝ}
    (hv : 0 ≤ v) (ht1 : theta ≤ 1) :
    sigmaXi2 ≤ returnVar sigmaXi2 v theta := by
  unfold returnVar
  have : 0 ≤ 2 * (1 - theta) * v := by
    have : 0 ≤ 1 - theta := sub_nonneg.mpr ht1
    positivity
  linarith

/-- The technical condition 2(1-ϑ)v ≤ σ_ξ² is equivalent to
    2(1-ϑ)v / σ_r² ≤ 1/2. -/
lemma gershgorin_cond_iff {sigmaXi2 v theta : ℝ}
    (hsx : 0 < sigmaXi2) (hv : 0 ≤ v) (ht1 : theta < 1) :
    2 * (1 - theta) * v ≤ sigmaXi2 ↔
      2 * (1 - theta) * v / returnVar sigmaXi2 v theta ≤ 1 / 2 := by
  have hsr : 0 < returnVar sigmaXi2 v theta := returnVar_pos hsx hv ht1
  rw [div_le_iff₀ hsr]
  unfold returnVar
  constructor <;> intro h <;> linarith

/-! ## Section 2: Finite geometric series bound -/

lemma finite_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq (ne_of_lt hr1)]
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have hpow : 0 ≤ r ^ m := pow_nonneg hr0 m
  rw [show (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) by
        field_simp [h1.ne', show r - 1 ≠ 0 by linarith]
        ring]
  exact div_le_div_of_nonneg_right (by linarith) h1.le

/-! ## Section 3: Correlation error matrix E and Gershgorin bound -/

/-- Off-diagonal entry γ_h / σ_r² for integer lag h ≥ 1. -/
noncomputable def gammaEntry (sigmaXi2 v theta : ℝ) (h : ℕ) : ℝ :=
  if h = 0 then 0
  else -v * (1 - theta) ^ 2 * theta ^ (h - 1) / returnVar sigmaXi2 v theta

/-- The n × n normalized correlation error matrix E with R = I + E. -/
noncomputable def errCorrMatrix (n : ℕ) (sigmaXi2 v theta : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => gammaEntry sigmaXi2 v theta (Int.natAbs ((i : ℤ) - (j : ℤ)))

lemma errCorrMatrix_diag (n : ℕ) (sigmaXi2 v theta : ℝ) (i : Fin n) :
    errCorrMatrix n sigmaXi2 v theta i i = 0 := by
  simp [errCorrMatrix, gammaEntry]

lemma errCorrMatrix_symm (n : ℕ) (sigmaXi2 v theta : ℝ) (i j : Fin n) :
    errCorrMatrix n sigmaXi2 v theta j i = errCorrMatrix n sigmaXi2 v theta i j := by
  unfold errCorrMatrix
  congr 1
  rw [show (j : ℤ) - (i : ℤ) = -((i : ℤ) - (j : ℤ)) by ring, Int.natAbs_neg]

lemma errCorrMatrix_trace_zero (n : ℕ) (sigmaXi2 v theta : ℝ) :
    (errCorrMatrix n sigmaXi2 v theta).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, errCorrMatrix_diag]

lemma errCorrMatrix_isHermitian (n : ℕ) (sigmaXi2 v theta : ℝ) :
    (errCorrMatrix n sigmaXi2 v theta).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, errCorrMatrix_symm]

lemma abs_gammaEntry_of_pos {sigmaXi2 v theta : ℝ}
    (hsx : 0 < sigmaXi2) (hv : 0 ≤ v) (ht0 : 0 ≤ theta) (ht1 : theta < 1)
    {h : ℕ} (hh : 1 ≤ h) :
    |gammaEntry sigmaXi2 v theta h| =
      v * (1 - theta) ^ 2 * theta ^ (h - 1) / returnVar sigmaXi2 v theta := by
  have hne : h ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hh)
  have hsr : 0 < returnVar sigmaXi2 v theta := returnVar_pos hsx hv ht1
  have hnum : 0 ≤ v * (1 - theta) ^ 2 * theta ^ (h - 1) := by positivity
  simp only [gammaEntry, hne, ↓reduceIte]
  rw [show -v * (1 - theta) ^ 2 * theta ^ (h - 1) / returnVar sigmaXi2 v theta =
        -(v * (1 - theta) ^ 2 * theta ^ (h - 1) / returnVar sigmaXi2 v theta) by ring]
  rw [abs_neg, abs_of_nonneg (div_nonneg hnum hsr.le)]

/-- For any real vector u ≠ 0 with E *ᵥ u = μ • u, |μ| ≤ max_i ∑_j |E i j|.
    (Direct elementary proof of Gershgorin's bound with no external dependency.) -/
lemma gershgorin_bound_of_eigenvector {n : ℕ} (hn : 0 < n)
    (E : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (u : Fin n → ℝ)
    (hvec : E.mulVec u = μ • u) (hne : u ≠ 0) :
    ∃ i : Fin n, |μ| ≤ ∑ j : Fin n, |E i j| := by
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun j => |u j|) hne_univ
  refine ⟨i, ?_⟩
  have hui_pos : 0 < |u i| := by
    by_contra h
    push Not at h
    have hzero : u = 0 := by
      ext j
      have hj : |u j| ≤ |u i| := hmax j (Finset.mem_univ j)
      have : |u j| = 0 := le_antisymm (le_trans hj h) (abs_nonneg _)
      exact abs_eq_zero.mp this
    exact hne hzero
  have hrow : μ * u i = ∑ j : Fin n, E i j * u j := by
    have := congrFun hvec i
    simpa [Matrix.mulVec, dotProduct] using this.symm
  have hstep1 : |μ| * |u i| ≤ ∑ j : Fin n, |E i j| * |u j| := by
    calc |μ| * |u i|
        = |μ * u i| := (abs_mul μ (u i)).symm
      _ = |∑ j : Fin n, E i j * u j| := by rw [hrow]
      _ ≤ ∑ j : Fin n, |E i j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |E i j| * |u j| := by
            refine Finset.sum_congr rfl fun j _ => abs_mul (E i j) (u j)
  have hstep2 : ∑ j : Fin n, |E i j| * |u j| ≤ (∑ j : Fin n, |E i j|) * |u i| := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) (abs_nonneg _)
  exact le_of_mul_le_mul_right (le_trans hstep1 hstep2) hui_pos

/-- Row sum of |E i j| is bounded by 2(1 - ϑ)v / σ_r². -/
lemma errCorrMatrix_row_abs_sum_le {n : ℕ} {sigmaXi2 v theta : ℝ}
    (hsx : 0 < sigmaXi2) (hv : 0 ≤ v) (ht0 : 0 ≤ theta) (ht1 : theta < 1)
    (i : Fin n) :
    ∑ j : Fin n, |errCorrMatrix n sigmaXi2 v theta i j| ≤
      2 * (1 - theta) * v / returnVar sigmaXi2 v theta := by
  have hsr : 0 < returnVar sigmaXi2 v theta := returnVar_pos hsx hv ht1
  have h1t : 0 < 1 - theta := sub_pos.mpr ht1
  -- Split indices into j < i and j > i (j = i contributes 0).
  have hsplit : ∑ j : Fin n, |errCorrMatrix n sigmaXi2 v theta i j| =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
        |gammaEntry sigmaXi2 v theta (i.val - j.val)| +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
        |gammaEntry sigmaXi2 v theta (j.val - i.val)| := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < i.val)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      unfold errCorrMatrix
      congr 2
      omega
    · have hgt : Finset.univ.filter (fun j : Fin n => ¬j.val < i.val) =
          insert i (Finset.univ.filter (fun j : Fin n => i.val < j.val)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hgt, Finset.sum_insert]
      · rw [errCorrMatrix_diag, abs_zero, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        unfold errCorrMatrix
        congr 2
        omega
      · simp
  rw [hsplit]
  have hbound_left :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
        |gammaEntry sigmaXi2 v theta (i.val - j.val)| ≤
      (1 - theta) * v / returnVar sigmaXi2 v theta := by
    have hinj :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
          |gammaEntry sigmaXi2 v theta (i.val - j.val)| ≤
        ∑ k ∈ Finset.range n,
          (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ k := by
      have hmap :
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
            |gammaEntry sigmaXi2 v theta (i.val - j.val)| =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
            (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ (i.val - j.val - 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [abs_gammaEntry_of_pos hsx hv ht0 ht1 (by omega)]
        ring
      rw [hmap]
      have hsub : (Finset.univ.filter (fun j : Fin n => j.val < i.val)).image
          (fun j : Fin n => i.val - j.val - 1) ⊆ Finset.range n := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]
        omega
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
              (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ (i.val - j.val - 1)
          = ∑ k ∈ (Finset.univ.filter (fun j : Fin n => j.val < i.val)).image
                (fun j : Fin n => i.val - j.val - 1),
              (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ k := by
            refine (Finset.sum_image (f := fun k => (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ k)
              (g := fun j : Fin n => i.val - j.val - 1) ?_).symm
            intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            ext; dsimp only at hab; omega
        _ ≤ ∑ k ∈ Finset.range n,
              (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    calc _ ≤ ∑ k ∈ Finset.range n,
            (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ k := hinj
      _ = (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) *
            ∑ k ∈ Finset.range n, theta ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * (1 / (1 - theta)) :=
            mul_le_mul_of_nonneg_left (finite_geom_sum_le ht0 ht1 n) (by positivity)
      _ = (1 - theta) * v / returnVar sigmaXi2 v theta := by
            field_simp [h1t.ne', hsr.ne']
  have hbound_right :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
        |gammaEntry sigmaXi2 v theta (j.val - i.val)| ≤
      (1 - theta) * v / returnVar sigmaXi2 v theta := by
    have hinj :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
          |gammaEntry sigmaXi2 v theta (j.val - i.val)| ≤
        ∑ k ∈ Finset.range n,
          (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ k := by
      have hmap :
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
            |gammaEntry sigmaXi2 v theta (j.val - i.val)| =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
            (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ (j.val - i.val - 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [abs_gammaEntry_of_pos hsx hv ht0 ht1 (by omega)]
        ring
      rw [hmap]
      have hsub : (Finset.univ.filter (fun j : Fin n => i.val < j.val)).image
          (fun j : Fin n => j.val - i.val - 1) ⊆ Finset.range n := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]
        omega
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
              (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ (j.val - i.val - 1)
          = ∑ k ∈ (Finset.univ.filter (fun j : Fin n => i.val < j.val)).image
                (fun j : Fin n => j.val - i.val - 1),
              (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ k := by
            refine (Finset.sum_image (f := fun k => (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ k)
              (g := fun j : Fin n => j.val - i.val - 1) ?_).symm
            intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            ext; dsimp only at hab; omega
        _ ≤ ∑ k ∈ Finset.range n,
              (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    calc _ ≤ ∑ k ∈ Finset.range n,
            (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * theta ^ k := hinj
      _ = (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) *
            ∑ k ∈ Finset.range n, theta ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (v * (1 - theta) ^ 2 / returnVar sigmaXi2 v theta) * (1 / (1 - theta)) :=
            mul_le_mul_of_nonneg_left (finite_geom_sum_le ht0 ht1 n) (by positivity)
      _ = (1 - theta) * v / returnVar sigmaXi2 v theta := by
            field_simp [h1t.ne', hsr.ne']
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
          |gammaEntry sigmaXi2 v theta (i.val - j.val)| +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
          |gammaEntry sigmaXi2 v theta (j.val - i.val)|
      ≤ (1 - theta) * v / returnVar sigmaXi2 v theta +
        (1 - theta) * v / returnVar sigmaXi2 v theta := add_le_add hbound_left hbound_right
    _ = 2 * (1 - theta) * v / returnVar sigmaXi2 v theta := by ring

lemma eigenvalue_abs_le_half {n : ℕ} (hn : 0 < n) {sigmaXi2 v theta : ℝ}
    (hsx : 0 < sigmaXi2) (hv : 0 ≤ v) (ht0 : 0 ≤ theta) (ht1 : theta < 1)
    (hcond : 2 * (1 - theta) * v ≤ sigmaXi2)
    (μ : ℝ) (u : Fin n → ℝ)
    (hvec : (errCorrMatrix n sigmaXi2 v theta).mulVec u = μ • u) (hne : u ≠ 0) :
    |μ| ≤ 1 / 2 := by
  obtain ⟨i, hi⟩ := gershgorin_bound_of_eigenvector hn _ μ u hvec hne
  have hrow := errCorrMatrix_row_abs_sum_le (n := n) hsx hv ht0 ht1 i
  have hhalf := (gershgorin_cond_iff hsx hv ht1).mp hcond
  linarith

lemma eigenvalue_one_add_pos {μ : ℝ} (hμ : |μ| ≤ 1 / 2) : 0 < 1 + μ := by
  have := (abs_le.mp hμ).1
  linarith

/-! ## Section 4: Elementary scalar inequality 0 ≤ x - ln(1+x) ≤ x² -/

/-- For all x > -1, 0 ≤ x - ln(1 + x). -/
lemma log_ineq_lower {x : ℝ} (hx : -1 < x) : 0 ≤ x - Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => t - Real.log (1 + t)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t : ℝ, -1 < t → HasDerivAt f (t / (1 + t)) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have hd : HasDerivAt f (1 - 1 / (1 + t)) t :=
      (hasDerivAt_id t).sub (((hasDerivAt_id t).const_add 1).log h1t.ne')
    convert hd using 1
    field_simp [h1t.ne']
    ring
  rcases le_or_gt 0 x with hx0 | hx0
  · have hmono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · intro t ht
        exact (hderiv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        exact (hderiv t (by linarith)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        rw [(hderiv t (by linarith)).deriv]
        exact div_nonneg ht0.le (by linarith)
    have hfx : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx0) hx0
    rw [hf0] at hfx
    exact hfx
  · have hanti : AntitoneOn f (Set.Icc x 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x 0) ?_ ?_ ?_
      · intro t ht
        have ht1 : -1 < t := lt_of_lt_of_le hx (Set.mem_Icc.mp ht).1
        exact (hderiv t ht1).continuousAt.continuousWithinAt
      · intro t ht
        have ⟨htx, _⟩ : x < t ∧ t < 0 := by simpa [interior_Icc] using ht
        exact (hderiv t (lt_trans hx htx)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ⟨htx, ht0⟩ : x < t ∧ t < 0 := by simpa [interior_Icc] using ht
        rw [(hderiv t (lt_trans hx htx)).deriv]
        exact div_nonpos_of_nonpos_of_nonneg ht0.le (by linarith)
    have hfx : f 0 ≤ f x := hanti (Set.left_mem_Icc.mpr hx0.le) (Set.right_mem_Icc.mpr hx0.le) hx0.le
    rw [hf0] at hfx
    exact hfx

/-- For all x ≥ -1/2, x - ln(1 + x) ≤ x². -/
lemma log_ineq_upper {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ x) :
    x - Real.log (1 + x) ≤ x ^ 2 := by
  suffices h : 0 ≤ x ^ 2 - x + Real.log (1 + x) by linarith
  let g : ℝ → ℝ := fun t => t ^ 2 - t + Real.log (1 + t)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t : ℝ, -1 < t → HasDerivAt g (t * (1 + 2 * t) / (1 + t)) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have hd : HasDerivAt g (2 * t - 1 + 1 / (1 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have h2 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have h3 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log h1t.ne'
      exact (h1.sub h2).add h3
    convert hd using 1
    field_simp [h1t.ne']
    ring
  rcases le_or_gt 0 x with hx0 | hx0
  · have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · intro t ht
        exact (hderiv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        exact (hderiv t (by linarith)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        rw [(hderiv t (by linarith)).deriv]
        exact div_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith)
    have hgx : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx0) hx0
    rw [hg0] at hgx
    exact hgx
  · have hanti : AntitoneOn g (Set.Icc (-(1 / 2 : ℝ)) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2 : ℝ)) 0) ?_ ?_ ?_
      · intro t ht
        exact (hderiv t (by linarith [(Set.mem_Icc.mp ht).1])).continuousAt.continuousWithinAt
      · intro t ht
        have ht' : -(1 / 2 : ℝ) < t ∧ t < 0 := by simpa [interior_Icc] using ht
        exact (hderiv t (by linarith)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : -(1 / 2 : ℝ) < t ∧ t < 0 := by simpa [interior_Icc] using ht
        rw [(hderiv t (by linarith)).deriv]
        have hnum : t * (1 + 2 * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg ht'.2.le (by linarith)
        exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith)
    simpa [hg0] using hanti (Set.mem_Icc.mpr ⟨hx, hx0.le⟩)
      (Set.right_mem_Icc.mpr (by norm_num)) hx0.le

/-! ## Section 5: Spectral KL formula and Frobenius norm bound -/

/-- Exact spectral KL identity when tr(E) = ∑ e_j = 0:
    -(1/2) ∑ ln(1 + e_j) = (1/2) ∑ (e_j - ln(1 + e_j)). -/
lemma kl_spectral_eq {n : ℕ} (e : Fin n → ℝ) (htrace : ∑ j : Fin n, e j = 0) :
    -(1 / 2 : ℝ) * ∑ j : Fin n, Real.log (1 + e j) =
      (1 / 2 : ℝ) * ∑ j : Fin n, (e j - Real.log (1 + e j)) := by
  rw [Finset.sum_sub_distrib, htrace, zero_sub]
  ring

lemma kl_spectral_nonneg {n : ℕ} (e : Fin n → ℝ)
    (htrace : ∑ j : Fin n, e j = 0) (hpos : ∀ j : Fin n, -1 < e j) :
    0 ≤ -(1 / 2 : ℝ) * ∑ j : Fin n, Real.log (1 + e j) := by
  rw [kl_spectral_eq e htrace]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ?_)
  exact log_ineq_lower (hpos j)

lemma kl_spectral_le_half_sum_sq {n : ℕ} (e : Fin n → ℝ)
    (htrace : ∑ j : Fin n, e j = 0) (hbound : ∀ j : Fin n, |e j| ≤ 1 / 2) :
    -(1 / 2 : ℝ) * ∑ j : Fin n, Real.log (1 + e j) ≤
      (1 / 2 : ℝ) * ∑ j : Fin n, (e j) ^ 2 := by
  rw [kl_spectral_eq e htrace]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
  exact log_ineq_upper (abs_le.mp (hbound j)).1

/-- For a symmetric matrix E, tr(E²) equals the squared Frobenius norm ∑_{i,j} E_{ij}². -/
lemma trace_sq_eq_frobenius_sq {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (hSymm : ∀ i j, E j i = E i j) :
    (E * E).trace = ∑ i : Fin n, ∑ j : Fin n, (E i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hSymm i j]

/-- Row sum of squared entries E_{ij}² is bounded by 2 * (v / σ_r²)² * (1 - ϑ)³ / (1 + ϑ). -/
lemma errCorrMatrix_row_sq_sum_le {n : ℕ} {sigmaXi2 v theta : ℝ}
    (hsx : 0 < sigmaXi2) (hv : 0 ≤ v) (ht0 : 0 ≤ theta) (ht1 : theta < 1)
    (i : Fin n) :
    ∑ j : Fin n, (errCorrMatrix n sigmaXi2 v theta i j) ^ 2 ≤
      2 * (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / (1 + theta) := by
  have hsr : 0 < returnVar sigmaXi2 v theta := returnVar_pos hsx hv ht1
  have h1t : 0 < 1 - theta := sub_pos.mpr ht1
  have h1pt : 0 < 1 + theta := by linarith
  have ht2_0 : 0 ≤ theta ^ 2 := sq_nonneg theta
  have ht2_1 : theta ^ 2 < 1 := by nlinarith
  have hsplit : ∑ j : Fin n, (errCorrMatrix n sigmaXi2 v theta i j) ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
        (gammaEntry sigmaXi2 v theta (i.val - j.val)) ^ 2 +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
        (gammaEntry sigmaXi2 v theta (j.val - i.val)) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < i.val)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      unfold errCorrMatrix
      congr 2
      omega
    · have hgt : Finset.univ.filter (fun j : Fin n => ¬j.val < i.val) =
          insert i (Finset.univ.filter (fun j : Fin n => i.val < j.val)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hgt, Finset.sum_insert]
      · rw [errCorrMatrix_diag, zero_pow two_ne_zero, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        unfold errCorrMatrix
        congr 2
        omega
      · simp
  rw [hsplit]
  let c : ℝ := (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 4
  have hc_nonneg : 0 ≤ c := by positivity
  have hgamma_sq : ∀ h : ℕ, 1 ≤ h →
      (gammaEntry sigmaXi2 v theta h) ^ 2 = c * (theta ^ 2) ^ (h - 1) := by
    intro h hh
    have hne : h ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hh)
    simp only [gammaEntry, hne, ↓reduceIte, c]
    rw [← pow_mul, mul_comm 2 (h - 1), pow_mul]
    ring
  have hsum_side : c * (1 / (1 - theta ^ 2)) =
      (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / (1 + theta) := by
    have hfact : 1 - theta ^ 2 = (1 - theta) * (1 + theta) := by ring
    dsimp [c]
    rw [hfact]
    field_simp [h1t.ne', h1pt.ne', hsr.ne']
  have hleft :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
        (gammaEntry sigmaXi2 v theta (i.val - j.val)) ^ 2 ≤
      (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / (1 + theta) := by
    have hmap :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
          (gammaEntry sigmaXi2 v theta (i.val - j.val)) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
          c * (theta ^ 2) ^ (i.val - j.val - 1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hgamma_sq (i.val - j.val) (by omega)
    rw [hmap]
    have hsub : (Finset.univ.filter (fun j : Fin n => j.val < i.val)).image
        (fun j : Fin n => i.val - j.val - 1) ⊆ Finset.range n := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_range]
      omega
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
            c * (theta ^ 2) ^ (i.val - j.val - 1)
        = ∑ k ∈ (Finset.univ.filter (fun j : Fin n => j.val < i.val)).image
              (fun j : Fin n => i.val - j.val - 1),
            c * (theta ^ 2) ^ k := by
          refine (Finset.sum_image (f := fun k => c * (theta ^ 2) ^ k)
            (g := fun j : Fin n => i.val - j.val - 1) ?_).symm
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          ext; dsimp only at hab; omega
      _ ≤ ∑ k ∈ Finset.range n, c * (theta ^ 2) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun k _ _ => mul_nonneg hc_nonneg (pow_nonneg ht2_0 k))
      _ = c * ∑ k ∈ Finset.range n, (theta ^ 2) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ c * (1 / (1 - theta ^ 2)) :=
            mul_le_mul_of_nonneg_left (finite_geom_sum_le ht2_0 ht2_1 n) hc_nonneg
      _ = _ := hsum_side
  have hright :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
        (gammaEntry sigmaXi2 v theta (j.val - i.val)) ^ 2 ≤
      (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / (1 + theta) := by
    have hmap :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
          (gammaEntry sigmaXi2 v theta (j.val - i.val)) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
          c * (theta ^ 2) ^ (j.val - i.val - 1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hgamma_sq (j.val - i.val) (by omega)
    rw [hmap]
    have hsub : (Finset.univ.filter (fun j : Fin n => i.val < j.val)).image
        (fun j : Fin n => j.val - i.val - 1) ⊆ Finset.range n := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_range]
      omega
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
            c * (theta ^ 2) ^ (j.val - i.val - 1)
        = ∑ k ∈ (Finset.univ.filter (fun j : Fin n => i.val < j.val)).image
              (fun j : Fin n => j.val - i.val - 1),
            c * (theta ^ 2) ^ k := by
          refine (Finset.sum_image (f := fun k => c * (theta ^ 2) ^ k)
            (g := fun j : Fin n => j.val - i.val - 1) ?_).symm
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          ext; dsimp only at hab; omega
      _ ≤ ∑ k ∈ Finset.range n, c * (theta ^ 2) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun k _ _ => mul_nonneg hc_nonneg (pow_nonneg ht2_0 k))
      _ = c * ∑ k ∈ Finset.range n, (theta ^ 2) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ c * (1 / (1 - theta ^ 2)) :=
            mul_le_mul_of_nonneg_left (finite_geom_sum_le ht2_0 ht2_1 n) hc_nonneg
      _ = _ := hsum_side
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
          (gammaEntry sigmaXi2 v theta (i.val - j.val)) ^ 2 +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
          (gammaEntry sigmaXi2 v theta (j.val - i.val)) ^ 2
      ≤ (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / (1 + theta) +
        (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / (1 + theta) :=
          add_le_add hleft hright
    _ = 2 * (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / (1 + theta) := by ring

/-- Half the squared Frobenius norm of E is at most `klBound n sigmaXi2 v theta`. -/
lemma errCorrMatrix_half_frobenius_le_klBound {n : ℕ} {sigmaXi2 v theta : ℝ}
    (hsx : 0 < sigmaXi2) (hv : 0 ≤ v) (ht0 : 0 ≤ theta) (ht1 : theta < 1) :
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (errCorrMatrix n sigmaXi2 v theta i j) ^ 2 ≤
      klBound n sigmaXi2 v theta := by
  have hsum :
      ∑ i : Fin n, ∑ j : Fin n, (errCorrMatrix n sigmaXi2 v theta i j) ^ 2 ≤
        (n : ℝ) * (2 * (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / (1 + theta)) := by
    calc ∑ i : Fin n, ∑ j : Fin n, (errCorrMatrix n sigmaXi2 v theta i j) ^ 2
        ≤ ∑ _i : Fin n,
            (2 * (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / (1 + theta)) :=
          Finset.sum_le_sum fun i _ => errCorrMatrix_row_sq_sum_le hsx hv ht0 ht1 i
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  unfold klBound
  calc (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (errCorrMatrix n sigmaXi2 v theta i j) ^ 2
      ≤ (1 / 2 : ℝ) * ((n : ℝ) *
          (2 * (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / (1 + theta))) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (n : ℝ) * (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / (1 + theta) := by ring

/-! ## Section 6: Main Theorem 5 (cr:thm:tests) -/

/-- Theorem 5 (KL divergence bound):
    Given the eigenvalues e_1, ..., e_n of E = errCorrMatrix with ∑ e_j = 0,
    ∑ e_j² = tr(E²), and |e_j| ≤ 1/2 (guaranteed by Gershgorin when 2(1-ϑ)v ≤ σ_ξ²),
    the exact Gaussian KL divergence D = -(1/2) ∑ ln(1 + e_j) satisfies
    D ≤ n * (v / σ_r²)² * (1 - ϑ)³ / (1 + ϑ). -/
theorem theorem5_kl_bound {n : ℕ} {sigmaXi2 v theta : ℝ}
    (hsx : 0 < sigmaXi2) (hv : 0 ≤ v) (ht0 : 0 ≤ theta) (ht1 : theta < 1)
    (e : Fin n → ℝ)
    (htrace : ∑ j : Fin n, e j = 0)
    (hfrob : ∑ j : Fin n, (e j) ^ 2 =
      ((errCorrMatrix n sigmaXi2 v theta) * (errCorrMatrix n sigmaXi2 v theta)).trace)
    (heig : ∀ j : Fin n, |e j| ≤ 1 / 2) :
    -(1 / 2 : ℝ) * ∑ j : Fin n, Real.log (1 + e j) ≤ klBound n sigmaXi2 v theta := by
  calc -(1 / 2 : ℝ) * ∑ j : Fin n, Real.log (1 + e j)
      ≤ (1 / 2 : ℝ) * ∑ j : Fin n, (e j) ^ 2 :=
        kl_spectral_le_half_sum_sq e htrace heig
    _ = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (errCorrMatrix n sigmaXi2 v theta i j) ^ 2 := by
        rw [hfrob, trace_sq_eq_frobenius_sq _ (errCorrMatrix_symm n sigmaXi2 v theta)]
    _ ≤ klBound n sigmaXi2 v theta :=
        errCorrMatrix_half_frobenius_le_klBound hsx hv ht0 ht1

/-- Theorem 5 (KL divergence bound wired through Gershgorin):
    Under the technical condition `2 * (1 - theta) * v ≤ sigmaXi2`,
    given eigenpairs `(e j, u j)` of `E = errCorrMatrix n sigmaXi2 v theta`
    with `u j ≠ 0`, `∑ j, e j = 0`, and `∑ j, (e j)² = tr(E²)`, the bound
    `|e j| ≤ 1 / 2` is *derived* via `eigenvalue_abs_le_half` (not assumed),
    and `theorem5_kl_bound` (via `errCorrMatrix_half_frobenius_le_klBound`)
    yields `-(1/2) ∑ ln(1 + e_j) ≤ klBound n sigmaXi2 v theta`. -/
theorem theorem5_kl_bound_of_eigenvectors {n : ℕ} {sigmaXi2 v theta : ℝ}
    (hsx : 0 < sigmaXi2) (hv : 0 ≤ v) (ht0 : 0 ≤ theta) (ht1 : theta < 1)
    (hcond : 2 * (1 - theta) * v ≤ sigmaXi2)
    (e : Fin n → ℝ) (u : Fin n → Fin n → ℝ)
    (hvec : ∀ j : Fin n, (errCorrMatrix n sigmaXi2 v theta).mulVec (u j) = e j • u j)
    (hne : ∀ j : Fin n, u j ≠ 0)
    (htrace : ∑ j : Fin n, e j = 0)
    (hfrob : ∑ j : Fin n, (e j) ^ 2 =
      ((errCorrMatrix n sigmaXi2 v theta) * (errCorrMatrix n sigmaXi2 v theta)).trace) :
    -(1 / 2 : ℝ) * ∑ j : Fin n, Real.log (1 + e j) ≤ klBound n sigmaXi2 v theta := by
  have heig : ∀ j : Fin n, |e j| ≤ 1 / 2 := fun j =>
    eigenvalue_abs_le_half (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)
      hsx hv ht0 ht1 hcond (e j) (u j) (hvec j) (hne j)
  exact theorem5_kl_bound hsx hv ht0 ht1 e htrace hfrob heig

/-- Theorem 5 (Pinsker power bound):
    Every test of false-alarm rate α satisfying the Pinsker bound
    power ≤ α + √(D/2) has power at most α + √(klBound / 2). -/
theorem theorem5_power_bound {n : ℕ} {sigmaXi2 v theta alpha power D : ℝ}
    (hD : D ≤ klBound n sigmaXi2 v theta)
    (hPinsker : power ≤ alpha + Real.sqrt (D / 2)) :
    power ≤ alpha + Real.sqrt (klBound n sigmaXi2 v theta / 2) := by
  have hsqrt : Real.sqrt (D / 2) ≤ Real.sqrt (klBound n sigmaXi2 v theta / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Theorem 5 (Pinsker power bound wired through Gershgorin and spectral KL):
    Chains `theorem5_kl_bound_of_eigenvectors` into `theorem5_power_bound`,
    connecting Pinsker's divergence directly to `-(1/2) ∑ ln(1 + e_j)`. -/
theorem theorem5_power_bound_of_eigenvectors {n : ℕ} {sigmaXi2 v theta alpha power : ℝ}
    (hsx : 0 < sigmaXi2) (hv : 0 ≤ v) (ht0 : 0 ≤ theta) (ht1 : theta < 1)
    (hcond : 2 * (1 - theta) * v ≤ sigmaXi2)
    (e : Fin n → ℝ) (u : Fin n → Fin n → ℝ)
    (hvec : ∀ j : Fin n, (errCorrMatrix n sigmaXi2 v theta).mulVec (u j) = e j • u j)
    (hne : ∀ j : Fin n, u j ≠ 0)
    (htrace : ∑ j : Fin n, e j = 0)
    (hfrob : ∑ j : Fin n, (e j) ^ 2 =
      ((errCorrMatrix n sigmaXi2 v theta) * (errCorrMatrix n sigmaXi2 v theta)).trace)
    (hPinsker : power ≤ alpha + Real.sqrt ((-(1 / 2 : ℝ) * ∑ j : Fin n, Real.log (1 + e j)) / 2)) :
    power ≤ alpha + Real.sqrt (klBound n sigmaXi2 v theta / 2) :=
  theorem5_power_bound
    (theorem5_kl_bound_of_eigenvectors hsx hv ht0 ht1 hcond e u hvec hne htrace hfrob)
    hPinsker

/-- Theorem 5 (explicit quantifier choice, `Theorem5_choice`):
    For `σ_ξ² > 0`, `v ≥ 0`, `0 ≤ ϑ < 1`, and `η ≥ 0`, if
    `n * v² * (1 - ϑ)³ ≤ 2 * η² * σ_ξ⁴`, then
    `klBound ≤ 2η²` and `α + √(klBound / 2) ≤ α + η`.
    Note: The Gershgorin condition `2(1 - ϑ)v ≤ σ_ξ²` is not required here
    because this lemma bounds `klBound` directly (not `D`); it is only needed
    when invoking `theorem5_kl_bound_of_eigenvectors` / `eigenvalue_abs_le_half`.
    See `theorem5_choice_exists` for existence of `0 < ϑ < 1` satisfying both. -/
theorem theorem5_choice {n : ℕ} {sigmaXi2 v theta alpha eta : ℝ}
    (hsx : 0 < sigmaXi2) (hv : 0 ≤ v) (ht0 : 0 ≤ theta) (ht1 : theta < 1)
    (heta : 0 ≤ eta)
    (hpow : (n : ℝ) * v ^ 2 * (1 - theta) ^ 3 ≤ 2 * eta ^ 2 * sigmaXi2 ^ 2) :
    klBound n sigmaXi2 v theta ≤ 2 * eta ^ 2 ∧
      alpha + Real.sqrt (klBound n sigmaXi2 v theta / 2) ≤ alpha + eta := by
  have hsr_ge : sigmaXi2 ≤ returnVar sigmaXi2 v theta :=
    returnVar_ge_sigmaXi2 hv ht1.le
  have hsr_pos : 0 < returnVar sigmaXi2 v theta :=
    returnVar_pos hsx hv ht1
  have h1t : 0 ≤ 1 - theta := sub_nonneg.mpr ht1.le
  have h1pt : 1 ≤ 1 + theta := by linarith
  have hkl : klBound n sigmaXi2 v theta ≤ 2 * eta ^ 2 := by
    unfold klBound
    have hdiv_le : v / returnVar sigmaXi2 v theta ≤ v / sigmaXi2 :=
      div_le_div_of_nonneg_left hv hsx hsr_ge
    have hsq_le : (v / returnVar sigmaXi2 v theta) ^ 2 ≤ (v / sigmaXi2) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hv hsr_pos.le) hdiv_le 2
    have hnum_le :
        (n : ℝ) * (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 ≤
        (n : ℝ) * (v / sigmaXi2) ^ 2 * (1 - theta) ^ 3 := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have h3 : 0 ≤ (1 - theta) ^ 3 := pow_nonneg h1t 3
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hn) h3
    have hden_le :
        (n : ℝ) * (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / (1 + theta) ≤
        (n : ℝ) * (v / sigmaXi2) ^ 2 * (1 - theta) ^ 3 := by
      calc _ ≤ (n : ℝ) * (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 / 1 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) h1pt
        _ = (n : ℝ) * (v / returnVar sigmaXi2 v theta) ^ 2 * (1 - theta) ^ 3 := div_one _
        _ ≤ _ := hnum_le
    have hfrac : (n : ℝ) * (v / sigmaXi2) ^ 2 * (1 - theta) ^ 3 ≤ 2 * eta ^ 2 := by
      rw [div_pow, show (n : ℝ) * (v ^ 2 / sigmaXi2 ^ 2) * (1 - theta) ^ 3 =
            ((n : ℝ) * v ^ 2 * (1 - theta) ^ 3) / sigmaXi2 ^ 2 by ring]
      rw [div_le_iff₀ (sq_pos_of_pos hsx)]
      exact hpow
    exact le_trans hden_le hfrac
  refine ⟨hkl, ?_⟩
  have hsq : Real.sqrt (klBound n sigmaXi2 v theta / 2) ≤ eta := by
    calc Real.sqrt (klBound n sigmaXi2 v theta / 2)
        ≤ Real.sqrt (eta ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = eta := Real.sqrt_sq heta
  linarith

/-- Existence of a persistence ϑ ∈ (0, 1) meeting both the Gershgorin condition
    and the tolerance η for any n ≥ 1, σ_ξ² > 0, v > 0, η > 0. -/
theorem theorem5_choice_exists (n : ℕ) {sigmaXi2 v eta : ℝ}
    (hsx : 0 < sigmaXi2) (hv : 0 < v) (heta : 0 < eta) :
    ∃ theta : ℝ, 0 < theta ∧ theta < 1 ∧
      2 * (1 - theta) * v ≤ sigmaXi2 ∧
      klBound n sigmaXi2 v theta ≤ 2 * eta ^ 2 := by
  let B : ℝ := 2 * eta ^ 2 * sigmaXi2 ^ 2 / ((n : ℝ) * v ^ 2 + 1)
  have hB : 0 < B := by positivity
  let delta : ℝ := min (1 / 2) (min (sigmaXi2 / (2 * v)) (min B 1))
  have hd_pos : 0 < delta := by
    refine lt_min (by norm_num) (lt_min (by positivity) (lt_min hB (by norm_num)))
  have hd_half : delta ≤ 1 / 2 := min_le_left _ _
  have hd_cond : delta ≤ sigmaXi2 / (2 * v) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd_B : delta ≤ B := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  refine ⟨1 - delta, by linarith, by linarith, ?_, ?_⟩
  · have hsub : 1 - (1 - delta) = delta := by ring
    rw [hsub]
    have := (le_div_iff₀ (show 0 < 2 * v by positivity)).mp hd_cond
    linarith
  · have hpow : (n : ℝ) * v ^ 2 * (1 - (1 - delta)) ^ 3 ≤ 2 * eta ^ 2 * sigmaXi2 ^ 2 := by
      rw [show 1 - (1 - delta) = delta by ring]
      have hd3 : delta ^ 3 ≤ delta := by nlinarith [sq_nonneg delta]
      have hnv : (n : ℝ) * v ^ 2 ≤ (n : ℝ) * v ^ 2 + 1 := by linarith
      calc (n : ℝ) * v ^ 2 * delta ^ 3
          ≤ ((n : ℝ) * v ^ 2 + 1) * delta := by
            have hnv0 : 0 ≤ (n : ℝ) * v ^ 2 := by positivity
            exact le_trans (mul_le_mul_of_nonneg_left hd3 hnv0)
              (mul_le_mul_of_nonneg_right hnv hd_pos.le)
        _ ≤ ((n : ℝ) * v ^ 2 + 1) * B :=
            mul_le_mul_of_nonneg_left hd_B (by positivity)
        _ = 2 * eta ^ 2 * sigmaXi2 ^ 2 := by
            dsimp [B]
            field_simp [show (n : ℝ) * v ^ 2 + 1 ≠ 0 by positivity]
    exact (theorem5_choice (alpha := 0) hsx hv.le (by linarith) (by linarith) heta.le hpow).1

/-! ## Section 7: Companion Proposition cr:prop:terminal (Proposition4) -/

/-- Backward induction core of Proposition cr:prop:terminal:
    If p_n = Y, prices are adapted (E[p_t | F_t] = p_t), and conditional expected
    returns vanish (E[p_{t+1} - p_t | F_t] = 0), then p_t = E[Y | F_t] for all t ≤ n. -/
theorem terminal_payout_eq {X : Type*} (n : ℕ)
    (condExp : ℕ → X → X)
    (sub : X → X → X)
    (zero : X)
    (h_sub_eq : ∀ a b, sub a b = zero → a = b)
    (h_lin : ∀ t a b, condExp t (sub a b) = sub (condExp t a) (condExp t b))
    (h_tower : ∀ t a, condExp t (condExp (t + 1) a) = condExp t a)
    (p : ℕ → X) (Y : X)
    (h_term : p n = Y)
    (h_adapted : ∀ t, t ≤ n → condExp t (p t) = p t)
    (h_fair : ∀ t, t < n → condExp t (sub (p (t + 1)) (p t)) = zero) :
    ∀ t, t ≤ n → p t = condExp t Y := by
  intro t ht
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
  induction k generalizing t with
  | zero =>
    have htn : t = n := by omega
    subst htn
    calc p t = condExp t (p t) := (h_adapted t le_rfl).symm
      _ = condExp t Y := by rw [h_term]
  | succ k ih =>
    have ht_lt : t < n := by omega
    have h_next : p (t + 1) = condExp (t + 1) Y := ih (t + 1) (by omega) (by omega)
    have h_step : condExp t (p (t + 1)) = p t := by
      have hf := h_fair t ht_lt
      rw [h_lin, h_adapted t ht_lt.le] at hf
      exact h_sub_eq _ _ hf
    calc p t = condExp t (p (t + 1)) := h_step.symm
      _ = condExp t (condExp (t + 1) Y) := by rw [h_next]
      _ = condExp t Y := h_tower t Y

/-! ## Section 8: Companion Proposition cr:prop:panel (strict Jensen step) -/

/-- Strict AM-HM / Cauchy-Schwarz inequality proved purely via Lagrange's identity:
    If y > 0, μ_j ≥ 0, not all μ_j are equal, and γ₀ = (1/n) ∑ μ_j, then
    F'(y) = n / (y + γ₀) - ∑ 1 / (y + μ_j) < 0. -/
theorem panel_kl_deriv_neg {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y)
    (mu : Fin n → ℝ) (hmu : ∀ j : Fin n, 0 ≤ mu j)
    (hne : ∃ i j : Fin n, mu i ≠ mu j) :
    let gamma0 := (∑ j : Fin n, mu j) / (n : ℝ)
    (n : ℝ) / (y + gamma0) - ∑ j : Fin n, 1 / (y + mu j) < 0 := by
  intro gamma0
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_x : ∑ j : Fin n, (y + mu j) = (n : ℝ) * (y + gamma0) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp [gamma0]
    field_simp [hn_pos.ne']
  have hden_pos : ∀ j : Fin n, 0 < y + mu j := fun j => by linarith [hmu j]
  have hsum_pos : 0 < (n : ℝ) * (y + gamma0) := by
    rw [← hsum_x]
    exact Finset.sum_pos (fun j _ => hden_pos j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hkey :
      (∑ i : Fin n, (y + mu i)) * (∑ j : Fin n, 1 / (y + mu j)) - (n : ℝ) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (mu i - mu j) ^ 2 / ((y + mu i) * (y + mu j)) := by
    have hdouble :
        2 * (∑ i : Fin n, (y + mu i)) * (∑ j : Fin n, 1 / (y + mu j)) - 2 * (n : ℝ) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (mu i - mu j) ^ 2 / ((y + mu i) * (y + mu j)) := by
      have h1 :
          ∑ i : Fin n, ∑ j : Fin n, (y + mu i) / (y + mu j) =
          (∑ i : Fin n, (y + mu i)) * (∑ j : Fin n, 1 / (y + mu j)) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      have h2 :
          ∑ i : Fin n, ∑ j : Fin n, (y + mu j) / (y + mu i) =
          ∑ i : Fin n, ∑ j : Fin n, (y + mu i) / (y + mu j) :=
        Finset.sum_comm
      have h3 : ∑ _i : Fin n, ∑ _j : Fin n, (2 : ℝ) = 2 * (n : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
      have hcomb :
          ∑ i : Fin n, ∑ j : Fin n,
            ((y + mu i) / (y + mu j) + (y + mu j) / (y + mu i) - 2) =
          ∑ i : Fin n, ∑ j : Fin n,
            (mu i - mu j) ^ 2 / ((y + mu i) * (y + mu j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hi : y + mu i ≠ 0 := (hden_pos i).ne'
        have hj : y + mu j ≠ 0 := (hden_pos j).ne'
        field_simp [hi, hj]
        ring
      rw [← hcomb]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h2, h1, h3]
      ring
    linarith [hdouble]
  have hrhs_pos :
      0 < ∑ i : Fin n, ∑ j : Fin n,
        (mu i - mu j) ^ 2 / ((y + mu i) * (y + mu j)) := by
    obtain ⟨i0, j0, hij⟩ := hne
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ =>
      div_nonneg (sq_nonneg _) (mul_nonneg (hden_pos i).le (hden_pos j).le)) ?_
    refine ⟨i0, Finset.mem_univ i0, Finset.sum_pos' (fun j _ =>
      div_nonneg (sq_nonneg _) (mul_nonneg (hden_pos i0).le (hden_pos j).le)) ?_⟩
    exact ⟨j0, Finset.mem_univ j0,
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hij)) (mul_pos (hden_pos i0) (hden_pos j0))⟩
  have hprod_gt : (n : ℝ) ^ 2 < (n : ℝ) * (y + gamma0) * ∑ j : Fin n, 1 / (y + mu j) := by
    rw [← hsum_x]
    linarith [hkey, hrhs_pos]
  have hdiv : (n : ℝ) / (y + gamma0) < ∑ j : Fin n, 1 / (y + mu j) := by
    have hgy_pos : 0 < y + gamma0 := by
      have : 0 < (n : ℝ) * (y + gamma0) := hsum_pos
      nlinarith
    rw [div_lt_iff₀ hgy_pos]
    have : (n : ℝ) < (∑ j : Fin n, 1 / (y + mu j)) * (y + gamma0) := by
      nlinarith [hprod_gt, hn_pos]
    exact this
  linarith [hdiv]

/-- Strict antitonicity of the panel KL objective F(y) = n ln(y + γ₀) - ∑ ln(y + μ_j) on (0, ∞). -/
theorem panel_kl_strictAnti {n : ℕ} (hn : 0 < n)
    (mu : Fin n → ℝ) (hmu : ∀ j : Fin n, 0 ≤ mu j)
    (hne : ∃ i j : Fin n, mu i ≠ mu j) :
    let gamma0 := (∑ j : Fin n, mu j) / (n : ℝ)
    StrictAntiOn (fun y : ℝ => (n : ℝ) * Real.log (y + gamma0) -
      ∑ j : Fin n, Real.log (y + mu j)) (Set.Ioi 0) := by
  intro gamma0
  let F : ℝ → ℝ := fun y => (n : ℝ) * Real.log (y + gamma0) -
    ∑ j : Fin n, Real.log (y + mu j)
  have hgamma0_nonneg : 0 ≤ gamma0 :=
    div_nonneg (Finset.sum_nonneg fun j _ => hmu j) (Nat.cast_nonneg n)
  have hderiv : ∀ y : ℝ, 0 < y →
      HasDerivAt F ((n : ℝ) / (y + gamma0) - ∑ j : Fin n, 1 / (y + mu j)) y := by
    intro y hy
    have h1 : HasDerivAt (fun s : ℝ => (n : ℝ) * Real.log (s + gamma0))
        ((n : ℝ) / (y + gamma0)) y := by
      have hlog : HasDerivAt (fun s : ℝ => Real.log (s + gamma0)) (1 / (y + gamma0)) y := by
        simpa using ((hasDerivAt_id y).add_const gamma0).log (by dsimp; linarith)
      simpa [div_eq_mul_inv] using hlog.const_mul (n : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => ∑ j : Fin n, Real.log (s + mu j))
        (∑ j : Fin n, 1 / (y + mu j)) y := by
      simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => by
        simpa using ((hasDerivAt_id y).add_const (mu j)).log (by dsimp; linarith [hmu j]))
    exact h1.sub h2
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro y hy
    exact (hderiv y (Set.mem_Ioi.mp hy)).continuousAt.continuousWithinAt
  · intro y hy
    have hy_pos : 0 < y := by simpa [interior_Ioi] using hy
    rw [(hderiv y hy_pos).deriv]
    exact panel_kl_deriv_neg hn hy_pos mu hmu hne

/-! ## Section 9: Concrete nonvacuous witnesses -/

/-- Exact persistence threshold for v / σ_ξ² = 16: ϑ ≥ 31/32 = 0.96875. -/
theorem witness_threshold_16 :
    2 * (1 - (31 / 32 : ℝ)) * (16 * (16 / 10000 : ℝ)) = (16 / 10000 : ℝ) := by
  norm_num

/-- Worked example witness from Table 1 (n=600, σ_ξ=0.04, v=0.0256, ϑ=0.99):
    condition holds (ratio 0.32 ≤ 1) and klBound < 0.0444. -/
theorem witness_table1_theta099 :
    2 * (1 - (99 / 100 : ℝ)) * (256 / 10000 : ℝ) ≤ (16 / 10000 : ℝ) ∧
    klBound 600 (16 / 10000 : ℝ) (256 / 10000 : ℝ) (99 / 100 : ℝ) < (444 / 10000 : ℝ) := by
  constructor
  · norm_num
  · unfold klBound returnVar
    norm_num

/-- Nonvacuous instantiation of `theorem5_choice`:
    n=600, σ_ξ²=0.0016, v=0.0256, α=0.05, η=0.05, ϑ=0.999. -/
theorem witness_theorem5_choice :
    klBound 600 (16 / 10000 : ℝ) (256 / 10000 : ℝ) (999 / 1000 : ℝ) ≤
      2 * (5 / 100 : ℝ) ^ 2 ∧
    (5 / 100 : ℝ) +
      Real.sqrt (klBound 600 (16 / 10000 : ℝ) (256 / 10000 : ℝ) (999 / 1000 : ℝ) / 2) ≤
      (10 / 100 : ℝ) := by
  have h := theorem5_choice (n := 600)
    (sigmaXi2 := (16 / 10000 : ℝ)) (v := (256 / 10000 : ℝ))
    (theta := (999 / 1000 : ℝ)) (alpha := (5 / 100 : ℝ)) (eta := (5 / 100 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [show (5 / 100 : ℝ) + (5 / 100 : ℝ) = (10 / 100 : ℝ) by norm_num] using h

/-- Nonvacuous instantiation of `panel_kl_deriv_neg` with μ = (1/10, 1/5, 1/2), y = 1/2. -/
theorem witness_panel_kl_deriv_neg :
    let mu : Fin 3 → ℝ := ![1 / 10, 1 / 5, 1 / 2]
    (3 : ℝ) / ((1 / 2 : ℝ) + (∑ j : Fin 3, mu j) / 3) -
      ∑ j : Fin 3, 1 / ((1 / 2 : ℝ) + mu j) < 0 := by
  refine panel_kl_deriv_neg (n := 3) (by norm_num) (y := 1 / 2) (by norm_num)
    ![1 / 10, 1 / 5, 1 / 2] ?_ ?_
  · intro j
    fin_cases j <;> norm_num
  · refine ⟨0, 2, ?_⟩
    norm_num

/-- Nonvacuous instantiation of `theorem5_kl_bound_of_eigenvectors` (and hence
    `theorem5_kl_bound` and `eigenvalue_abs_le_half`) at n = 2, σ_ξ² = 1, v = 1, ϑ = 1/2,
    where E = [[0, -1/8], [-1/8, 0]] has eigenpairs (-1/8, ![1, 1]) and (1/8, ![1, -1]). -/
theorem witness_theorem5_kl_bound_n2 :
    let e : Fin 2 → ℝ := ![-(1 / 8), 1 / 8]
    (-(1 / 2 : ℝ) * ∑ j : Fin 2, Real.log (1 + e j)) ≤ klBound 2 1 1 (1 / 2) := by
  refine theorem5_kl_bound_of_eigenvectors (n := 2) (sigmaXi2 := 1) (v := 1) (theta := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ![-(1 / 8), 1 / 8] (fun j => if j = 0 then ![1, 1] else ![1, -1]) ?_ ?_ ?_ ?_
  · intro j
    ext i
    fin_cases j <;> fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, errCorrMatrix, gammaEntry, returnVar] <;>
      norm_num
  · intro j h
    have h0 := congrFun h 0
    fin_cases j <;> simp at h0
  · simp [Fin.sum_univ_two]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
          errCorrMatrix, gammaEntry, returnVar]
    norm_num

/-- Nonvacuous instantiation of `theorem5_power_bound` using `witness_theorem5_kl_bound_n2`. -/
theorem witness_theorem5_power_bound :
    let e : Fin 2 → ℝ := ![-(1 / 8), 1 / 8]
    (5 / 100 : ℝ) + Real.sqrt ((-(1 / 2 : ℝ) * ∑ j : Fin 2, Real.log (1 + e j)) / 2) ≤
      (5 / 100 : ℝ) + Real.sqrt (klBound 2 1 1 (1 / 2) / 2) :=
  theorem5_power_bound witness_theorem5_kl_bound_n2 le_rfl

/-- Nonvacuous instantiation of `theorem5_choice_exists` at n = 600, σ_ξ² = 0.0016,
    v = 0.0256, η = 0.05. -/
theorem witness_theorem5_choice_exists :
    ∃ theta : ℝ, 0 < theta ∧ theta < 1 ∧
      2 * (1 - theta) * (256 / 10000 : ℝ) ≤ (16 / 10000 : ℝ) ∧
      klBound 600 (16 / 10000 : ℝ) (256 / 10000 : ℝ) theta ≤ 2 * (5 / 100 : ℝ) ^ 2 :=
  theorem5_choice_exists 600 (by norm_num) (by norm_num) (by norm_num)

/-- Nonvacuous instantiation of `terminal_payout_eq` over ℝ with constant fair price. -/
theorem witness_terminal_payout_eq :
    ∀ t, t ≤ 2 → (fun _ : ℕ => (1 : ℝ)) t = (fun _ : ℕ => fun x : ℝ => x) t 1 :=
  terminal_payout_eq (X := ℝ) 2 (fun _ x => x) (· - ·) 0
    (fun _ _ h => sub_eq_zero.mp h) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ => 1) 1 rfl (fun _ _ => rfl) (fun _ _ => by simp)

/-- Nonvacuous instantiation of `panel_kl_strictAnti` with μ = (1/10, 1/5, 1/2), 1/2 < 1. -/
theorem witness_panel_kl_strictAnti :
    let mu : Fin 3 → ℝ := ![1 / 10, 1 / 5, 1 / 2]
    let gamma0 := (∑ j : Fin 3, mu j) / (3 : ℝ)
    (3 : ℝ) * Real.log (1 + gamma0) - ∑ j : Fin 3, Real.log (1 + mu j) <
      (3 : ℝ) * Real.log (1 / 2 + gamma0) - ∑ j : Fin 3, Real.log (1 / 2 + mu j) := by
  have h := panel_kl_strictAnti (n := 3) (by norm_num) ![1 / 10, 1 / 5, 1 / 2]
    (fun j => by fin_cases j <;> norm_num) ⟨0, 2, by norm_num⟩
  exact h (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 2))
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1)) (by norm_num : (1 / 2 : ℝ) < 1)

/-! ## Section 10: Axiom audit for every main theorem -/

#print axioms theorem5_kl_bound
#print axioms theorem5_kl_bound_of_eigenvectors
#print axioms theorem5_power_bound
#print axioms theorem5_power_bound_of_eigenvectors
#print axioms theorem5_choice
#print axioms theorem5_choice_exists
#print axioms terminal_payout_eq
#print axioms panel_kl_deriv_neg
#print axioms panel_kl_strictAnti
#print axioms gershgorin_bound_of_eigenvector
#print axioms errCorrMatrix_trace_zero
#print axioms errCorrMatrix_isHermitian
#print axioms log_ineq_lower
#print axioms log_ineq_upper
#print axioms errCorrMatrix_half_frobenius_le_klBound
#print axioms witness_threshold_16
#print axioms witness_table1_theta099
#print axioms witness_theorem5_choice
#print axioms witness_panel_kl_deriv_neg
#print axioms witness_theorem5_kl_bound_n2
#print axioms witness_theorem5_power_bound
#print axioms witness_theorem5_choice_exists
#print axioms witness_terminal_payout_eq
#print axioms witness_panel_kl_strictAnti

end Result5
