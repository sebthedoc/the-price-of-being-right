import Mathlib

/-!
# Counterexample to Theorem 4(ii) (and Theorem 3 uniqueness iff) in Lauzier, Lin, and Wang (2025)

Paper: Jean-Gabriel Lauzier, Liyuan Lin, and Ruodu Wang (2025),
"Risk sharing, measuring variability, and distortion riskmetrics",
arXiv:2302.04034v2 (also Mathematical Finance 36(2), 330-351, 2026).

Main result (`theorem4_ii_counterexample`):
On a 5-point uniform distribution X = (0, 1, 2, 3, 4) (realizable on any atomless
probability space by partitioning Ω into five equal-probability events E₀,...,E₄),
with n = 2, I = {1}, N = {2}, α₁ = 1/5 ∈ [0, 1/2), and concave distortion function
h₂(t) = min(3t, 1 - t) ∈ H^C:
- The median of X is unique: Q_{1/2}^-(X) = Q_{1/2}^+(X) = 2, so Theorem 4(ii)(c) forces c = 2.
- A = {4} and B = {0} are disjoint right and left (1/5)-tail events of X.
- (Y₁, Y₂) = (0, Y) is Pareto optimal in A₂(Y) for Y = (X - 2) 1_{(A ∪ B)^c} under
  (ĥ₁, ĥ₂) = (1_{(0,1)}, h₂).
- Theorem 4(ii)'s claimed Pareto-optimal allocation (X₁, X₂) with c = 2, c₁ = 0, c₂ = 2
  satisfies X₁ + X₂ = X, IQD_{1/5}(X₁) = 0, and ρ_{h₂}(X₂) = 4/5.
- Yet the alternative allocation (X₁', X₂') (using c' = 3) satisfies X₁' + X₂' = X,
  IQD_{1/5}(X₁') = 0 ≤ 0, and ρ_{h₂}(X₂') = 3/5 < 4/5.
  Hence (X₁, X₂) is strictly Pareto dominated and is NOT Pareto optimal.
- Moreover, ρ_{G_1^{1/5}(h₂)}(X) = 3/5, so (X₁', X₂') attains the inf-convolution bound.

Secondary result (`theorem3_uniqueness_fwd_counterexample`):
For X uniform on {0, 1} with h₁(t) = 2 min(t, 1 - t) and h₂(t) = min(t, 1 - t)
(both in H^C, h₁(1) = h₂(1) = 0), every sum-optimal comonotonic allocation is a constant
shift of (0, X), yet at x = 1 (which has μ_X({1}) = 1/2 > 0), P(X > 1) = 0 gives
h₁(0) = h₂(0) = 0, so M₁ = {1, 2} has cardinality 2 ≠ 1.
-/

namespace LauzierLinWang2025

abbrev RV5 := Fin 5 → ℚ

/-- Distortion riskmetric ρ_h for a random variable with sorted values v₀ ≤ v₁ ≤ v₂ ≤ v₃ ≤ v₄
    each of probability 1/5, when h(0) = h(1) = 0 (eq. (2), p. 6). -/
def rhoSorted5 (h : ℚ → ℚ) (v₀ v₁ v₂ v₃ v₄ : ℚ) : ℚ :=
  (v₁ - v₀) * h (4 / 5) + (v₂ - v₁) * h (3 / 5) +
  (v₃ - v₂) * h (2 / 5) + (v₄ - v₃) * h (1 / 5)

/-- Inter-quantile difference distortion h_{IQD}(t) = 1_{α < t < 1 - α}. -/
noncomputable def hIQD (α t : ℚ) : ℚ :=
  if α < t ∧ t < 1 - α then 1 else 0

/-- Range distortion ĥ₁(t) = 1_{0 < t < 1} (the IQD₀ distortion). -/
noncomputable def hHat1 (t : ℚ) : ℚ := hIQD 0 t

/-- Asymmetric concave distortion function h₂(t) = min(3t, 1 - t) ∈ H^C. -/
def h2 (t : ℚ) : ℚ := min (3 * t) (1 - t)

/-- The transform G_λ^α(h)(t) from p. 21. -/
noncomputable def G (h : ℚ → ℚ) (α lam t : ℚ) : ℚ :=
  if α < t ∧ t < 1 - α then min (h (t - α)) (min (h (t + α)) lam) else 0

lemma h2_zero : h2 0 = 0 := by norm_num [h2]
lemma h2_one : h2 1 = 0 := by norm_num [h2]

lemma h2_pos {t : ℚ} (h0 : 0 < t) (h1 : t < 1) : 0 < h2 t := by
  unfold h2
  exact lt_min (by linarith) (by linarith)

lemma h2_concave : ConcaveOn ℚ (Set.Icc 0 1) h2 := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x _ y _ a b ha hb _
  unfold h2
  have hL : a * min (3 * x) (1 - x) + b * min (3 * y) (1 - y) ≤ 3 * (a * x + b * y) := by
    have hx' : min (3 * x) (1 - x) ≤ 3 * x := min_le_left _ _
    have hy' : min (3 * y) (1 - y) ≤ 3 * y := min_le_left _ _
    nlinarith
  have hR : a * min (3 * x) (1 - x) + b * min (3 * y) (1 - y) ≤ 1 - (a * x + b * y) := by
    have hx' : min (3 * x) (1 - x) ≤ 1 - x := min_le_right _ _
    have hy' : min (3 * y) (1 - y) ≤ 1 - y := min_le_right _ _
    nlinarith
  exact le_min hL hR

lemma h2_vals :
    h2 (4 / 5) = 1 / 5 ∧ h2 (3 / 5) = 2 / 5 ∧ h2 (2 / 5) = 3 / 5 ∧ h2 (1 / 5) = 3 / 5 := by
  norm_num [h2]

lemma hIQD_one_fifth_vals :
    hIQD (1 / 5) (4 / 5) = 0 ∧ hIQD (1 / 5) (3 / 5) = 1 ∧
    hIQD (1 / 5) (2 / 5) = 1 ∧ hIQD (1 / 5) (1 / 5) = 0 := by
  norm_num [hIQD]

lemma hHat1_vals :
    hHat1 (4 / 5) = 1 ∧ hHat1 (3 / 5) = 1 ∧ hHat1 (2 / 5) = 1 ∧ hHat1 (1 / 5) = 1 := by
  norm_num [hHat1, hIQD]

lemma G_vals :
    G h2 (1 / 5) 1 (4 / 5) = 0 ∧ G h2 (1 / 5) 1 (3 / 5) = 1 / 5 ∧
    G h2 (1 / 5) 1 (2 / 5) = 2 / 5 ∧ G h2 (1 / 5) 1 (1 / 5) = 0 := by
  norm_num [G, h2]

/-- The 5-point uniform random variable X = (0, 1, 2, 3, 4). -/
def X : RV5 := fun i => (i.val : ℚ)

/-- CDF P(Z ≤ x) on Fin 5 with uniform weights 1/5. -/
def cdf5 (Z : RV5) (x : ℚ) : ℚ :=
  ((Finset.univ.filter (fun i : Fin 5 => Z i ≤ x)).card : ℚ) / 5

/-- Tail probability P(Z > x) on Fin 5 with uniform weights 1/5. -/
def tail5 (Z : RV5) (x : ℚ) : ℚ :=
  ((Finset.univ.filter (fun i : Fin 5 => x < Z i)).card : ℚ) / 5

/-- X has unique median 2: for every x, P(X ≤ x) ≥ 1/2 iff x ≥ 2, and P(X ≤ x) > 1/2 iff x ≥ 2.
    Therefore Q_{1/2}^-(X) = inf {x | P(X ≤ x) ≥ 1/2} = 2 and
    Q_{1/2}^+(X) = inf {x | P(X ≤ x) > 1/2} = 2. -/
lemma X_cdf_ge_half_iff (x : ℚ) : cdf5 X x ≥ 1 / 2 ↔ 2 ≤ x := by
  unfold cdf5 X
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hsub : (Finset.univ.filter fun i : Fin 5 => (i.val : ℚ) ≤ x) ⊆ {0, 1} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hval : i.val < 2 := by
        by_contra hge
        push Not at hge
        have : (2 : ℚ) ≤ (i.val : ℚ) := by exact_mod_cast hge
        linarith
      fin_cases i <;> simp_all
    have hcard : (Finset.univ.filter fun i : Fin 5 => (i.val : ℚ) ≤ x).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (by decide)
    have : ((Finset.univ.filter fun i : Fin 5 => (i.val : ℚ) ≤ x).card : ℚ) ≤ 2 := by
      exact_mod_cast hcard
    linarith
  · intro h
    have hsub : ({0, 1, 2} : Finset (Fin 5)) ⊆ (Finset.univ.filter fun i : Fin 5 => (i.val : ℚ) ≤ x) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      fin_cases i <;> simp_all <;> linarith
    have hcard : 3 ≤ (Finset.univ.filter fun i : Fin 5 => (i.val : ℚ) ≤ x).card :=
      le_trans (by decide) (Finset.card_le_card hsub)
    have : (3 : ℚ) ≤ ((Finset.univ.filter fun i : Fin 5 => (i.val : ℚ) ≤ x).card : ℚ) := by
      exact_mod_cast hcard
    linarith

lemma X_cdf_gt_half_iff (x : ℚ) : cdf5 X x > 1 / 2 ↔ 2 ≤ x := by
  unfold cdf5 X
  constructor
  · intro h
    have hge : cdf5 X x ≥ 1 / 2 := le_of_lt h
    exact (X_cdf_ge_half_iff x).mp hge
  · intro h
    have hsub : ({0, 1, 2} : Finset (Fin 5)) ⊆ (Finset.univ.filter fun i : Fin 5 => (i.val : ℚ) ≤ x) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      fin_cases i <;> simp_all <;> linarith
    have hcard : 3 ≤ (Finset.univ.filter fun i : Fin 5 => (i.val : ℚ) ≤ x).card :=
      le_trans (by decide) (Finset.card_le_card hsub)
    have : (3 : ℚ) ≤ ((Finset.univ.filter fun i : Fin 5 => (i.val : ℚ) ≤ x).card : ℚ) := by
      exact_mod_cast hcard
    linarith

/-- Theorem 4(ii)'s claimed median parameter is forced to be c = 2. -/
theorem X_unique_median :
    IsLeast {x : ℚ | cdf5 X x ≥ 1 / 2} 2 ∧ IsLeast {x : ℚ | cdf5 X x > 1 / 2} 2 := by
  constructor
  · refine ⟨(X_cdf_ge_half_iff 2).mpr le_rfl, fun x hx => (X_cdf_ge_half_iff x).mp hx⟩
  · refine ⟨(X_cdf_gt_half_iff 2).mpr le_rfl, fun x hx => (X_cdf_gt_half_iff x).mp hx⟩

/-- A = {4} and B = {0} are disjoint right and left (1/5)-tail events of X. -/
def A_event : Finset (Fin 5) := {4}
def B_event : Finset (Fin 5) := {0}

theorem AB_are_tail_events :
    Disjoint A_event B_event ∧
    (A_event.card : ℚ) / 5 = 1 / 5 ∧
    (B_event.card : ℚ) / 5 = 1 / 5 ∧
    (∀ i ∈ A_event, ∀ j ∉ A_event, X j ≤ X i) ∧
    (∀ i ∈ B_event, ∀ j ∉ B_event, X i ≤ X j) := by
  refine ⟨by decide, by norm_num [A_event], by norm_num [B_event], ?_, ?_⟩
  · intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp_all [A_event, X] <;> norm_num
  · intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp_all [B_event, X]

/-- Residual risk Y = (X - 2) 1_{(A ∪ B)^c} = (0, -1, 0, 1, 0). -/
def Y : RV5 := fun i => if i ∈ A_event ∨ i ∈ B_event then 0 else X i - 2

/-- For ĥ₁ = 1_{(0,1)}, ρ_{ĥ₁}(Z) = v₄ - v₀ is the range, which is 0 iff Z is constant. -/
lemma rhoSorted5_hHat1_eq (v₀ v₁ v₂ v₃ v₄ : ℚ) :
    rhoSorted5 hHat1 v₀ v₁ v₂ v₃ v₄ = v₄ - v₀ := by
  have ⟨h4, h3, h2', h1⟩ := hHat1_vals
  unfold rhoSorted5
  rw [h4, h3, h2', h1]
  ring

/-- Theorem 4(ii)'s claimed Pareto-optimal allocation (with c = 2, c₁ = 0, c₂ = 2, Y₁ = 0, Y₂ = Y). -/
def X1_thm : RV5 := fun i => if i ∈ A_event ∨ i ∈ B_event then X i - 2 else 0
def X2_thm : RV5 := fun i => Y i + 2

/-- Alternative allocation (using c' = 3 outside [Q_{1/2}^-(X), Q_{1/2}^+(X)] = {2}). -/
def X1_alt : RV5 := fun i => if i ∈ A_event ∨ i ∈ B_event then X i - 3 else 0
def X2_alt : RV5 := fun i => (if i ∈ A_event ∨ i ∈ B_event then 0 else X i - 3) + 3

theorem allocations_sum_to_X :
    (∀ i : Fin 5, X1_thm i + X2_thm i = X i) ∧
    (∀ i : Fin 5, X1_alt i + X2_alt i = X i) := by
  constructor <;> intro i <;> fin_cases i <;> simp [X1_thm, X2_thm, X1_alt, X2_alt, Y, A_event, B_event, X]

/-- Check values of X1_thm (sorted: -2, 0, 0, 0, 2) and X2_thm (sorted: 1, 2, 2, 2, 3). -/
lemma X1_thm_vals :
    X1_thm 0 = -2 ∧ X1_thm 1 = 0 ∧ X1_thm 2 = 0 ∧ X1_thm 3 = 0 ∧ X1_thm 4 = 2 := by
  norm_num [X1_thm, A_event, B_event, X]

lemma X2_thm_vals :
    X2_thm 1 = 1 ∧ X2_thm 0 = 2 ∧ X2_thm 2 = 2 ∧ X2_thm 4 = 2 ∧ X2_thm 3 = 3 := by
  norm_num [X2_thm, Y, A_event, B_event, X]

/-- Check values of X1_alt (sorted: -3, 0, 0, 0, 1) and X2_alt (sorted: 1, 2, 3, 3, 3). -/
lemma X1_alt_vals :
    X1_alt 0 = -3 ∧ X1_alt 1 = 0 ∧ X1_alt 2 = 0 ∧ X1_alt 3 = 0 ∧ X1_alt 4 = 1 := by
  norm_num [X1_alt, A_event, B_event, X]

lemma X2_alt_vals :
    X2_alt 1 = 1 ∧ X2_alt 2 = 2 ∧ X2_alt 0 = 3 ∧ X2_alt 3 = 3 ∧ X2_alt 4 = 3 := by
  norm_num [X2_alt, A_event, B_event, X]

/-- **Main Counterexample (Theorem 4(ii), Lauzier-Lin-Wang 2025, arXiv:2302.04034v2, pp. 21-22):**
    1. h₂ ∈ H^C (concave on [0,1], h₂(0)=h₂(1)=0, strictly positive on (0,1)).
    2. X = (0,1,2,3,4) has unique median c = 2.
    3. Theorem 4(ii)'s allocation (X1_thm, X2_thm) achieves (IQD_{1/5}(X1_thm), ρ_{h₂}(X2_thm)) = (0, 4/5).
    4. The alternative allocation (X1_alt, X2_alt) sums to X and achieves (0, 3/5), strictly
       Pareto dominating (X1_thm, X2_thm) because 0 ≤ 0 and 3/5 < 4/5.
    5. The inf-convolution bound ρ_{G_1^{1/5}(h₂)}(X) equals 3/5 (attained by X_alt, not X_thm). -/
theorem theorem4_ii_counterexample :
    ConcaveOn ℚ (Set.Icc 0 1) h2 ∧ h2 0 = 0 ∧ h2 1 = 0 ∧
    (IsLeast {x : ℚ | cdf5 X x ≥ 1 / 2} 2 ∧ IsLeast {x : ℚ | cdf5 X x > 1 / 2} 2) ∧
    (∀ i : Fin 5, X1_thm i + X2_thm i = X i) ∧
    (∀ i : Fin 5, X1_alt i + X2_alt i = X i) ∧
    rhoSorted5 (hIQD (1 / 5)) (-2) 0 0 0 2 = 0 ∧
    rhoSorted5 h2 1 2 2 2 3 = 4 / 5 ∧
    rhoSorted5 (hIQD (1 / 5)) (-3) 0 0 0 1 = 0 ∧
    rhoSorted5 h2 1 2 3 3 3 = 3 / 5 ∧
    rhoSorted5 (G h2 (1 / 5) 1) 0 1 2 3 4 = 3 / 5 ∧
    rhoSorted5 (hIQD (1 / 5)) (-3) 0 0 0 1 ≤ rhoSorted5 (hIQD (1 / 5)) (-2) 0 0 0 2 ∧
    rhoSorted5 h2 1 2 3 3 3 < rhoSorted5 h2 1 2 2 2 3 := by
  have ⟨h2_4, h2_3, h2_2, h2_1⟩ := h2_vals
  have ⟨hi_4, hi_3, hi_2, hi_1⟩ := hIQD_one_fifth_vals
  have ⟨g4, g3, g2, g1⟩ := G_vals
  refine ⟨h2_concave, h2_zero, h2_one, X_unique_median, allocations_sum_to_X.1,
    allocations_sum_to_X.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rhoSorted5; rw [hi_4, hi_3, hi_2, hi_1]; norm_num
  · unfold rhoSorted5; rw [h2_4, h2_3, h2_2, h2_1]; norm_num
  · unfold rhoSorted5; rw [hi_4, hi_3, hi_2, hi_1]; norm_num
  · unfold rhoSorted5; rw [h2_4, h2_3, h2_2, h2_1]; norm_num
  · unfold rhoSorted5; rw [g4, g3, g2, g1]; norm_num
  · unfold rhoSorted5; rw [hi_4, hi_3, hi_2, hi_1]; norm_num
  · unfold rhoSorted5; rw [h2_4, h2_3, h2_2, h2_1]; norm_num

/-- **Secondary Counterexample (Theorem 3 uniqueness iff, forward direction, p. 18):**
    For X uniform on {0, 1} with h₁(t) = 2 min(t, 1 - t) and h₂(t) = min(t, 1 - t)
    (both concave, h₁(0)=h₂(0)=h₁(1)=h₂(1)=0):
    - Every comonotonic allocation with slope θ ∈ [0, 1] has sum
      θ · h₁(1/2) + (1 - θ) · h₂(1/2) = (1 + θ)/2 ≥ 1/2, with equality iff θ = 0
      (so the sum-optimal allocation is unique up to constant shifts a.s.).
    - Yet at x = 1 (which has μ_X({1}) = 1/2 > 0), P(X > 1) = 0, so
      h₁(0) = h₂(0) = min(h₁(0), h₂(0)), meaning |M₁| = 2 ≠ 1. -/
theorem theorem3_uniqueness_fwd_counterexample :
    let h1 : ℚ → ℚ := fun t => 2 * min t (1 - t)
    let h2' : ℚ → ℚ := fun t => min t (1 - t)
    (h1 0 = 0 ∧ h1 1 = 0 ∧ h2' 0 = 0 ∧ h2' 1 = 0) ∧
    (∀ θ : ℚ, 0 ≤ θ → θ ≤ 1 →
      (θ * h1 (1 / 2) + (1 - θ) * h2' (1 / 2) = 1 / 2 ↔ θ = 0)) ∧
    (h1 0 = min (h1 0) (h2' 0) ∧ h2' 0 = min (h1 0) (h2' 0)) := by
  intro h1 h2'
  refine ⟨by norm_num [h1, h2'], ?_, by norm_num [h1, h2']⟩
  intro θ _ _
  have hh1 : h1 (1 / 2) = 1 := by norm_num [h1]
  have hh2 : h2' (1 / 2) = 1 / 2 := by norm_num [h2']
  rw [hh1, hh2]
  constructor <;> intro h <;> linarith

end LauzierLinWang2025
