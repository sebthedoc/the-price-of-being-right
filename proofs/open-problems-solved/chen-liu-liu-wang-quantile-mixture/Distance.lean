/-
How far the separating law is from the whole aggregation set, in total variation.
-/
import Classification

open MeasureTheory Set

namespace QuantileClassification

variable {n : ℕ}

/-- For the marginal `F = (1 - 1/n) U[0,ε] + (1/n) U[0,1]`: the law of the sum under the coupling
with marginals `F^{aᵢ}` differs from **every** `ν` in the aggregation set of `(F, …, F)` by at
least `((1 - 1/aⱼ)/n - ε (∑ 1/aᵢ + n - 2)) / 2` on one of the events `(nε, ∞)`, `(1, ∞)`. -/
theorem tv_lower (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (j : Fin n) {ε : ℝ} (hε : 0 < ε) (hnε : n * ε < 1) :
    let S : Measure ℝ := (coupling a ε).map (fun x => ∑ i, x i)
    S ∈ D (fun i => (F n ε).map (fun u => a i * u)) ∧
    ∀ ν ∈ D (fun _ : Fin n => F n ε), ∃ s : Set ℝ, MeasurableSet s ∧
      ((1 - 1 / a j) / n - ε * (∑ i, 1 / a i + (n - 2))) / 2 ≤ |S.real s - ν.real s| := by
  intro S
  have hn1 : 1 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have := coupling_prob hn1 a hε
  have hS : Measurable fun x : Fin n → ℝ => ∑ i, x i := by fun_prop
  refine ⟨⟨coupling a ε, this, coupling_marginal hn1 a hε, rfl⟩, ?_⟩
  rintro ν ⟨π, hπ, hm, rfl⟩
  have law : ∀ (ρ : Measure (Fin n → ℝ)) (t : ℝ),
      (ρ.map (fun x => ∑ i, x i)).real (Ioi t) = ρ.real {x | t < ∑ i, x i} := by
    intro ρ t
    rw [map_measureReal_apply hS measurableSet_Ioi]; rfl
  -- upper bound for every coupling of `n` copies of `F`
  have up : π.real {x | n * ε < ∑ i, x i} + π.real {x | 1 < ∑ i, x i} ≤ 1 + (n - 2) * ε := by
    have h1 : ∀ i, π.map (fun x => x i) = (F n ε).map (fun u => (fun _ : Fin n => (1:ℝ)) i * u) := by
      intro i
      simp only [one_mul, Measure.map_id']
      exact hm i
    have h := upper (F n ε) (A := n) (B := 1) (ε := ε) (b := fun _ => 1) (fun _ => one_pos)
      (by simp) (show (n:ℝ) * ε < 1 from hnε) π h1
    have hε1 : ε ≤ 1 := by nlinarith
    have h0 : 0 ≤ (n - 1) * ε := mul_nonneg (by linarith) hε.le
    have hge : ε ≤ 1 - (n - 1) * ε := by nlinarith
    have e1 : (F n ε).real (Ioi ε) = (1 / n) * (1 - ε) := by
      rw [F_real hn1 hε, U_real_Ioi hε hε.le le_rfl, U_real_Ioi one_pos hε.le hε1,
        div_self hε.ne']
      ring
    have e2 : (F n ε).real (Ioi ((1 - ε * (n - 1)) / 1)) = (1 / n) * ((n - 1) * ε) := by
      rw [div_one, mul_comm ε]
      have hU : (U ε).real (Ioi (1 - (n - 1) * ε)) = 0 := by
        have : Ioi (1 - (n - 1) * ε) ∩ Icc 0 ε = ∅ := by
          ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_empty_iff_false, iff_false]
          rintro ⟨c, _, d⟩; linarith
        rw [Measure.real, U, smul_apply, Measure.restrict_apply measurableSet_Ioi, this]
        simp
      rw [F_real hn1 hε, hU, U_real_Ioi one_pos (by linarith) (by linarith)]
      ring
    rw [e1, e2] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have : (n:ℝ) * (1 / n * (1 - ε)) + n * (1 / n * ((n - 1) * ε)) = 1 + (n - 2) * ε := by
      field_simp; ring
    linarith
  -- lower bounds under the constructed coupling
  have low1 : 1 - ε * ∑ i, 1 / a i ≤ (coupling a ε).real {x | n * ε < ∑ i, x i} := by
    rw [coupling_real a hε]
    have : 1 - ε * ∑ i, 1 / a i = ∑ k, (1 / (n:ℝ)) * (1 - n * ε / a k) := by
      have : ∀ k, (1 / (n:ℝ)) * (1 - n * ε / a k) = 1 / n - ε * (1 / a k) := by
        intro k; have := (ha k).ne'; field_simp
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [this]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (comp_lower a ha hε k (by positivity)) (by positivity)
  have low2 : (1 - 1 / a j) / n ≤ (coupling a ε).real {x | 1 < ∑ i, x i} := by
    rw [coupling_real a hε]
    refine le_trans ?_ (Finset.single_le_sum
      (fun k _ => mul_nonneg (by positivity) measureReal_nonneg) (Finset.mem_univ j))
    rw [div_eq_inv_mul, one_div (n:ℝ)]
    exact mul_le_mul_of_nonneg_left (comp_lower a ha hε j zero_le_one) (by positivity)
  by_contra h
  push Not at h
  have h1 := lt_of_le_of_lt (le_abs_self _) (h (Ioi (n * ε)) measurableSet_Ioi)
  have h2 := lt_of_le_of_lt (le_abs_self _) (h (Ioi 1) measurableSet_Ioi)
  simp only [S, law] at h1 h2
  nlinarith

/-- Non-vacuity: `n = 2`, `a = (3/2, 1/2)`, `ε = 1/100`; the bound is positive. -/
example : (0:ℝ) < ((1 - 1 / (3/2)) / 2 - (1/100) * ((1 / (3/2) + 1 / (1/2)) + (2 - 2))) / 2 := by
  norm_num

example : ∀ ν ∈ D (fun _ : Fin 2 => F 2 (1/100)), ∃ s : Set ℝ, MeasurableSet s ∧
    ((1 - 1 / (![3/2, 1/2] : Fin 2 → ℝ) 0) / (2:ℕ)
        - (1/100) * (∑ i, 1 / (![3/2, 1/2] : Fin 2 → ℝ) i + ((2:ℕ) - 2))) / 2
      ≤ |((coupling ![3/2, 1/2] (1/100)).map (fun x => ∑ i, x i)).real s - ν.real s| :=
  (tv_lower le_rfl ![3/2, 1/2] (fun i => by fin_cases i <;> norm_num) 0
    (by norm_num) (by norm_num)).2

end QuantileClassification

#print axioms QuantileClassification.tv_lower
