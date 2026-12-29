/-
Formalisation of the self-contained algebraic and analytic results for
Problem 259 (thirumulanathan-three-item-reduction, arXiv:2608.22371):
  1. Exact closed-form revenue-gain polynomial for the necessity counterexample
     Unif[0,1] x Unif[c_2, c_2+1] x Unif[c_3, c_3+1] (c_1 = 0, c_2 >= 2, c_3 >= 0),
     bundling items 2 and 3 at price c_2 + c_3 + eps, plus positivity for all
     c_2 >= 2, c_3 >= 0 and the concrete instance c_2 = 3, c_3 = 10, eps = 1/20.
  2. Sharp algebraic threshold inequality for Case 2a of the 3D reduction theorem
     (P_12(R_0) >= 1/3, c_3 >= 1 / (P_12(R_0) * g_3(0))), recovering c_3 >= 3
     for Unif[0,1]^2 x Unif[c_3, c_3+1] (Theorem 8 of arXiv:2608.22371).

References:
  - swarm6/thirumulanathan-3item/REPORT.md
  - swarm6/gate/thirumulanathan-3item/GATE.md
-/
import Mathlib.Tactic

namespace Thirumulanathan

/-! ### Part 1: Necessity counterexample (c_1 = 0, c_2 >= 2, c_3 >= 0) -/

/-- Expected revenue of the product mechanism Menu A (sell items separately at
prices 1/2, c_2, c_3). -/
noncomputable def revA (c₂ c₃ : ℝ) : ℝ := c₂ + c₃ + 1 / 4

/-- Branch 1 (z_1 < 1/2, prob 1/2): buyer chooses (0,1,1) iff x + y >= eps.
Loss probability is P(x + y < eps) = eps^2 / 2 for 0 <= eps <= 1. -/
noncomputable def gainBranch1 (c₂ c₃ ε : ℝ) : ℝ :=
  (1 / 2) * (ε * (1 - ε ^ 2 / 2) - (c₂ + c₃) * (ε ^ 2 / 2))

/-- Branch 2 (z_1 >= 1/2, prob 1/2): with w = z_1 - 1/2 ~ Unif[0, 1/2], buyer
chooses (1,1,1) iff w + x + y >= eps. Loss probability is P(w + x + y < eps) =
2 * eps^3 / 6 = eps^3 / 3 for 0 <= eps <= 1/2. -/
noncomputable def gainBranch2 (c₂ c₃ ε : ℝ) : ℝ :=
  (1 / 2) * (ε * (1 - ε ^ 3 / 3) - (1 / 2 + c₂ + c₃) * (ε ^ 3 / 3))

/-- Closed-form revenue gain E[Rev_B] - E[Rev_A] from bundling items 2 and 3 at
c_2 + c_3 + eps (and pricing the grand bundle at 1/2 + c_2 + c_3 + eps). -/
noncomputable def revGain (c₂ c₃ ε : ℝ) : ℝ :=
  ε - ((c₂ + c₃) / 4) * ε ^ 2 - ((2 * c₂ + 2 * c₃ + 4) / 12) * ε ^ 3 - (1 / 6) * ε ^ 4

/-- Exact polynomial identity summing the two valuation branches. -/
theorem revGain_eq_branches (c₂ c₃ ε : ℝ) :
    gainBranch1 c₂ c₃ ε + gainBranch2 c₂ c₃ ε = revGain c₂ c₃ ε := by
  unfold gainBranch1 gainBranch2 revGain
  ring

/-- Factorization pulling out the leading linear factor eps. -/
theorem revGain_factor (c₂ c₃ ε : ℝ) :
    revGain c₂ c₃ ε =
      ε * (1 - ((c₂ + c₃) / 4) * ε - ((2 * c₂ + 2 * c₃ + 4) / 12) * ε ^ 2 - (1 / 6) * ε ^ 3) := by
  unfold revGain
  ring

/-- Quantitative positivity bound: whenever c_2 >= 2, c_3 >= 0, and
0 < eps <= 1 / (c_2 + c_3 + 1), we automatically have eps < 1/2 and
revGain c_2 c_3 eps >= eps / 4 > 0. -/
theorem revGain_ge_quarter_eps {c₂ c₃ ε : ℝ}
    (hc₂ : 2 ≤ c₂) (hc₃ : 0 ≤ c₃) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (c₂ + c₃ + 1)) :
    ε < 1 / 2 ∧ ε / 4 ≤ revGain c₂ c₃ ε := by
  have hS_ge : 2 ≤ c₂ + c₃ := by linarith
  have hden_pos : 0 < c₂ + c₃ + 1 := by linarith
  have hε_mul : ε * (c₂ + c₃ + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hε_le hden_pos.le
    simpa [one_div, inv_mul_cancel₀ hden_pos.ne'] using this
  have hε_le_third : ε ≤ 1 / 3 := by
    nlinarith
  have hε_lt_half : ε < 1 / 2 := by linarith
  have ht1 : ((c₂ + c₃) / 4) * ε ≤ 1 / 4 := by
    nlinarith
  have ht2 : ((2 * c₂ + 2 * c₃ + 4) / 12) * ε ^ 2 ≤ 1 / 3 := by
    have h1 : (2 * c₂ + 2 * c₃ + 4) / 12 ≤ (c₂ + c₃ + 1) / 3 := by linarith
    have h2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    calc
      ((2 * c₂ + 2 * c₃ + 4) / 12) * ε ^ 2
          ≤ ((c₂ + c₃ + 1) / 3) * ε ^ 2 := by nlinarith
      _ = ((ε * (c₂ + c₃ + 1)) / 3) * ε := by ring
      _ ≤ (1 / 3) * ε := by nlinarith
      _ ≤ 1 / 3 := by nlinarith
  have ht3 : (1 / 6) * ε ^ 3 ≤ 1 / 6 := by
    have hε3 : ε ^ 3 ≤ 1 := by nlinarith [sq_nonneg ε]
    nlinarith
  refine ⟨hε_lt_half, ?_⟩
  rw [revGain_factor]
  have hinner :
      1 / 4 ≤ 1 - ((c₂ + c₃) / 4) * ε - ((2 * c₂ + 2 * c₃ + 4) / 12) * ε ^ 2 - (1 / 6) * ε ^ 3 := by
    linarith
  nlinarith

/-- For every c_2 >= 2 and every c_3 >= 0, there exists eps in (0, 1/2) such
that bundling items 2 and 3 at c_2 + c_3 + eps strictly beats the product
mechanism Menu A. -/
theorem exists_eps_revGain_pos {c₂ c₃ : ℝ} (hc₂ : 2 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < revGain c₂ c₃ ε := by
  let ε : ℝ := 1 / (c₂ + c₃ + 1)
  have hden_pos : 0 < c₂ + c₃ + 1 := by linarith
  have hε_pos : 0 < ε := by positivity
  have ⟨hε_lt, hgain⟩ := revGain_ge_quarter_eps hc₂ hc₃ hε_pos le_rfl
  exact ⟨ε, hε_pos, hε_lt, by linarith⟩

/-- In fact, strict positivity holds for all sufficiently small eps > 0. -/
theorem revGain_eventually_pos {c₂ c₃ : ℝ} (hc₂ : 2 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → 0 < revGain c₂ c₃ ε := by
  let δ : ℝ := 1 / (c₂ + c₃ + 1)
  have hden_pos : 0 < c₂ + c₃ + 1 := by linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := (revGain_ge_quarter_eps hc₂ hc₃ hδ_pos le_rfl).1.le
  refine ⟨δ, hδ_pos, hδ_le_half, ?_⟩
  intro ε hε_pos hε_le
  have hgain := (revGain_ge_quarter_eps hc₂ hc₃ hε_pos hε_le).2
  linarith

/-- Concrete counterexample instance: c_2 = 3, c_3 = 10, eps = 1/20.
Exact revenue gain is 39899 / 960000 > 0 (approx. 0.041561458). -/
theorem revGain_instance_3_10_exact :
    revGain 3 10 (1 / 20) = 39899 / 960000 := by
  unfold revGain
  norm_num

theorem revGain_instance_3_10_pos :
    0 < revGain 3 10 (1 / 20) := by
  rw [revGain_instance_3_10_exact]
  norm_num

/-- Also verify that the concrete instance satisfies the explicit quantitative
bound from `revGain_ge_quarter_eps` (since 1/20 <= 1/14). -/
theorem revGain_instance_3_10_bound :
    (1 / 20 : ℝ) / 4 ≤ revGain 3 10 (1 / 20) :=
  (revGain_ge_quarter_eps (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

/-! ### Part 2: Sharp algebraic threshold inequality for Case 2a -/

/-- Equivalence between the threshold c_3 >= 1 / (P * g) and 1 <= c_3 * g * P
when P > 0 and g > 0. -/
theorem threshold_iff {P g c₃ : ℝ} (hP : 0 < P) (hg : 0 < g) :
    1 / (P * g) ≤ c₃ ↔ 1 ≤ c₃ * g * P := by
  have hPg : 0 < P * g := mul_pos hP hg
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h hPg.le
    rw [one_div, inv_mul_cancel₀ hPg.ne'] at this
    linarith
  · intro h
    have h' : 1 ≤ c₃ * (P * g) := by linarith
    exact (div_le_iff₀ hPg).2 h'

/-- Case 2a algebraic inequality: given the bounds from Step 2 of REPORT.md on
the origin region R_0 with P = P_12(R_0) >= 1/3, g = g_3(0) > 0, and
c_3 >= 1 / (P * g), we have A_0 + B_0 + C_0 <= 0. -/
theorem case2a_threshold_ineq
    {P g c₃ A₀ B₀ C₀ I_v I_w : ℝ}
    (hP : 1 / 3 ≤ P) (hg : 0 < g)
    (hc₃ : 1 / (P * g) ≤ c₃)
    (hA₀ : A₀ ≤ -3 * I_v)
    (hC₀ : C₀ ≤ -c₃ * g * (I_w - I_v))
    (hI_v : 0 ≤ I_v)
    (hI_w_ge_v : I_v ≤ I_w)
    (hI_w_ge_BP : B₀ * P ≤ I_w) :
    A₀ + B₀ + C₀ ≤ 0 := by
  have hP_pos : 0 < P := by linarith
  have hPg_pos : 0 < P * g := mul_pos hP_pos hg
  let α : ℝ := 1 / (P * g)
  have hαg : α * g = 1 / P := by
    dsimp [α]
    field_simp [hP_pos.ne', hg.ne']
  have hαg_le_3 : α * g ≤ 3 := by
    rw [hαg]
    exact (div_le_iff₀ hP_pos).2 (by linarith)
  have hαg_P : α * g * P = 1 := by
    rw [hαg]
    field_simp [hP_pos.ne']
  have hαg_nonneg : 0 ≤ α * g := by
    rw [hαg]
    positivity
  have hstepC :
      C₀ ≤ -(α * g) * (I_w - I_v) := by
    have hdiff_nonneg : 0 ≤ (c₃ - α) * g * (I_w - I_v) := by
      apply mul_nonneg
      · exact mul_nonneg (sub_nonneg.2 hc₃) hg.le
      · linarith
    linarith
  have hstepB : B₀ - α * g * I_w ≤ 0 := by
    have hmul : α * g * (B₀ * P) ≤ α * g * I_w :=
      mul_le_mul_of_nonneg_left hI_w_ge_BP hαg_nonneg
    have hrew : α * g * (B₀ * P) = B₀ * (α * g * P) := by ring
    rw [hrew, hαg_P, mul_one] at hmul
    linarith
  have hstepA : A₀ + α * g * I_v ≤ 0 := by
    nlinarith
  linarith

/-- Sharpness of the threshold 1 / (P * g) in Case 2a: for the test values
corresponding to v = 0, w = 1 (i.e., u(z_1, z_2, z_3) = (c_3 + b_3 - z_3) / b_3),
the sum A_0 + B_0 + C_0 is strictly positive whenever c_3 < 1 / (P * g). -/
theorem case2a_threshold_sharp {P g c₃ : ℝ}
    (hP : 0 < P) (hg : 0 < g) (hc₃ : c₃ < 1 / (P * g)) :
    0 < (0 : ℝ) + 1 + (-c₃ * g * (P - 0)) := by
  have hPg_pos : 0 < P * g := mul_pos hP hg
  have hlt : c₃ * (P * g) < 1 := (lt_div_iff₀ hPg_pos).1 hc₃
  linarith

/-- Specialization to Unif[0,1]^2 x Unif[c_3, c_3+1] (Theorem 8 of
arXiv:2608.22371): with P_12(Z_12) = 1/3 and g_3(0) = 1, the threshold
1 / (P_12(Z_12) * g_3(0)) equals 3. -/
theorem unif_threshold_eq_three :
    (1 : ℝ) / ((1 / 3) * 1) = 3 := by
  norm_num

/-- Unif[0,1]^2 specialization of `case2a_threshold_ineq`: c_3 >= 3 suffices. -/
theorem case2a_unif_three_suffices
    {c₃ A₀ B₀ C₀ I_v I_w : ℝ}
    (hc₃ : 3 ≤ c₃)
    (hA₀ : A₀ ≤ -3 * I_v)
    (hC₀ : C₀ ≤ -c₃ * 1 * (I_w - I_v))
    (hI_v : 0 ≤ I_v)
    (hI_w_ge_v : I_v ≤ I_w)
    (hI_w_ge_BP : B₀ * (1 / 3) ≤ I_w) :
    A₀ + B₀ + C₀ ≤ 0 := by
  refine case2a_threshold_ineq (P := 1 / 3) (g := 1) (c₃ := c₃)
    le_rfl (by norm_num) ?_ hA₀ hC₀ hI_v hI_w_ge_v hI_w_ge_BP
  rw [unif_threshold_eq_three]
  exact hc₃

/-! ### Axiom verification -/

#print axioms revGain_eq_branches
#print axioms revGain_ge_quarter_eps
#print axioms exists_eps_revGain_pos
#print axioms revGain_eventually_pos
#print axioms revGain_instance_3_10_exact
#print axioms revGain_instance_3_10_pos
#print axioms threshold_iff
#print axioms case2a_threshold_ineq
#print axioms case2a_threshold_sharp
#print axioms unif_threshold_eq_three
#print axioms case2a_unif_three_suffices

end Thirumulanathan
