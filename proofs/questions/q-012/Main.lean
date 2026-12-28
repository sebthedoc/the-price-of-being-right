import Mathlib

/-!
Swap regret and prices under logit demand (question Q-012).

Part 1: the finite counterexample (statement S) and the mixed logit bridge.
Part 2: Theorem B for multiproduct logit (all nests with sigma = 1): exactly one
correlated equilibrium, the point mass at the Nash equilibrium.
Part 3: the paper's definition (best replies to conditional beliefs) and mixed Nash
equilibria imply the correlated equilibrium condition used here.
Part 4: uniqueness for any game where a common markup dominates.
Part 5: Theorem B for whole-nest nested logit.
-/

-- `stdSimplex` as a set is marked deprecated in this Mathlib; it is the usual definition.
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Q012

open Finset MeasureTheory Filter
open scoped Topology BigOperators

/-! # Part 1: finite two-player games -/

section Finite

variable {α β : Type*} [Fintype α] [Fintype β]

/- `A i j` is the payoff of the row player and `B i j` that of the column player when the row
player plays `i` and the column player plays `j`. -/

/-- Correlated equilibrium: a law on action pairs under which no player gains by replacing a
recommended action with another one. -/
def IsCE (A B : α → β → ℝ) (μ : α → β → ℝ) : Prop :=
  (∀ i j, 0 ≤ μ i j) ∧ (∑ i, ∑ j, μ i j = 1) ∧
  (∀ i i', ∑ j, μ i j * A i' j ≤ ∑ j, μ i j * A i j) ∧
  (∀ j j', ∑ i, μ i j * B i j' ≤ ∑ i, μ i j * B i j)

/-- Expected payoff under independent mixed strategies. -/
def pay (A : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) : ℝ := ∑ i, ∑ j, x i * y j * A i j

/-- Mixed Nash equilibrium: each strategy is a best reply among all mixed strategies. -/
def IsNE (A B : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) : Prop :=
  x ∈ stdSimplex ℝ α ∧ y ∈ stdSimplex ℝ β ∧
  (∀ x' ∈ stdSimplex ℝ α, pay A x' y ≤ pay A x y) ∧
  (∀ y' ∈ stdSimplex ℝ β, pay B x y' ≤ pay B x y)

/-- Payoff of the pure row action `i` against `y`. -/
def rowVal (A : α → β → ℝ) (y : β → ℝ) (i : α) : ℝ := ∑ j, y j * A i j

/-- Payoff of the pure column action `j` against `x`. -/
def colVal (B : α → β → ℝ) (x : α → ℝ) (j : β) : ℝ := ∑ i, x i * B i j

lemma pay_row (A : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) :
    pay A x y = ∑ i, x i * rowVal A y i := by
  simp only [pay, rowVal, mul_sum, mul_assoc]

lemma pay_col (A : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) :
    pay A x y = ∑ j, y j * colVal A x j := by
  unfold pay colVal
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- A pure action that is strictly worse than another one has probability zero. -/
lemma zero_of_worse [DecidableEq α] {x v : α → ℝ} (hx : x ∈ stdSimplex ℝ α)
    (hbest : ∀ x' ∈ stdSimplex ℝ α, ∑ i, x' i * v i ≤ ∑ i, x i * v i)
    {i i' : α} (h : v i < v i') : x i = 0 := by
  have hne : i ≠ i' := fun e => by rw [e] at h; exact lt_irrefl _ h
  set x' : α → ℝ := fun k => x k + (if k = i' then x i else 0) - (if k = i then x i else 0)
    with hx'
  have hmem : x' ∈ stdSimplex ℝ α := by
    refine ⟨fun k => ?_, ?_⟩
    · have h0 := hx.1 k
      have h1 := hx.1 i
      simp only [hx']
      by_cases hk : k = i
      · subst hk; simp [hne]
      · simp only [hk, if_false, sub_zero]
        split_ifs <;> linarith
    · simp [hx', sum_sub_distrib, sum_add_distrib, hx.2]
  have hval : ∑ k, x' k * v k = (∑ k, x k * v k) + x i * (v i' - v i) := by
    simp only [hx', sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, if_true]
    ring
  have h2 := hbest x' hmem
  rw [hval] at h2
  have h3 := hx.1 i
  by_contra h4
  have : 0 < x i := lt_of_le_of_ne h3 (Ne.symm h4)
  nlinarith [mul_pos this (sub_pos.2 h)]

/-- If no pure action pays more than `V` and `x` earns `V`, then `x` is a best reply. -/
lemma best_of_le {x v : α → ℝ} {V : ℝ} (hv : ∀ i, v i ≤ V) (hx : ∑ i, x i * v i = V) :
    ∀ x' ∈ stdSimplex ℝ α, ∑ i, x' i * v i ≤ ∑ i, x i * v i := by
  intro x' hx'
  rw [hx]
  calc ∑ i, x' i * v i ≤ ∑ i, x' i * V :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (hx'.1 i)
    _ = V := by rw [← sum_mul, hx'.2, one_mul]

/- Correlated and Nash equilibria do not change when payoffs are multiplied by `c > 0`. -/
lemma isCE_scale {A B μ : α → β → ℝ} {c : ℝ} (hc : 0 < c) (h : IsCE A B μ) :
    IsCE (fun i j => c * A i j) (fun i j => c * B i j) μ := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h1, fun i i' => ?_, fun j j' => ?_⟩
  · simp only [mul_left_comm _ c, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (h2 i i') hc.le
  · simp only [mul_left_comm _ c, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (h3 j j') hc.le

lemma pay_scale (A : α → β → ℝ) (c : ℝ) (x : α → ℝ) (y : β → ℝ) :
    pay (fun i j => c * A i j) x y = c * pay A x y := by
  simp only [pay, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma isNE_scale {A B : α → β → ℝ} {x : α → ℝ} {y : β → ℝ} {c : ℝ} (hc : 0 < c)
    (h : IsNE A B x y) : IsNE (fun i j => c * A i j) (fun i j => c * B i j) x y := by
  obtain ⟨hx, hy, h1, h2⟩ := h
  refine ⟨hx, hy, fun x' hx' => ?_, fun y' hy' => ?_⟩
  · rw [pay_scale, pay_scale]; exact mul_le_mul_of_nonneg_left (h1 x' hx') hc.le
  · rw [pay_scale, pay_scale]; exact mul_le_mul_of_nonneg_left (h2 y' hy') hc.le

end Finite

/-! ## Statement S -/

/-- The three prices. -/
noncomputable def price : Fin 3 → ℝ := ![0.177, 0.179, 1.167]

/-- The integer payoff table, own price in rows. -/
def U : Fin 3 → Fin 3 → ℝ :=
  ![![56150, 56449, 78347], ![56139, 56439, 78491], ![56350, 56394, 74635]]

/-- Every entry of `A` is within 1/2 of `U`. -/
def Near (A : Fin 3 → Fin 3 → ℝ) : Prop := ∀ i j, |A i j - U i j| ≤ 1 / 2

/-- The column player's payoff in the symmetric game with payoff `A`. -/
def swapPay (A : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun i j => A j i

/-- The law (15, 1, 1)/17. -/
noncomputable def law : Fin 3 → Fin 3 → ℝ :=
  ![![15 / 17, 0, 1 / 17], ![0, 0, 0], ![1 / 17, 0, 0]]

/-- Expected mean price of a joint law. -/
noncomputable def meanCE (μ : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, μ i j * ((price i + price j) / 2)

/-- Expected mean price of a mixed profile. -/
noncomputable def meanNE (x y : Fin 3 → ℝ) : ℝ :=
  ((∑ i, x i * price i) + ∑ j, y j * price j) / 2

lemma near_bounds {A} (hA : Near A) :
    (56149.5 ≤ A 0 0 ∧ A 0 0 ≤ 56150.5) ∧ (56448.5 ≤ A 0 1 ∧ A 0 1 ≤ 56449.5) ∧
    (78346.5 ≤ A 0 2 ∧ A 0 2 ≤ 78347.5) ∧ (56138.5 ≤ A 1 0 ∧ A 1 0 ≤ 56139.5) ∧
    (56438.5 ≤ A 1 1 ∧ A 1 1 ≤ 56439.5) ∧ (78490.5 ≤ A 1 2 ∧ A 1 2 ≤ 78491.5) ∧
    (56349.5 ≤ A 2 0 ∧ A 2 0 ≤ 56350.5) ∧ (56393.5 ≤ A 2 1 ∧ A 2 1 ≤ 56394.5) ∧
    (74634.5 ≤ A 2 2 ∧ A 2 2 ≤ 74635.5) := by
  have h : ∀ i j (u : ℝ), U i j = u → u - 1 / 2 ≤ A i j ∧ A i j ≤ u + 1 / 2 := fun i j u hu => by
    have := abs_le.1 (hA i j)
    rw [hu] at this
    constructor <;> linarith [this.1, this.2]
  have h00 := h 0 0 56150 rfl
  have h01 := h 0 1 56449 rfl
  have h02 := h 0 2 78347 rfl
  have h10 := h 1 0 56139 rfl
  have h11 := h 1 1 56439 rfl
  have h12 := h 1 2 78491 rfl
  have h20 := h 2 0 56350 rfl
  have h21 := h 2 1 56394 rfl
  have h22 := h 2 2 74635 rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [h00.1, h00.2, h01.1, h01.2, h02.1, h02.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h20.1, h20.2, h21.1, h21.2, h22.1, h22.2]

lemma law_isCE {A} (hA : Near A) : IsCE A (swapPay A) law := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := near_bounds hA
  have key : ∀ i i', ∑ j, law i j * A i' j ≤ ∑ j, law i j * A i j := by
    intro i i'
    fin_cases i <;> fin_cases i' <;> simp [law, Fin.sum_univ_three] <;> linarith
  refine ⟨?_, ?_, key, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [law] <;> norm_num
  · norm_num [law, Fin.sum_univ_three]
  · intro j j'
    have hsym : ∀ i k, law i k = law k i := by
      intro i k; fin_cases i <;> fin_cases k <;> simp [law]
    simp only [swapPay, fun i => hsym i j]
    exact key j j'

lemma meanCE_law : meanCE law = 3999 / 17000 := by
  norm_num [meanCE, law, price, Fin.sum_univ_three]

/-- A symmetric-game equilibrium gives the best reply condition for both strategies. -/
lemma ne_best {A} {x y : Fin 3 → ℝ} (h : IsNE A (swapPay A) x y) :
    (∀ x' ∈ stdSimplex ℝ (Fin 3), ∑ i, x' i * rowVal A y i ≤ ∑ i, x i * rowVal A y i) ∧
    (∀ y' ∈ stdSimplex ℝ (Fin 3), ∑ i, y' i * rowVal A x i ≤ ∑ i, y i * rowVal A x i) := by
  have hc : ∀ j, colVal (swapPay A) x j = rowVal A x j := fun j => rfl
  refine ⟨fun x' hx' => ?_, fun y' hy' => ?_⟩
  · simpa only [pay_row] using h.2.2.1 x' hx'
  · simpa only [pay_col, hc] using h.2.2.2 y' hy'

/-- Every mixed Nash equilibrium has mean price below 23/100. -/
lemma ne_mean_lt {A} (hA : Near A) {x y : Fin 3 → ℝ} (h : IsNE A (swapPay A) x y) :
    meanNE x y < 23 / 100 := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := near_bounds hA
  obtain ⟨bx, by'⟩ := ne_best h
  have hx := h.1
  have hy := h.2.1
  have expand : ∀ (z : Fin 3 → ℝ) i, rowVal A z i = z 0 * A i 0 + z 1 * A i 1 + z 2 * A i 2 :=
    fun z i => by simp [rowVal, Fin.sum_univ_three]
  have sum1 : ∀ z ∈ stdSimplex ℝ (Fin 3), z 0 + z 1 + z 2 = 1 := fun z hz => by
    rw [← hz.2, Fin.sum_univ_three]
  have mean : ∀ z ∈ stdSimplex ℝ (Fin 3),
      ∑ i, z i * price i = 0.177 + 0.002 * z 1 + 0.990 * z 2 := fun z hz => by
    have := sum1 z hz
    simp [price, Fin.sum_univ_three]
    norm_num
    linarith
  /- If `z 2 > 201/3912`, price 1.167 is strictly worse than 0.177 against `z`. -/
  have high : ∀ z ∈ stdSimplex ℝ (Fin 3), 201 / 3912 < z 2 → rowVal A z 2 < rowVal A z 0 := by
    intro z hz hz2
    have s := sum1 z hz
    have z0 := hz.1 0
    have z1 := hz.1 1
    have z2 := hz.1 2
    rw [expand, expand]
    have e0 : z 0 * (A 2 0 - A 0 0) ≤ z 0 * 201 := mul_le_mul_of_nonneg_left (by linarith) z0
    have e1 : z 1 * (A 2 1 - A 0 1) ≤ z 1 * (-54) := mul_le_mul_of_nonneg_left (by linarith) z1
    have e2 : z 2 * (A 2 2 - A 0 2) ≤ z 2 * (-3711) := mul_le_mul_of_nonneg_left (by linarith) z2
    nlinarith
  /- Case (b): one strategy puts more than 201/3912 on the high price. -/
  have caseb : ∀ x y : Fin 3 → ℝ, x ∈ stdSimplex ℝ (Fin 3) → y ∈ stdSimplex ℝ (Fin 3) →
      (∀ x' ∈ stdSimplex ℝ (Fin 3), ∑ i, x' i * rowVal A y i ≤ ∑ i, x i * rowVal A y i) →
      (∀ y' ∈ stdSimplex ℝ (Fin 3), ∑ i, y' i * rowVal A x i ≤ ∑ i, y i * rowVal A x i) →
      201 / 3912 < x 2 → meanNE x y < 23 / 100 := by
    intro x y hx hy bx by' hx2
    have y2 : y 2 = 0 := zero_of_worse hy by' (high x hx hx2)
    have sx := sum1 x hx
    have sy := sum1 y hy
    have y0 := hy.1 0
    have y1 := hy.1 1
    have x0 := hx.1 0
    have d12y : rowVal A y 1 < rowVal A y 0 := by
      rw [expand, expand, y2]
      have e0 : y 0 * 10 ≤ y 0 * (A 0 0 - A 1 0) := mul_le_mul_of_nonneg_left (by linarith) y0
      have e1 : y 1 * 9 ≤ y 1 * (A 0 1 - A 1 1) := mul_le_mul_of_nonneg_left (by linarith) y1
      nlinarith
    have x1 : x 1 = 0 := zero_of_worse hx bx d12y
    have y0pos : 0 < y 0 := by
      rcases lt_or_eq_of_le y0 with h0 | h0
      · exact h0
      exfalso
      have : rowVal A y 2 < rowVal A y 0 := by
        rw [expand, expand, y2, ← h0]
        have : y 1 = 1 := by linarith
        rw [this]; linarith
      have := zero_of_worse hx bx this
      linarith
    have d12x : rowVal A x 1 ≤ rowVal A x 0 := by
      by_contra hc
      have := zero_of_worse hy by' (lt_of_not_ge hc)
      linarith
    have x2le : x 2 ≤ 12 / 155 := by
      rw [expand, expand, x1] at d12x
      have x2 := hx.1 2
      have e0 : x 0 * (A 0 0 - A 1 0) ≤ x 0 * 12 := mul_le_mul_of_nonneg_left (by linarith) x0
      have e2 : x 2 * (A 0 2 - A 1 2) ≤ x 2 * (-143) := mul_le_mul_of_nonneg_left (by linarith) x2
      nlinarith
    unfold meanNE
    rw [mean x hx, mean y hy, y2, x1]
    have : y 1 ≤ 1 := by linarith
    norm_num
    linarith
  by_cases hx2 : 201 / 3912 < x 2
  · exact caseb x y hx hy bx by' hx2
  by_cases hy2 : 201 / 3912 < y 2
  · have := caseb y x hy hx by' bx hy2
    simpa [meanNE, add_comm] using this
  have a := sum1 x hx
  have b := sum1 y hy
  have x0 := hx.1 0
  have y0 := hy.1 0
  unfold meanNE
  rw [mean x hx, mean y hy]
  norm_num
  push Not at hx2 hy2
  linarith

/-- Statement S has content: there is a (symmetric) Nash equilibrium for every `A` in the box. -/
lemma ne_exists {A} (hA : Near A) : ∃ x y : Fin 3 → ℝ, IsNE A (swapPay A) x y := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := near_bounds hA
  set p : ℝ := A 2 0 - A 0 0 with hp
  set m : ℝ := A 0 2 - A 2 2 with hm
  have p0 : 199 ≤ p ∧ p ≤ 201 := ⟨by linarith, by linarith⟩
  have m0 : 3711 ≤ m ∧ m ≤ 3713 := ⟨by linarith, by linarith⟩
  have den : 0 < p + m := by linarith
  set t : ℝ := p / (p + m) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) den.le
  have t1 : t ≤ 201 / 3912 := by
    rw [ht, div_le_div_iff₀ den (by norm_num)]; linarith
  set x : Fin 3 → ℝ := ![1 - t, 0, t] with hx
  have hmem : x ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun i => ?_, by simp [hx, Fin.sum_univ_three]⟩
    fin_cases i <;> simp [hx] <;> linarith
  have v : ∀ i, rowVal A x i = (1 - t) * A i 0 + t * A i 2 := fun i => by
    simp [rowVal, hx, Fin.sum_univ_three]
  have v2 : rowVal A x 2 = rowVal A x 0 := by
    have : t * (p + m) = p := div_mul_cancel₀ _ den.ne'
    rw [v, v]; rw [hp, hm] at this; linear_combination -this
  have v1 : rowVal A x 1 ≤ rowVal A x 0 := by
    rw [v, v]
    have e0 : (1 - t) * 10 ≤ (1 - t) * (A 0 0 - A 1 0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : t * (-145) ≤ t * (A 0 2 - A 1 2) := mul_le_mul_of_nonneg_left (by linarith) t0
    nlinarith
  have hle : ∀ i, rowVal A x i ≤ rowVal A x 0 := by
    intro i; fin_cases i
    · exact le_rfl
    · exact v1
    · exact v2.le
  have hval : ∑ i, x i * rowVal A x i = rowVal A x 0 := by
    rw [Fin.sum_univ_three, v2]
    simp only [hx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  have best := best_of_le hle hval
  refine ⟨x, x, hmem, hmem, fun x' hx' => ?_, fun y' hy' => ?_⟩
  · simpa only [pay_row] using best x' hx'
  · have hc : ∀ j, colVal (swapPay A) x j = rowVal A x j := fun j => rfl
    simpa only [pay_col, hc] using best y' hy'

/-- **Statement S** -/
theorem statement_S (A : Fin 3 → Fin 3 → ℝ) (hA : Near A) :
    IsCE A (swapPay A) law ∧ meanCE law = 3999 / 17000 ∧
    (∀ x y, IsNE A (swapPay A) x y → meanNE x y < 23 / 100) ∧
    (23 / 100 : ℝ) < 3999 / 17000 :=
  ⟨law_isCE hA, meanCE_law, fun _ _ h => ne_mean_lt hA h, by norm_num⟩

/-! ## The mixed logit bridge -/

/-- Type weights, mean utilities (the same for both products) and price coefficients. -/
noncomputable def weight : Fin 2 → ℝ := ![1 / 3, 2 / 3]
def util : Fin 2 → ℝ := ![0, 2]
def coef : Fin 2 → ℝ := ![1, 12]

/-- Profit of a firm that charges `p` against `q`, zero cost. -/
noncomputable def logitU (p q : ℝ) : ℝ :=
  p * ∑ k, weight k * Real.exp (util k - coef k * p) /
    (1 + Real.exp (util k - coef k * p) + Real.exp (util k - coef k * q))

/-- The payoff table of the logit game restricted to the three prices. -/
noncomputable def logitA : Fin 3 → Fin 3 → ℝ := fun i j => logitU (price i) (price j)

lemma exp_taylor {y : ℝ} (hy : |y| ≤ 1) :
    |Real.exp y - ∑ m ∈ range 14, y ^ m / (m.factorial : ℝ)| ≤ 2 / 10 ^ 11 := by
  refine (Real.exp_bound hy (by norm_num : 0 < 14)).trans ?_
  have h1 : |y| ^ 14 ≤ 1 := pow_le_one₀ (abs_nonneg _) hy
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  norm_num [Nat.factorial]

/-- Bounds on `exp x` from Taylor bounds on `exp (x / n)`. -/
lemma exp_between {x y lo hi : ℝ} (n : ℕ) (hxy : x = n * y) (hy : |y| ≤ 1)
    (hlo : lo ≤ (∑ m ∈ range 14, y ^ m / (m.factorial : ℝ) - 2 / 10 ^ 11) ^ n)
    (hl0 : 0 ≤ ∑ m ∈ range 14, y ^ m / (m.factorial : ℝ) - 2 / 10 ^ 11)
    (hhi : (∑ m ∈ range 14, y ^ m / (m.factorial : ℝ) + 2 / 10 ^ 11) ^ n ≤ hi) :
    lo ≤ Real.exp x ∧ Real.exp x ≤ hi := by
  have h := abs_le.1 (exp_taylor hy)
  rw [hxy, Real.exp_nat_mul]
  refine ⟨hlo.trans (pow_le_pow_left₀ hl0 (by linarith [h.1]) n), ?_⟩
  exact (pow_le_pow_left₀ (Real.exp_pos y).le (by linarith [h.2]) n).trans hhi

macro "expb" n:num y:term:max : tactic =>
  `(tactic| (
    refine exp_between (y := $y) $n (by norm_num) (by rw [abs_le]; constructor <;> norm_num) ?_ ?_ ?_ <;>
      norm_num [sum_range_succ, Nat.factorial]))

lemma e1a : (0.837779784 : ℝ) ≤ Real.exp (-0.177) ∧ Real.exp (-0.177) ≤ 0.837779785 := by
  expb 1 (-0.177)
lemma e1b : (0.836105899 : ℝ) ≤ Real.exp (-0.179) ∧ Real.exp (-0.179) ≤ 0.836105900 := by
  expb 1 (-0.179)
lemma e1c : (0.311299440 : ℝ) ≤ Real.exp (-1.167) ∧ Real.exp (-1.167) ≤ 0.311299441 := by
  expb 2 (-0.5835)
lemma e2a : (0.883379840 : ℝ) ≤ Real.exp (-0.124) ∧ Real.exp (-0.124) ≤ 0.883379841 := by
  expb 1 (-0.124)
lemma e2b : (0.862431114 : ℝ) ≤ Real.exp (-0.148) ∧ Real.exp (-0.148) ≤ 0.862431115 := by
  expb 1 (-0.148)
lemma e2c : (0.000006119684 : ℝ) ≤ Real.exp (-12.004) ∧
    Real.exp (-12.004) ≤ 0.000006119685 := by
  expb 16 (-0.75025)

lemma share_between {e f el eh fl fh : ℝ} (he : el ≤ e ∧ e ≤ eh) (hf : fl ≤ f ∧ f ≤ fh)
    (h0 : 0 < el) (h1 : 0 < fl) :
    el / (1 + el + fh) ≤ e / (1 + e + f) ∧ e / (1 + e + f) ≤ eh / (1 + eh + fl) := by
  have e0 : 0 < e := lt_of_lt_of_le h0 he.1
  have f0 : 0 < f := lt_of_lt_of_le h1 hf.1
  have eh0 : 0 < eh := lt_of_lt_of_le e0 he.2
  constructor
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right he.1 f0.le, mul_le_mul_of_nonneg_left hf.2 h0.le]
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right he.2 f0.le, mul_le_mul_of_nonneg_left hf.1 eh0.le]

/-- One entry of the table, from bounds on the four exponentials. -/
lemma entry {p q V a1 a2 b1 b2 c1 c2 d1 d2 : ℝ} (hp : 0 ≤ p)
    (ha : a1 ≤ Real.exp (-p) ∧ Real.exp (-p) ≤ a2)
    (hb : b1 ≤ Real.exp (-q) ∧ Real.exp (-q) ≤ b2)
    (hc : c1 ≤ Real.exp (2 - 12 * p) ∧ Real.exp (2 - 12 * p) ≤ c2)
    (hd : d1 ≤ Real.exp (2 - 12 * q) ∧ Real.exp (2 - 12 * q) ≤ d2)
    (pa : 0 < a1) (pb : 0 < b1) (pc : 0 < c1) (pd : 0 < d1)
    (lo : V - 1 / 2 ≤ 10 ^ 6 * (p * (1 / 3 * (a1 / (1 + a1 + b2)) + 2 / 3 * (c1 / (1 + c1 + d2)))))
    (hi : 10 ^ 6 * (p * (1 / 3 * (a2 / (1 + a2 + b1)) + 2 / 3 * (c2 / (1 + c2 + d1)))) ≤ V + 1 / 2) :
    |10 ^ 6 * logitU p q - V| ≤ 1 / 2 := by
  have s1 := share_between ha hb pa pb
  have s2 := share_between hc hd pc pd
  have hu : logitU p q =
      p * (1 / 3 * (Real.exp (-p) / (1 + Real.exp (-p) + Real.exp (-q))) +
        2 / 3 * (Real.exp (2 - 12 * p) / (1 + Real.exp (2 - 12 * p) + Real.exp (2 - 12 * q)))) := by
    simp [logitU, weight, util, coef, Fin.sum_univ_two, mul_div_assoc]
  rw [hu, abs_le]
  have m1 := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left s1.1 (by norm_num : (0 : ℝ) ≤ 1 / 3))
    (mul_le_mul_of_nonneg_left s2.1 (by norm_num : (0 : ℝ) ≤ 2 / 3))) hp
  have m2 := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left s1.2 (by norm_num : (0 : ℝ) ≤ 1 / 3))
    (mul_le_mul_of_nonneg_left s2.2 (by norm_num : (0 : ℝ) ≤ 2 / 3))) hp
  constructor <;> nlinarith

lemma f2a : (0.883379840 : ℝ) ≤ Real.exp (2 - 12 * 0.177) ∧
    Real.exp (2 - 12 * 0.177) ≤ 0.883379841 := by
  rw [show (2 - 12 * 0.177 : ℝ) = -0.124 by norm_num]; exact e2a
lemma f2b : (0.862431114 : ℝ) ≤ Real.exp (2 - 12 * 0.179) ∧
    Real.exp (2 - 12 * 0.179) ≤ 0.862431115 := by
  rw [show (2 - 12 * 0.179 : ℝ) = -0.148 by norm_num]; exact e2b
lemma f2c : (0.000006119684 : ℝ) ≤ Real.exp (2 - 12 * 1.167) ∧
    Real.exp (2 - 12 * 1.167) ≤ 0.000006119685 := by
  rw [show (2 - 12 * 1.167 : ℝ) = -12.004 by norm_num]; exact e2c

/-- The nine bounds `|10^6 u(p,q) - U| ≤ 1/2`. -/
theorem logit_near : Near (fun i j => 10 ^ 6 * logitA i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [logitA, price, U, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · exact entry (by norm_num) e1a e1a f2a f2a (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact entry (by norm_num) e1a e1b f2a f2b (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact entry (by norm_num) e1a e1c f2a f2c (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact entry (by norm_num) e1b e1a f2b f2a (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact entry (by norm_num) e1b e1b f2b f2b (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact entry (by norm_num) e1b e1c f2b f2c (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact entry (by norm_num) e1c e1a f2c f2a (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact entry (by norm_num) e1c e1b f2c f2b (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact entry (by norm_num) e1c e1c f2c f2c (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

/-- **Part 1.** The mixed logit price game with the three allowed prices has a correlated
equilibrium whose mean price is at least 2 percent above that of every Nash equilibrium,
and it does have a Nash equilibrium. -/
theorem logit_ce_above_every_ne :
    (∃ x y, IsNE logitA (swapPay logitA) x y) ∧
    ∃ μ, IsCE logitA (swapPay logitA) μ ∧
      ∀ x y, IsNE logitA (swapPay logitA) x y → 1.02 * meanNE x y ≤ meanCE μ := by
  have c0 : (0 : ℝ) < 10 ^ 6 := by positivity
  have hinv : ∀ i j, (10 ^ 6 : ℝ)⁻¹ * (10 ^ 6 * logitA i j) = logitA i j := fun i j =>
    inv_mul_cancel_left₀ c0.ne' _
  have hN := logit_near
  refine ⟨?_, law, ?_, fun x y h => ?_⟩
  · obtain ⟨x, y, h⟩ := ne_exists hN
    have := isNE_scale (inv_pos.2 c0) h
    simp only [swapPay, hinv] at this
    exact ⟨x, y, this⟩
  · have := isCE_scale (inv_pos.2 c0) (law_isCE hN)
    simp only [swapPay, hinv] at this
    exact this
  · have := ne_mean_lt hN (isNE_scale c0 h)
    rw [meanCE_law]
    linarith

/-! # Part 2: Theorem B for multiproduct logit -/

section Logit

variable {I : Type*} [Fintype I] [DecidableEq I] {J : I → Type*} [∀ i, Fintype (J i)]
  [∀ i, Nonempty (J i)]

/- Firm `i` sells the products `J i` (at least one). Product `j` of firm `i` has quality `v i j`
and cost `c i j`; firm `i` has price coefficient `a i > 0`. The outside good has utility 0. -/
variable (v c : ∀ i, J i → ℝ) (a : I → ℝ)

/-- A price profile. -/
abbrev Profile (J : I → Type*) := ∀ i, J i → ℝ

/-- `exp(v_j - a_i p_j)` for firm `i` charging `y`. -/
noncomputable def e (i : I) (y : J i → ℝ) (j : J i) : ℝ := Real.exp (v i j - a i * y j)

/-- The sum of `e` over the firm's products. -/
noncomputable def E (i : I) (y : J i → ℝ) : ℝ := ∑ j, e v a i y j

/-- The sum of markup times `e`. -/
noncomputable def N (i : I) (y : J i → ℝ) : ℝ := ∑ j, (y j - c i j) * e v a i y j

/-- Logit profit of firm `i`: `sum_j (p_j - c_j) e_j / (1 + sum over all products of e)`. -/
noncomputable def profit (i : I) (p : Profile J) : ℝ :=
  N v c a i (p i) / (1 + ∑ k, E v a k (p k))

/-- Correlated equilibrium with prices in `S`: a probability law on price profiles such that no
firm gains by a measurable bounded map of its own recommended prices. -/
def IsCEq (S : Set ℝ) (μ : Measure (Profile J)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ p ∂μ, ∀ i j, p i j ∈ S) ∧
  (∀ i, Integrable (profit v c a i) μ) ∧
  ∀ (i : I) (φ : (J i → ℝ) → (J i → ℝ)), Measurable φ → (∃ C, ∀ y j, |φ y j| ≤ C) →
    (∀ y j, φ y j ∈ S) →
    ∫ p, profit v c a i (Function.update p i (φ (p i))) ∂μ ≤ ∫ p, profit v c a i p ∂μ

/-! ## Elementary facts about profit -/

/-- The rivals' sum of `e`. -/
noncomputable def R (i : I) (p : Profile J) : ℝ := ∑ k ∈ univ.erase i, E v a k (p k)

lemma E_pos (i : I) (y : J i → ℝ) : 0 < E v a i y :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

lemma R_nonneg (i : I) (p : Profile J) : 0 ≤ R v a i p :=
  sum_nonneg fun _ _ => (E_pos v a _ _).le

lemma profit_update (i : I) (p : Profile J) (y : J i → ℝ) :
    profit v c a i (Function.update p i y) = N v c a i y / (1 + E v a i y + R v a i p) := by
  have h : ∑ k, E v a k (Function.update p i y k) = E v a i y + R v a i p := by
    rw [← add_sum_erase univ (fun k => E v a k (Function.update p i y k)) (mem_univ i)]
    refine congrArg₂ (· + ·) (by rw [Function.update_self]) (sum_congr rfl fun k hk => ?_)
    rw [Function.update_of_ne (ne_of_mem_erase hk)]
  show N v c a i (Function.update p i y i) / (1 + ∑ k, E v a k (Function.update p i y k)) = _
  rw [h, Function.update_self, add_assoc]

lemma profit_self (i : I) (p : Profile J) :
    profit v c a i p = N v c a i (p i) / (1 + E v a i (p i) + R v a i p) := by
  have h := profit_update v c a i p (p i)
  rwa [Function.update_eq_self] at h

lemma measurable_profit (i : I) : Measurable (profit v c a i) := by
  unfold profit N E e; fun_prop

lemma measurable_update_dev (i : I) {φ : (J i → ℝ) → (J i → ℝ)} (hφ : Measurable φ) :
    Measurable fun p : Profile J => Function.update p i (φ (p i)) := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases hk : k = i
  · subst hk
    simp only [Function.update_self]
    exact hφ.comp (measurable_pi_apply k)
  · simpa [Function.update_of_ne hk] using measurable_pi_apply (X := fun i => J i → ℝ) k

/-- An upper bound for the profit of firm `i`. -/
noncomputable def cap (i : I) : ℝ := ∑ j, Real.exp (v i j - a i * c i j) / a i

lemma profit_le_cap (ha : ∀ i, 0 < a i) (i : I) (p : Profile J) :
    profit v c a i p ≤ cap v c a i := by
  have hd : 1 ≤ 1 + ∑ k, E v a k (p k) := by
    have : 0 ≤ ∑ k, E v a k (p k) := sum_nonneg fun _ _ => (E_pos v a _ _).le
    linarith
  have hcap : 0 ≤ cap v c a i := sum_nonneg fun _ _ => div_nonneg (Real.exp_pos _).le (ha i).le
  have hN : N v c a i (p i) ≤ cap v c a i := by
    refine sum_le_sum fun j _ => ?_
    rw [le_div_iff₀ (ha i)]
    set m := p i j - c i j with hm
    have h1 : e v a i (p i) j = Real.exp (v i j - a i * c i j) * Real.exp (-(a i * m)) := by
      unfold e; rw [← Real.exp_add]; congr 1; rw [hm]; ring
    have h2 : a i * m * Real.exp (-(a i * m)) ≤ 1 := by
      have h3 : a i * m ≤ Real.exp (a i * m) := by linarith [Real.add_one_le_exp (a i * m)]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h3
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (v i j - a i * c i j)).le]
  unfold profit
  rw [div_le_iff₀ (by linarith)]
  exact hN.trans (le_mul_of_one_le_right hcap hd)

lemma integrable_dev (i : I) (μ : Measure (Profile J)) [IsFiniteMeasure μ]
    {φ : (J i → ℝ) → (J i → ℝ)} (hφ : Measurable φ) {C : ℝ} (hC : ∀ y j, |φ y j| ≤ C)
    (ha : ∀ i, 0 < a i) :
    Integrable (fun p => profit v c a i (Function.update p i (φ (p i)))) μ := by
  refine Integrable.of_bound
    ((measurable_profit v c a i).comp (measurable_update_dev i hφ)).aestronglyMeasurable
    (∑ j, (C + |c i j|) * Real.exp (v i j + a i * C)) (Eventually.of_forall fun p => ?_)
  rw [profit_update, Real.norm_eq_abs, abs_div]
  have hd : 1 ≤ |1 + E v a i (φ (p i)) + R v a i p| := by
    have h1 := E_pos v a i (φ (p i))
    have h2 := R_nonneg v a i p
    rw [abs_of_nonneg (by linarith)]; linarith
  refine (div_le_self (abs_nonneg _) hd).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have h1 := hC (p i) j
  have h2 := abs_le.1 h1
  have h0 : 0 ≤ C := le_trans (abs_nonneg _) h1
  rw [abs_mul]
  refine mul_le_mul ((abs_sub _ _).trans (by linarith)) ?_ (abs_nonneg _)
    (by linarith [abs_nonneg (c i j)])
  unfold e
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_left h2.1 (ha i).le]

/-! ## The one deviation lemma

If a deviation is weakly better against almost every recommendation, then in a correlated
equilibrium it earns exactly the same almost everywhere. No conditional beliefs are needed. -/

lemma no_gain (ha : ∀ i, 0 < a i) {S : Set ℝ} (hS : ∀ i j, c i j ∈ S) {μ : Measure (Profile J)}
    (h : IsCEq v c a S μ) (i : I) (φ : (J i → ℝ) → (J i → ℝ)) (hφ : Measurable φ)
    (hφS : ∀ y j, φ y j ∈ S)
    (hgain : ∀ᵐ p ∂μ, profit v c a i p ≤ profit v c a i (Function.update p i (φ (p i)))) :
    ∀ᵐ p ∂μ, profit v c a i (Function.update p i (φ (p i))) = profit v c a i p := by
  obtain ⟨hprob, _, hint, hdev⟩ := h
  /- truncation of `φ`: keep it while it is at most `n`, else charge cost -/
  set ψ : ℕ → (J i → ℝ) → (J i → ℝ) := fun n y => if ∀ j, |φ y j| ≤ (n : ℝ) then φ y else c i
    with hψ
  have hψm : ∀ n, Measurable (ψ n) := fun n => by
    refine Measurable.ite ?_ hφ measurable_const
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le
      (continuous_abs.measurable.comp ((measurable_pi_apply j).comp hφ)) measurable_const
  have hψC : ∀ n : ℕ, ∃ C, ∀ y j, |ψ n y j| ≤ C := fun n => by
    refine ⟨n + ∑ j, |c i j|, fun y j => ?_⟩
    have hs : 0 ≤ ∑ j, |c i j| := sum_nonneg fun _ _ => abs_nonneg _
    have h1 : |c i j| ≤ ∑ j, |c i j| :=
      single_le_sum (f := fun j => |c i j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    simp only [hψ]
    split_ifs with hh
    · linarith [hh j]
    · linarith [Nat.cast_nonneg (α := ℝ) n]
  have hψS : ∀ n y j, ψ n y j ∈ S := fun n y j => by
    simp only [hψ]; split_ifs
    exacts [hφS y j, hS i j]
  set F : ℕ → Profile J → ℝ := fun n p => profit v c a i (Function.update p i (ψ n (p i))) with hF
  set G : Profile J → ℝ := fun p => profit v c a i (Function.update p i (φ (p i))) with hG
  set bd : Profile J → ℝ := fun p => |profit v c a i p| + |cap v c a i| with hbd
  have hbdint : Integrable bd μ := (hint i).abs.add (integrable_const _)
  have hGm : AEStronglyMeasurable G μ :=
    ((measurable_profit v c a i).comp (measurable_update_dev i hφ)).aestronglyMeasurable
  have hFG : ∀ᵐ p ∂μ, ∀ n, ‖F n p‖ ≤ bd p := by
    filter_upwards [hgain] with p hp n
    have up : F n p ≤ cap v c a i := profit_le_cap v c a ha i _
    have lo : -|profit v c a i p| ≤ F n p := by
      simp only [hF, hψ]
      split_ifs
      · exact (neg_abs_le _).trans hp
      · rw [profit_update]
        have : N v c a i (c i) = 0 := by simp [N]
        rw [this, zero_div]
        exact neg_nonpos.2 (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    simp only [hbd]
    constructor
    · linarith [abs_nonneg (cap v c a i)]
    · linarith [abs_nonneg (profit v c a i p), le_abs_self (cap v c a i)]
  have hlim : ∀ p, Tendsto (fun n => F n p) atTop (𝓝 (G p)) := fun p => by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n0, hn0⟩ := exists_nat_ge (∑ j, |φ (p i) j|)
    filter_upwards [eventually_ge_atTop n0] with n hn
    have : ∀ j, |φ (p i) j| ≤ (n : ℝ) := fun j =>
      (single_le_sum (f := fun j => |φ (p i) j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
        (hn0.trans (Nat.cast_le.2 hn))
    simp only [hF, hG, hψ, if_pos this]
  have htend : Tendsto (fun n => ∫ p, F n p ∂μ) atTop (𝓝 (∫ p, G p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence bd (fun n => ?_) hbdint (fun n => ?_)
      (Eventually.of_forall hlim)
    · exact ((measurable_profit v c a i).comp
        (measurable_update_dev i (hψm n))).aestronglyMeasurable
    · filter_upwards [hFG] with p hp using hp n
  have hle : ∫ p, G p ∂μ ≤ ∫ p, profit v c a i p ∂μ :=
    le_of_tendsto' htend fun n => hdev i (ψ n) (hψm n) (hψC n) (hψS n)
  have hGint : Integrable G μ := by
    refine hbdint.mono' hGm ?_
    filter_upwards [hFG] with p hp
    exact le_of_tendsto' (hlim p).norm hp
  have hnn : 0 ≤ᵐ[μ] fun p => G p - profit v c a i p := by
    filter_upwards [hgain] with p hp using sub_nonneg.2 hp
  have hint0 : ∫ p, (G p - profit v c a i p) ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hnn)
    rw [integral_sub hGint (hint i)]
    linarith
  have := (integral_eq_zero_iff_of_nonneg_ae hnn (hGint.sub (hint i))).1 hint0
  filter_upwards [this] with p hp
  exact sub_eq_zero.1 hp

/-! ## Step 1: a firm sets one common markup

Replace the firm's prices by the common-markup prices with the same sum `E`. The denominator does
not change, whatever the rivals do, and the numerator rises unless the markup was already common. -/

/-- `T_i = sum_j exp(v_j - a_i c_j)`. -/
noncomputable def T (i : I) : ℝ := ∑ j, Real.exp (v i j - a i * c i j)

lemma T_pos (i : I) : 0 < T v c a i := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- The common markup with the same sum `E` as `y`. -/
noncomputable def mstar (i : I) (y : J i → ℝ) : ℝ := Real.log (T v c a i / E v a i y) / a i

/-- Common-markup prices: cost plus `x / a_i`. -/
noncomputable def q (i : I) (x : ℝ) : J i → ℝ := fun j => c i j + x / a i

lemma e_q (ha : ∀ i, 0 < a i) (i : I) (x : ℝ) (j : J i) :
    e v a i (q c a i x) j = Real.exp (v i j - a i * c i j) * Real.exp (-x) := by
  unfold e q
  rw [← Real.exp_add]
  congr 1
  field_simp [(ha i).ne']
  ring

lemma E_q (ha : ∀ i, 0 < a i) (i : I) (x : ℝ) : E v a i (q c a i x) = T v c a i * Real.exp (-x) := by
  unfold E T
  rw [sum_mul]
  exact sum_congr rfl fun j _ => e_q v c a ha i x j

lemma N_q (ha : ∀ i, 0 < a i) (i : I) (x : ℝ) :
    N v c a i (q c a i x) = x / a i * E v a i (q c a i x) := by
  unfold N E
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by simp [q]

lemma E_common (ha : ∀ i, 0 < a i) (i : I) (y : J i → ℝ) :
    E v a i (q c a i (a i * mstar v c a i y)) = E v a i y := by
  have h : a i * mstar v c a i y = Real.log (T v c a i / E v a i y) := by
    unfold mstar; field_simp [(ha i).ne']
  rw [E_q v c a ha, h, Real.exp_neg, Real.exp_log (div_pos (T_pos v c a i) (E_pos v a i y))]
  field_simp [(T_pos v c a i).ne', (E_pos v a i y).ne']

/-- Gibbs inequality: with `E` fixed, the common markup maximises `N`, strictly. -/
lemma gibbs (ha : ∀ i, 0 < a i) (i : I) (y : J i → ℝ) :
    N v c a i y ≤ mstar v c a i y * E v a i y ∧
    (N v c a i y = mstar v c a i y * E v a i y → y = q c a i (a i * mstar v c a i y)) := by
  set m := mstar v c a i y with hm
  set f : J i → ℝ := e v a i (q c a i (a i * m)) with hf
  have hfsum : ∑ j, f j = E v a i y := E_common v c a ha i y
  have hai := ha i
  have hratio : ∀ j, f j / e v a i y j = Real.exp (a i * (y j - c i j - m)) := by
    intro j
    simp only [hf, e, q]
    rw [← Real.exp_sub]
    congr 1
    field_simp [hai.ne']
    ring
  have hterm : ∀ j, a i * (y j - c i j - m) * e v a i y j ≤ f j - e v a i y j ∧
      (a i * (y j - c i j - m) * e v a i y j = f j - e v a i y j → y j = c i j + m) := by
    intro j
    have hej : 0 < e v a i y j := Real.exp_pos _
    have hfj : f j = Real.exp (a i * (y j - c i j - m)) * e v a i y j := by
      rw [← hratio j, div_mul_cancel₀ _ hej.ne']
    set z := a i * (y j - c i j - m) with hz
    have h1 := Real.add_one_le_exp z
    refine ⟨by nlinarith [mul_le_mul_of_nonneg_right h1 hej.le], fun heq => ?_⟩
    by_contra hne
    have hz0 : z ≠ 0 := by
      rw [hz]; exact mul_ne_zero hai.ne' (fun h => hne (by linarith))
    have h2 := Real.add_one_lt_exp hz0
    nlinarith [mul_lt_mul_of_pos_right h2 hej]
  have hsum : ∑ j, a i * (y j - c i j - m) * e v a i y j = a i * (N v c a i y - m * E v a i y) := by
    unfold N E
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hzero : ∑ j, (f j - e v a i y j) = 0 := by
    rw [sum_sub_distrib, hfsum]; exact sub_self _
  constructor
  · have := sum_le_sum fun j (_ : j ∈ univ) => (hterm j).1
    rw [hsum, hzero] at this
    by_contra hc
    nlinarith [mul_pos hai (sub_pos.2 (lt_of_not_ge hc))]
  · intro heq
    have h0 : ∑ j, a i * (y j - c i j - m) * e v a i y j = ∑ j, (f j - e v a i y j) := by
      rw [hsum, hzero, heq, sub_self, mul_zero]
    have := (sum_eq_sum_iff_of_le fun j (_ : j ∈ univ) => (hterm j).1).1 h0
    funext j
    have := (hterm j).2 (this j (mem_univ j))
    simp only [q]
    rw [this]; field_simp [hai.ne']

lemma measurable_mstar (i : I) : Measurable (mstar v c a i) := by
  unfold mstar E e; fun_prop

lemma measurable_q (i : I) : Measurable (q c a i) := by
  unfold q; fun_prop

/-- In a correlated equilibrium every recommendation has a common markup. -/
lemma ce_common (ha : ∀ i, 0 < a i) {S : Set ℝ} (hS : ∀ i j, Set.Ici (c i j) ⊆ S)
    {μ : Measure (Profile J)} (h : IsCEq v c a S μ) (i : I) :
    ∀ᵐ p ∂μ, ∃ x, p i = q c a i x := by
  have hai := ha i
  /- the common-markup deviation, with the markup cut at zero so that prices stay in `S` -/
  set φ : (J i → ℝ) → (J i → ℝ) := fun y => q c a i (max 0 (a i * mstar v c a i y)) with hφ
  have hφm : Measurable φ := (measurable_q c a i).comp
    (measurable_const.max ((measurable_mstar v c a i).const_mul _))
  have hφS : ∀ y j, φ y j ∈ S := fun y j => hS i j (by
    have := div_nonneg (le_max_left 0 (a i * mstar v c a i y)) hai.le
    simp only [hφ, q, Set.mem_Ici]; linarith)
  have key : ∀ p : Profile J, profit v c a i p ≤ profit v c a i (Function.update p i (φ (p i))) ∧
      (profit v c a i (Function.update p i (φ (p i))) = profit v c a i p →
        ∃ x, p i = q c a i x) := by
    intro p
    set y := p i with hy
    set m := mstar v c a i y with hm
    have hD : 0 < 1 + E v a i y + R v a i p := by
      linarith [E_pos v a i y, R_nonneg v a i p]
    have hmid : profit v c a i (Function.update p i (q c a i (a i * m)))
        = m * E v a i y / (1 + E v a i y + R v a i p) := by
      have hE : E v a i (q c a i (a i * m)) = E v a i y := E_common v c a ha i y
      rw [profit_update, N_q v c a ha, hE]
      congr 1
      field_simp [hai.ne']
    have hle : profit v c a i p ≤ profit v c a i (Function.update p i (q c a i (a i * m))) := by
      rw [hmid, profit_self v c a i p, ← hy]
      exact div_le_div_of_nonneg_right (gibbs v c a ha i y).1 hD.le
    have hge : profit v c a i (Function.update p i (q c a i (a i * m)))
        ≤ profit v c a i (Function.update p i (φ y)) := by
      rcases le_total 0 (a i * m) with h0 | h0
      · simp only [hφ, ← hm, max_eq_right h0, le_refl]
      · have hm0 : m ≤ 0 := by
          by_contra hc; nlinarith [mul_pos hai (lt_of_not_ge hc)]
        have hz : profit v c a i (Function.update p i (φ y)) = 0 := by
          simp only [hφ, ← hm, max_eq_left h0]
          rw [profit_update, N_q v c a ha]; simp
        rw [hz, hmid]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hm0 (E_pos v a i y).le) hD.le
    refine ⟨hle.trans hge, fun heq => ?_⟩
    have h1 : profit v c a i (Function.update p i (q c a i (a i * m))) = profit v c a i p :=
      le_antisymm (hge.trans heq.le) hle
    rw [hmid, profit_self v c a i p, ← hy, div_left_inj' hD.ne'] at h1
    exact ⟨_, (gibbs v c a ha i y).2 h1.symm⟩
  have := no_gain v c a ha (fun i j => hS i j Set.self_mem_Ici) h i φ hφm hφS
    (Eventually.of_forall fun p => (key p).1)
  filter_upwards [this] with p hp using (key p).2 hp

/-! ## Step 2: the best common markup

In `x = a_i * markup`, profit is `h B x / a_i` with `B = T_i / (1 + R)`. -/

noncomputable def hB (B x : ℝ) : ℝ := x * B / (Real.exp x + B)

lemma profit_q (ha : ∀ i, 0 < a i) (i : I) (p : Profile J) (x : ℝ) :
    profit v c a i (Function.update p i (q c a i x))
      = hB (T v c a i / (1 + R v a i p)) x / a i := by
  have h1 : (0 : ℝ) < 1 + R v a i p := by linarith [R_nonneg v a i p]
  have h2 := T_pos v c a i
  have h3 := Real.exp_pos x
  rw [profit_update, N_q v c a ha, E_q v c a ha, hB, Real.exp_neg]
  have h4 : Real.exp x * (1 + R v a i p) + T v c a i ≠ 0 := by positivity
  have h5 : 1 + T v c a i * (Real.exp x)⁻¹ + R v a i p
      = (Real.exp x * (1 + R v a i p) + T v c a i) / Real.exp x := by
    field_simp; ring
  have h6 : Real.exp x + T v c a i / (1 + R v a i p)
      = (Real.exp x * (1 + R v a i p) + T v c a i) / (1 + R v a i p) := by
    field_simp
  rw [h5, h6]
  field_simp [(ha i).ne', h1.ne', h3.ne', h4]

/-- `(x - 1) e^x` increases strictly on `[0, ∞)`. -/
lemma g_mono : StrictMonoOn (fun x : ℝ => (x - 1) * Real.exp x) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx0 : (0 : ℝ) ≤ x := hx
  set d := y - x with hd
  have d0 : 0 < d := sub_pos.2 hxy
  have h1 := Real.add_one_lt_exp (neg_ne_zero.2 d0.ne')
  have h2 : Real.exp y = Real.exp x * Real.exp d := by
    rw [← Real.exp_add]; congr 1; rw [hd]; ring
  have h3 : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add]; simp
  have h4 := mul_lt_mul_of_pos_right h1 (Real.exp_pos d)
  have h5 : 1 ≤ Real.exp d := Real.one_le_exp d0.le
  have h6 : (x - 1) < (y - 1) * Real.exp d := by
    have : y = x + d := by rw [hd]; ring
    rw [this]
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 h5)]
  have h7 := mul_lt_mul_of_pos_left h6 (Real.exp_pos x)
  simp only [h2]
  nlinarith

lemma beta_exists {B : ℝ} (hB0 : 0 < B) : ∃ x, 1 < x ∧ (x - 1) * Real.exp x = B := by
  have hc : ContinuousOn (fun x : ℝ => (x - 1) * Real.exp x) (Set.Icc 1 (1 + B)) := by fun_prop
  have hmem : B ∈ Set.Icc ((1 - 1) * Real.exp 1) ((1 + B - 1) * Real.exp (1 + B)) := by
    refine ⟨by simpa using hB0.le, ?_⟩
    have : 1 ≤ Real.exp (1 + B) := Real.one_le_exp (by linarith)
    have := le_mul_of_one_le_right hB0.le this
    simpa using this
  obtain ⟨x, hx, hxB⟩ := intermediate_value_Icc (by linarith) hc hmem
  refine ⟨x, lt_of_le_of_ne hx.1 fun h => ?_, hxB⟩
  simp only [← h, sub_self, zero_mul] at hxB
  exact hB0.ne hxB

/-- The best reply in `x`: the solution of `(x - 1) e^x = B`. -/
noncomputable def beta (B : ℝ) : ℝ :=
  if h : 0 < B then Classical.choose (beta_exists h) else 1

lemma beta_spec {B : ℝ} (h : 0 < B) : 1 < beta B ∧ (beta B - 1) * Real.exp (beta B) = B := by
  unfold beta
  rw [dif_pos h]
  exact Classical.choose_spec (beta_exists h)

lemma beta_mono {B B' : ℝ} (h : 0 < B) (hle : B ≤ B') : beta B ≤ beta B' := by
  have h' : 0 < B' := h.trans_le hle
  have s := beta_spec h
  have s' := beta_spec h'
  refine (g_mono.le_iff_le (show (0 : ℝ) ≤ beta B by linarith [s.1])
    (show (0 : ℝ) ≤ beta B' by linarith [s'.1])).1 ?_
  simp only [s.2, s'.2]
  exact hle

lemma hB_deriv {B : ℝ} (h : 0 < B) (x : ℝ) :
    HasDerivAt (hB B) (B * (B - (x - 1) * Real.exp x) / (Real.exp x + B) ^ 2) x := by
  have hne : Real.exp x + B ≠ 0 := by have := Real.exp_pos x; linarith
  have := ((hasDerivAt_id x).mul_const B).div ((Real.hasDerivAt_exp x).add_const B) hne
  refine this.congr_deriv ?_
  simp only [id]
  ring

lemma hB_continuous {B : ℝ} (h : 0 < B) : Continuous (hB B) :=
  continuous_iff_continuousAt.2 fun x => (hB_deriv h x).continuousAt

lemma hB_mono {B : ℝ} (h : 0 < B) : StrictMonoOn (hB B) (Set.Iic (beta B)) := by
  have s := beta_spec h
  refine strictMonoOn_of_deriv_pos (convex_Iic _) (hB_continuous h).continuousOn fun x hx => ?_
  rw [interior_Iic] at hx
  have hx' : x < beta B := hx
  rw [(hB_deriv h x).deriv]
  have he := Real.exp_pos x
  refine div_pos (mul_pos h (sub_pos.2 ?_)) (pow_pos (by linarith) 2)
  rcases lt_or_ge x 1 with h1 | h1
  · exact (mul_neg_of_neg_of_pos (by linarith) he).trans h
  · have := g_mono (show (0 : ℝ) ≤ x by linarith) (show (0 : ℝ) ≤ beta B by linarith [s.1]) hx'
    simpa only [s.2] using this

lemma hB_anti {B : ℝ} (h : 0 < B) : StrictAntiOn (hB B) (Set.Ici (beta B)) := by
  have s := beta_spec h
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (hB_continuous h).continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  have hx' : beta B < x := hx
  rw [(hB_deriv h x).deriv]
  have he := Real.exp_pos x
  refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h (sub_neg.2 ?_)) (pow_pos (by linarith) 2)
  have := g_mono (show (0 : ℝ) ≤ beta B by linarith [s.1])
    (show (0 : ℝ) ≤ x by linarith [s.1]) hx'
  simpa only [s.2] using this

lemma hB_max {B : ℝ} (h : 0 < B) (x : ℝ) : hB B x ≤ hB B (beta B) := by
  rcases le_total x (beta B) with h1 | h1
  · exact (hB_mono h).monotoneOn h1 (le_refl (beta B)) h1
  · exact (hB_anti h).antitoneOn (le_refl (beta B)) h1 h1

/-- Moving `x` into an interval that contains the best reply raises profit, strictly if `x` moved. -/
lemma clamp_gain {B L U x : ℝ} (h : 0 < B) (hL : L ≤ beta B) (hU : beta B ≤ U) :
    hB B x ≤ hB B (max L (min U x)) ∧
    (hB B (max L (min U x)) = hB B x → L ≤ x ∧ x ≤ U) := by
  have hLU := hL.trans hU
  rcases lt_or_ge x L with h1 | h1
  · have hc : max L (min U x) = L := by
      rw [min_eq_right (by linarith), max_eq_left h1.le]
    have := hB_mono h (show x ≤ beta B by linarith) hL h1
    rw [hc]
    exact ⟨this.le, fun e => absurd e this.ne'⟩
  rcases lt_or_ge U x with h2 | h2
  · have hc : max L (min U x) = U := by
      rw [min_eq_left h2.le, max_eq_right hLU]
    have := hB_anti h hU (show beta B ≤ x by linarith) h2
    rw [hc]
    exact ⟨this.le, fun e => absurd e this.ne'⟩
  · have hc : max L (min U x) = x := by rw [min_eq_right h2, max_eq_right h1]
    rw [hc]
    exact ⟨le_rfl, fun _ => ⟨h1, h2⟩⟩

/-! ## Step 3: the reduced game and its iteration -/

/-- `B_i` when the rivals use `z`. -/
noncomputable def Bof (i : I) (z : I → ℝ) : ℝ :=
  T v c a i / (1 + ∑ k ∈ univ.erase i, T v c a k * Real.exp (-z k))

/-- The best reply map in `x`. -/
noncomputable def Phi (z : I → ℝ) : I → ℝ := fun i => beta (Bof v c a i z)

lemma Bof_den_pos (i : I) (z : I → ℝ) :
    0 < 1 + ∑ k ∈ univ.erase i, T v c a k * Real.exp (-z k) := by
  have : 0 ≤ ∑ k ∈ univ.erase i, T v c a k * Real.exp (-z k) :=
    sum_nonneg fun k _ => (mul_pos (T_pos v c a k) (Real.exp_pos _)).le
  linarith

lemma Bof_pos (i : I) (z : I → ℝ) : 0 < Bof v c a i z :=
  div_pos (T_pos v c a i) (Bof_den_pos v c a i z)

lemma Bof_mono (i : I) {z w : I → ℝ} (h : ∀ k, z k ≤ w k) : Bof v c a i z ≤ Bof v c a i w := by
  refine div_le_div_of_nonneg_left (T_pos v c a i).le (Bof_den_pos v c a i w) ?_
  refine add_le_add le_rfl (sum_le_sum fun k _ => ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (h k))) (T_pos v c a k).le

lemma Bof_le_T (i : I) (z : I → ℝ) : Bof v c a i z ≤ T v c a i := by
  refine div_le_self (T_pos v c a i).le ?_
  have : 0 ≤ ∑ k ∈ univ.erase i, T v c a k * Real.exp (-z k) :=
    sum_nonneg fun k _ => (mul_pos (T_pos v c a k) (Real.exp_pos _)).le
  linarith

lemma Phi_mono {z w : I → ℝ} (h : ∀ k, z k ≤ w k) (i : I) : Phi v c a z i ≤ Phi v c a w i :=
  beta_mono (Bof_pos v c a i z) (Bof_mono v c a i h)

noncomputable def lo (n : ℕ) : I → ℝ := (Phi v c a)^[n] (fun _ => 1)
noncomputable def hi (n : ℕ) : I → ℝ := (Phi v c a)^[n] (fun i => beta (T v c a i))

lemma lo_succ (n : ℕ) : lo v c a (n + 1) = Phi v c a (lo v c a n) :=
  Function.iterate_succ_apply' _ _ _
lemma hi_succ (n : ℕ) : hi v c a (n + 1) = Phi v c a (hi v c a n) :=
  Function.iterate_succ_apply' _ _ _

lemma Phi_bounds (z : I → ℝ) (i : I) : 1 ≤ Phi v c a z i ∧ Phi v c a z i ≤ beta (T v c a i) :=
  ⟨(beta_spec (Bof_pos v c a i z)).1.le, beta_mono (Bof_pos v c a i z) (Bof_le_T v c a i z)⟩

lemma iter_order (n : ℕ) :
    (∀ i, lo v c a n i ≤ lo v c a (n + 1) i) ∧ (∀ i, hi v c a (n + 1) i ≤ hi v c a n i) ∧
    (∀ i, lo v c a n i ≤ hi v c a n i) := by
  induction n with
  | zero =>
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · rw [lo_succ]; exact (Phi_bounds v c a _ i).1
    · rw [hi_succ]; exact (Phi_bounds v c a _ i).2
    · exact (beta_spec (T_pos v c a i)).1.le
  | succ n ih =>
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · rw [lo_succ v c a (n + 1)]
      conv_lhs => rw [lo_succ]
      exact Phi_mono v c a ih.1 i
    · rw [hi_succ v c a (n + 1)]
      conv_rhs => rw [hi_succ]
      exact Phi_mono v c a ih.2.1 i
    · rw [lo_succ, hi_succ]; exact Phi_mono v c a ih.2.2 i

/-- A limit of the iteration is a fixed point, written without `beta`. -/
lemma limit_fixed (s : ℕ → I → ℝ) (hs : ∀ n, s (n + 1) = Phi v c a (s n)) (l : I → ℝ)
    (hl : ∀ i, Tendsto (fun n => s n i) atTop (𝓝 (l i))) (hl1 : ∀ i, 1 ≤ l i) (i : I) :
    l i = Phi v c a l i := by
  have hcont : Continuous fun z : I → ℝ => Bof v c a i z := by
    refine Continuous.div continuous_const (continuous_const.add
      (continuous_finsetSum _ fun k _ => continuous_const.mul
        (Real.continuous_exp.comp (continuous_apply k).neg))) fun z => (Bof_den_pos v c a i z).ne'
  have h1 : Tendsto (fun n => (s (n + 1) i - 1) * Real.exp (s (n + 1) i)) atTop
      (𝓝 ((l i - 1) * Real.exp (l i))) := by
    have := (hl i).comp (tendsto_add_atTop_nat 1)
    exact (this.sub_const 1).mul (Real.continuous_exp.continuousAt.tendsto.comp this)
  have h2 : Tendsto (fun n => Bof v c a i (s n)) atTop (𝓝 (Bof v c a i l)) :=
    hcont.continuousAt.tendsto.comp (tendsto_pi_nhds.2 hl)
  have h3 : (fun n => (s (n + 1) i - 1) * Real.exp (s (n + 1) i)) = fun n => Bof v c a i (s n) := by
    funext n
    rw [hs n]
    exact (beta_spec (Bof_pos v c a i (s n))).2
  rw [h3] at h1
  have h4 := tendsto_nhds_unique h1 h2
  have s' := beta_spec (Bof_pos v c a i l)
  refine g_mono.injOn (show (0 : ℝ) ≤ l i by linarith [hl1 i])
    (show (0 : ℝ) ≤ Phi v c a l i by unfold Phi; linarith [s'.1]) ?_
  exact h4.trans s'.2.symm

/-- The reduced game has at most one fixed point: the shares must add up to one. -/
lemma fixed_unique (x y : I → ℝ) (hx : ∀ i, x i = Phi v c a x i) (hy : ∀ i, y i = Phi v c a y i) :
    x = y := by
  set D : (I → ℝ) → ℝ := fun z => 1 + ∑ k, T v c a k * Real.exp (-z k) with hD
  have hDpos : ∀ z, 0 < D z := fun z => by
    have : 0 ≤ ∑ k, T v c a k * Real.exp (-z k) :=
      sum_nonneg fun k _ => (mul_pos (T_pos v c a k) (Real.exp_pos _)).le
    simp only [hD]; linarith
  have foc : ∀ z : I → ℝ, (∀ i, z i = Phi v c a z i) → ∀ i,
      1 < z i ∧ (1 - (z i)⁻¹) * Real.exp (z i) = T v c a i / D z := by
    intro z hz i
    have s := beta_spec (Bof_pos v c a i z)
    have hzi : z i = beta (Bof v c a i z) := hz i
    rw [← hzi] at s
    refine ⟨s.1, ?_⟩
    have hz0 : z i ≠ 0 := by linarith [s.1]
    have h1 := s.2
    rw [Bof, eq_div_iff (Bof_den_pos v c a i z).ne'] at h1
    have h2 : D z = 1 + (∑ k ∈ univ.erase i, T v c a k * Real.exp (-z k))
        + T v c a i * Real.exp (-z i) := by
      simp only [hD]
      rw [← add_sum_erase univ (fun k => T v c a k * Real.exp (-z k)) (mem_univ i)]
      ring
    have h3 : Real.exp (z i) * Real.exp (-z i) = 1 := by rw [← Real.exp_add]; simp
    rw [eq_div_iff (hDpos z).ne', h2]
    field_simp
    linear_combination h1 + (z i - 1) * T v c a i * h3
  have shares : ∀ z : I → ℝ, (∀ i, z i = Phi v c a z i) →
      (D z)⁻¹ + ∑ i, (1 - (z i)⁻¹) = 1 := by
    intro z hz
    have h1 : ∀ i, (1 - (z i)⁻¹) = T v c a i * Real.exp (-z i) / D z := by
      intro i
      have h := (foc z hz i).2
      have h3 : Real.exp (z i) * Real.exp (-z i) = 1 := by rw [← Real.exp_add]; simp
      have : (1 - (z i)⁻¹) = (1 - (z i)⁻¹) * Real.exp (z i) * Real.exp (-z i) := by
        rw [mul_assoc, h3, mul_one]
      rw [this, h]; ring
    rw [sum_congr rfl fun i _ => h1 i, ← sum_div, inv_eq_one_div, ← add_div,
      div_eq_one_iff_eq (hDpos z).ne']
  have noless : ∀ x y : I → ℝ, (∀ i, x i = Phi v c a x i) → (∀ i, y i = Phi v c a y i) →
      ¬ D x < D y := by
    intro x y hx hy hlt
    have hmono : ∀ i, y i < x i := by
      intro i
      have h1 := (foc x hx i)
      have h2 := (foc y hy i)
      have h3 : T v c a i / D y < T v c a i / D x :=
        div_lt_div_of_pos_left (T_pos v c a i) (hDpos x) hlt
      rw [← h1.2, ← h2.2] at h3
      by_contra hc
      have hle : x i ≤ y i := le_of_not_gt hc
      have i1 : (y i)⁻¹ ≤ (x i)⁻¹ := inv_anti₀ (by linarith [h1.1]) hle
      have i2 : (x i)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1.1
      have := mul_le_mul (by linarith : 1 - (x i)⁻¹ ≤ 1 - (y i)⁻¹) (Real.exp_le_exp.2 hle)
        (Real.exp_pos _).le (by linarith : 0 ≤ 1 - (y i)⁻¹)
      exact absurd h3 (not_lt.2 this)
    have h1 : ∑ i, (1 - (y i)⁻¹) ≤ ∑ i, (1 - (x i)⁻¹) := by
      refine sum_le_sum fun i _ => ?_
      have := inv_anti₀ (by linarith [(foc y hy i).1]) (hmono i).le
      linarith
    have h2 : (D y)⁻¹ < (D x)⁻¹ := by
      simpa only [one_div] using one_div_lt_one_div_of_lt (hDpos x) hlt
    linarith [shares x hx, shares y hy]
  have hDeq : D x = D y :=
    le_antisymm (le_of_not_gt (noless y x hy hx)) (le_of_not_gt (noless x y hx hy))
  funext i
  have h1 := foc x hx i
  have h2 := foc y hy i
  have e1 : (1 - (x i)⁻¹) * Real.exp (x i) = (1 - (y i)⁻¹) * Real.exp (y i) := by
    rw [h1.2, h2.2, hDeq]
  have strict : StrictMonoOn (fun t : ℝ => (1 - t⁻¹) * Real.exp t) (Set.Ioi 1) := by
    intro s hs t _ hst
    have hs1 : (1 : ℝ) < s := hs
    have i1 : t⁻¹ < s⁻¹ := by
      simpa only [one_div] using one_div_lt_one_div_of_lt (by linarith) hst
    have i2 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
    exact mul_lt_mul (by linarith) (Real.exp_le_exp.2 hst.le) (Real.exp_pos _) (by linarith)
  exact strict.injOn h1.1 h2.1 e1

/-- The iteration closes in on a single fixed point. -/
lemma iter_limit : ∃ x : I → ℝ, (∀ i, x i = Phi v c a x i) ∧
    (∀ i, Tendsto (fun n => lo v c a n i) atTop (𝓝 (x i))) ∧
    (∀ i, Tendsto (fun n => hi v c a n i) atTop (𝓝 (x i))) := by
  have lomono : ∀ i, Monotone fun n => lo v c a n i := fun i =>
    monotone_nat_of_le_succ fun n => (iter_order v c a n).1 i
  have hianti : ∀ i, Antitone fun n => hi v c a n i := fun i =>
    antitone_nat_of_succ_le fun n => (iter_order v c a n).2.1 i
  have lohi : ∀ n i, lo v c a n i ≤ hi v c a n i := fun n => (iter_order v c a n).2.2
  have lo1 : ∀ n i, 1 ≤ lo v c a n i := fun n i => lomono i (Nat.zero_le n)
  have lobdd : ∀ i, BddAbove (Set.range fun n => lo v c a n i) := fun i =>
    ⟨hi v c a 0 i, by rintro _ ⟨n, rfl⟩; exact (lohi n i).trans (hianti i (Nat.zero_le n))⟩
  have hibdd : ∀ i, BddBelow (Set.range fun n => hi v c a n i) := fun i =>
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (lo1 n i).trans (lohi n i)⟩
  set l : I → ℝ := fun i => ⨆ n, lo v c a n i with hl
  set u : I → ℝ := fun i => ⨅ n, hi v c a n i with hu
  have tl : ∀ i, Tendsto (fun n => lo v c a n i) atTop (𝓝 (l i)) := fun i =>
    tendsto_atTop_ciSup (lomono i) (lobdd i)
  have tu : ∀ i, Tendsto (fun n => hi v c a n i) atTop (𝓝 (u i)) := fun i =>
    tendsto_atTop_ciInf (hianti i) (hibdd i)
  have l1 : ∀ i, 1 ≤ l i := fun i => le_ciSup (lobdd i) 0
  have u1 : ∀ i, 1 ≤ u i := fun i => le_ciInf fun n => (lo1 n i).trans (lohi n i)
  have fl := limit_fixed v c a (lo v c a) (lo_succ v c a) l tl l1
  have fu := limit_fixed v c a (hi v c a) (hi_succ v c a) u tu u1
  have : l = u := fixed_unique v c a l u fl fu
  exact ⟨l, fl, tl, this ▸ tu⟩

/-- The equilibrium values of `x = a_i * markup`. -/
noncomputable def xstar : I → ℝ := Classical.choose (iter_limit v c a)

/-- The equilibrium prices: cost plus a firm-specific common markup. -/
noncomputable def pstar : Profile J := fun i => q c a i (xstar v c a i)

lemma xstar_spec : (∀ i, xstar v c a i = Phi v c a (xstar v c a) i) ∧
    (∀ i, Tendsto (fun n => lo v c a n i) atTop (𝓝 (xstar v c a i))) ∧
    (∀ i, Tendsto (fun n => hi v c a n i) atTop (𝓝 (xstar v c a i))) :=
  Classical.choose_spec (iter_limit v c a)

lemma xstar_gt_one (i : I) : 1 < xstar v c a i := by
  rw [(xstar_spec v c a).1 i]
  exact (beta_spec (Bof_pos v c a i _)).1

/-! ## Theorem B -/

/-- `pstar` is a pure Nash equilibrium against all price vectors in `R^{J i}`. -/
theorem pstar_nash (ha : ∀ i, 0 < a i) (i : I) (y : J i → ℝ) :
    profit v c a i (Function.update (pstar v c a) i y) ≤ profit v c a i (pstar v c a) := by
  set p := pstar v c a with hp
  have hai := ha i
  have hR : T v c a i / (1 + R v a i p) = Bof v c a i (xstar v c a) := by
    unfold Bof R
    congr 2
    exact sum_congr rfl fun k _ => E_q v c a ha k _
  have h1 : profit v c a i (Function.update p i y)
      ≤ profit v c a i (Function.update p i (q c a i (a i * mstar v c a i y))) := by
    have hE := E_common v c a ha i y
    rw [profit_update, profit_update, N_q v c a ha, hE]
    have hD : 0 ≤ 1 + E v a i y + R v a i p := by
      linarith [E_pos v a i y, R_nonneg v a i p]
    refine div_le_div_of_nonneg_right ?_ hD
    refine (gibbs v c a ha i y).1.trans (le_of_eq ?_)
    field_simp [hai.ne']
  refine h1.trans ?_
  have h2 : p = Function.update p i (q c a i (xstar v c a i)) :=
    (Function.update_eq_self i p).symm
  conv_rhs => rw [h2]
  rw [profit_q v c a ha, profit_q v c a ha, hR]
  refine div_le_div_of_nonneg_right ?_ hai.le
  have : xstar v c a i = beta (Bof v c a i (xstar v c a)) := (xstar_spec v c a).1 i
  rw [this]
  exact hB_max (Bof_pos v c a i _) _

/-- Existence: the point mass at `pstar` is a correlated equilibrium. -/
theorem ce_dirac (ha : ∀ i, 0 < a i) {S : Set ℝ} (hS : ∀ i j, Set.Ici (c i j) ⊆ S) :
    IsCEq v c a S (Measure.dirac (pstar v c a)) := by
  have hmem : ∀ i j, pstar v c a i j ∈ S := fun i j => hS i j (by
    simp only [pstar, q, Set.mem_Ici]
    have h0 : 0 ≤ xstar v c a i / a i :=
      div_nonneg (by linarith [xstar_gt_one v c a i]) (ha i).le
    linarith)
  refine ⟨inferInstance, ?_, fun i => integrable_dirac (by simp), fun i φ _ _ _ => ?_⟩
  · rw [ae_dirac_eq]
    exact hmem
  · rw [integral_dirac, integral_dirac]
    exact pstar_nash v c a ha i _

/-- Uniqueness: every correlated equilibrium is the point mass at `pstar`. -/
theorem ce_unique (ha : ∀ i, 0 < a i) {S : Set ℝ} (hS : ∀ i j, Set.Ici (c i j) ⊆ S)
    {μ : Measure (Profile J)} (h : IsCEq v c a S μ) : μ = Measure.dirac (pstar v c a) := by
  have hprob : IsProbabilityMeasure μ := h.1
  set j0 : ∀ i, J i := fun i => Classical.arbitrary (J i) with hj0
  set X : Profile J → I → ℝ := fun p i => a i * (p i (j0 i) - c i (j0 i)) with hX
  have hcommon : ∀ᵐ p ∂μ, ∀ i, p i = q c a i (X p i) := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [ce_common v c a ha hS h i] with p hp
    obtain ⟨x, hx⟩ := hp
    have : X p i = x := by
      simp only [hX, hx, q]
      field_simp [(ha i).ne']
      ring
    rw [this]; exact hx
  have hB' : ∀ᵐ p ∂μ, ∀ i, T v c a i / (1 + R v a i p) = Bof v c a i (X p) := by
    filter_upwards [hcommon] with p hp i
    unfold Bof R
    congr 2
    refine sum_congr rfl fun k _ => ?_
    conv_lhs => rw [hp k]
    exact E_q v c a ha k _
  /- one round of elimination -/
  have step : ∀ (i : I) (L U : ℝ), 0 ≤ L → L ≤ U →
      (∀ᵐ p ∂μ, L ≤ beta (Bof v c a i (X p)) ∧ beta (Bof v c a i (X p)) ≤ U) →
      ∀ᵐ p ∂μ, L ≤ X p i ∧ X p i ≤ U := by
    intro i L U hL0 _ hbr
    have hai := ha i
    set φ : (J i → ℝ) → (J i → ℝ) :=
      fun y => q c a i (max L (min U (a i * (y (j0 i) - c i (j0 i))))) with hφ
    have hφm : Measurable φ := (measurable_q c a i).comp (by fun_prop)
    have hφS : ∀ y j, φ y j ∈ S := fun y j => hS i j (by
      have h0 : 0 ≤ max L (min U (a i * (y (j0 i) - c i (j0 i)))) / a i :=
        div_nonneg (hL0.trans (le_max_left _ _)) hai.le
      simp only [hφ, q, Set.mem_Ici]; linarith)
    have key : ∀ᵐ p ∂μ, profit v c a i p ≤ profit v c a i (Function.update p i (φ (p i))) ∧
        (profit v c a i (Function.update p i (φ (p i))) = profit v c a i p →
          L ≤ X p i ∧ X p i ≤ U) := by
      filter_upwards [hcommon, hB', hbr] with p hp hB1 hbrp
      have h1 : profit v c a i p = hB (Bof v c a i (X p)) (X p i) / a i := by
        have : p = Function.update p i (q c a i (X p i)) := by
          rw [← hp i, Function.update_eq_self]
        conv_lhs => rw [this]
        rw [profit_q v c a ha, hB1 i]
      have h2 : profit v c a i (Function.update p i (φ (p i)))
          = hB (Bof v c a i (X p)) (max L (min U (X p i))) / a i := by
        rw [hφ]
        rw [profit_q v c a ha, hB1 i]
      have cg := clamp_gain (x := X p i) (Bof_pos v c a i (X p)) hbrp.1 hbrp.2
      rw [h1, h2]
      refine ⟨div_le_div_of_nonneg_right cg.1 hai.le, fun heq => cg.2 ?_⟩
      exact (div_left_inj' hai.ne').1 heq
    have := no_gain v c a ha (fun i j => hS i j Set.self_mem_Ici) h i φ hφm hφS
      (key.mono fun p hp => hp.1)
    filter_upwards [this, key] with p hp hk using hk.2 hp
  have box : ∀ n, ∀ᵐ p ∂μ, ∀ i, lo v c a n i ≤ X p i ∧ X p i ≤ hi v c a n i := by
    intro n
    induction n with
    | zero =>
      refine ae_all_iff.2 fun i => ?_
      refine step i 1 (beta (T v c a i)) zero_le_one (beta_spec (T_pos v c a i)).1.le ?_
      exact Eventually.of_forall fun p => Phi_bounds v c a (X p) i
    | succ n ih =>
      refine ae_all_iff.2 fun i => ?_
      have lo0 : ∀ k, 1 ≤ lo v c a (n + 1) k := fun k => by
        rw [lo_succ]; exact (Phi_bounds v c a _ k).1
      refine step i _ _ (zero_le_one.trans (lo0 i)) ((iter_order v c a (n + 1)).2.2 i) ?_
      filter_upwards [ih] with p hp
      rw [lo_succ, hi_succ]
      exact ⟨Phi_mono v c a (fun k => (hp k).1) i, Phi_mono v c a (fun k => (hp k).2) i⟩
  have hpoint : ∀ᵐ p ∂μ, p = pstar v c a := by
    filter_upwards [ae_all_iff.2 box, hcommon] with p hp hc
    funext i
    have hx : X p i = xstar v c a i :=
      le_antisymm
        (ge_of_tendsto' ((xstar_spec v c a).2.2 i) fun n => (hp n i).2)
        (le_of_tendsto' ((xstar_spec v c a).2.1 i) fun n => (hp n i).1)
    rw [hc i, hx]
    rfl
  calc μ = μ.map id := Measure.map_id.symm
    _ = μ.map (fun _ => pstar v c a) := Measure.map_congr hpoint
    _ = Measure.dirac (pstar v c a) := by rw [Measure.map_const, measure_univ, one_smul]

/-- **Theorem B** (multiproduct logit): there is exactly one correlated equilibrium, and it is the
point mass at the Nash equilibrium `pstar`. `S` is the set of allowed prices: any set containing
all prices above cost, in particular all of `ℝ`, and `[0, ∞)` when costs are nonnegative. -/
theorem theorem_B (ha : ∀ i, 0 < a i) {S : Set ℝ} (hS : ∀ i j, Set.Ici (c i j) ⊆ S)
    (μ : Measure (Profile J)) : IsCEq v c a S μ ↔ μ = Measure.dirac (pstar v c a) :=
  ⟨ce_unique v c a ha hS, fun h => h ▸ ce_dirac v c a ha hS⟩

/-- Theorem B with prices in all of `ℝ`. -/
theorem theorem_B_real (ha : ∀ i, 0 < a i) : ∃! μ, IsCEq v c a Set.univ μ :=
  ⟨_, ce_dirac v c a ha fun _ _ => Set.subset_univ _,
    fun _ h => ce_unique v c a ha (fun _ _ => Set.subset_univ _) h⟩

/-- Theorem B with prices in `[0, ∞)` and nonnegative costs. -/
theorem theorem_B_nonneg (ha : ∀ i, 0 < a i) (hc : ∀ i j, 0 ≤ c i j) :
    ∃! μ, IsCEq v c a (Set.Ici 0) μ :=
  ⟨_, ce_dirac v c a ha fun i j => Set.Ici_subset_Ici.2 (hc i j),
    fun _ h => ce_unique v c a ha (fun i j => Set.Ici_subset_Ici.2 (hc i j)) h⟩

/-- The pure Nash equilibrium is unique too. -/
theorem nash_unique (ha : ∀ i, 0 < a i) (p : Profile J)
    (hp : ∀ i y, profit v c a i (Function.update p i y) ≤ profit v c a i p) : p = pstar v c a := by
  have h : IsCEq v c a Set.univ (Measure.dirac p) := by
    refine ⟨inferInstance, by simp, fun i => integrable_dirac (by simp), fun i φ _ _ _ => ?_⟩
    rw [integral_dirac, integral_dirac]
    exact hp i _
  have := ce_unique v c a ha (fun _ _ => Set.subset_univ _) h
  exact dirac_eq_dirac_iff.1 this

/-- Integrability is not a restriction. Profit is bounded above, so its expectation is a number
in `[-∞, ∞)`; if it is at least the 0 earned by pricing at cost, profit is integrable. -/
theorem integrable_of_expected_nonneg (ha : ∀ i, 0 < a i) (i : I) (μ : Measure (Profile J))
    [IsProbabilityMeasure μ]
    (h : (0 : EReal) ≤ ((∫⁻ p, ENNReal.ofReal (profit v c a i p) ∂μ : ENNReal) : EReal)
      - ((∫⁻ p, ENNReal.ofReal (-profit v c a i p) ∂μ : ENNReal) : EReal)) :
    Integrable (profit v c a i) μ := by
  have hpos : (∫⁻ p, ENNReal.ofReal (profit v c a i p) ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := cap v c a i)) ?_
    refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (profit_le_cap v c a ha i p)).trans ?_
    simp
  have hneg : (∫⁻ p, ENNReal.ofReal (-profit v c a i p) ∂μ) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at h
    exact absurd h (by simp)
  refine ⟨(measurable_profit v c a i).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have : ∀ p, ENNReal.ofReal ‖profit v c a i p‖ ≤
      ENNReal.ofReal (profit v c a i p) + ENNReal.ofReal (-profit v c a i p) := fun p => by
    rw [Real.norm_eq_abs]
    rcases le_total 0 (profit v c a i p) with h0 | h0
    · rw [abs_of_nonneg h0]; exact le_add_right le_rfl
    · rw [abs_of_nonpos h0]; exact le_add_left le_rfl
  refine lt_of_le_of_lt (lintegral_mono this) ?_
  rw [lintegral_add_left (measurable_profit v c a i).ennreal_ofReal]
  exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hpos, lt_top_iff_ne_top.2 hneg⟩

end Logit

/-! # Part 3: best replies to conditional beliefs, and mixed Nash equilibria

The definitions here take the profit functions `π` as an argument, so they serve both plain and
nested logit. -/

section Bridge

open ProbabilityTheory

variable {I : Type*} [Fintype I] [DecidableEq I] {J : I → Type*} [∀ i, Fintype (J i)]
variable (π : I → Profile J → ℝ) (c : ∀ i, J i → ℝ)

/-- `IsCEq` for arbitrary profit functions `π`. -/
def IsCEqOf (S : Set ℝ) (μ : Measure (Profile J)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ p ∂μ, ∀ i j, p i j ∈ S) ∧ (∀ i, Integrable (π i) μ) ∧
  ∀ (i : I) (φ : (J i → ℝ) → (J i → ℝ)), Measurable φ → (∃ C, ∀ y j, |φ y j| ≤ C) →
    (∀ y j, φ y j ∈ S) →
    ∫ p, π i (Function.update p i (φ (p i))) ∂μ ≤ ∫ p, π i p ∂μ

/-- `IsCEq` of Part 2 is the instance for plain logit. -/
lemma isCEq_iff_of (v : ∀ i, J i → ℝ) (a : I → ℝ) (S : Set ℝ) (μ : Measure (Profile J)) :
    IsCEq v c a S μ ↔ IsCEqOf (profit v c a) S μ := Iff.rfl

/-- What is used about the profit functions. -/
structure Regular : Prop where
  meas : ∀ i, Measurable (π i)
  /-- profit is bounded above -/
  above : ∀ i, ∃ M, ∀ p, π i p ≤ M
  /-- with own prices bounded, profit is bounded whatever the rivals do -/
  own : ∀ (i : I) (C : ℝ), ∃ B, ∀ (p : Profile J) (y : J i → ℝ), (∀ j, |y j| ≤ C) →
    |π i (Function.update p i y)| ≤ B
  /-- pricing at cost earns nothing -/
  atCost : ∀ (i : I) (p : Profile J), π i (Function.update p i (c i)) = 0

/-- The paper's definition: given its recommendation `y`, each firm's `y` maximises its expected
profit, over all price vectors in `S`, under the conditional law of the profile given `p i = y`
(only the rivals' coordinates of that law matter). -/
def IsBestReplyLaw (S : Set ℝ) (μ : Measure (Profile J)) [IsFiniteMeasure μ] : Prop :=
  (∀ᵐ p ∂μ, ∀ i j, p i j ∈ S) ∧
  ∀ i, ∀ᵐ y ∂(μ.map fun p => p i), ∀ z : J i → ℝ, (∀ j, z j ∈ S) →
    ∫ p, π i (Function.update p i z) ∂(condDistrib id (fun p : Profile J => p i) μ y)
      ≤ ∫ p, π i (Function.update p i y) ∂(condDistrib id (fun p : Profile J => p i) μ y)

variable {π c}

lemma measurable_upd (i : I) :
    Measurable fun z : (J i → ℝ) × Profile J => Function.update z.2 i z.1 := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases hk : k = i
  · subst hk
    simp only [Function.update_self]
    exact measurable_fst
  · simp only [Function.update_of_ne hk]
    exact (measurable_pi_apply k).comp measurable_snd

lemma Regular.integrable_own (hr : Regular π c) (i : I) (ν : Measure (Profile J))
    [IsFiniteMeasure ν] (y : J i → ℝ) : Integrable (fun p => π i (Function.update p i y)) ν := by
  obtain ⟨B, hB0⟩ := hr.own i (∑ j, |y j|)
  refine Integrable.of_bound ((hr.meas i).comp
    ((measurable_upd i).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable B
    (Eventually.of_forall fun p => ?_)
  exact hB0 p y fun j =>
    single_le_sum (f := fun j => |y j|) (fun _ _ => abs_nonneg _) (mem_univ j)

/-- A law whose recommendations are best replies to the conditional beliefs is a correlated
equilibrium in the sense of `IsCEq`, integrability of profit included. -/
theorem bestReply_isCEq (hr : Regular π c) {S : Set ℝ} (hc : ∀ i j, c i j ∈ S)
    (μ : Measure (Profile J)) [IsProbabilityMeasure μ] (h : IsBestReplyLaw π S μ) :
    IsCEqOf π S μ := by
  obtain ⟨hS, hbr⟩ := h
  have main : ∀ i, Integrable (π i) μ ∧
      ∀ (φ : (J i → ℝ) → (J i → ℝ)), Measurable φ → (∃ C, ∀ y j, |φ y j| ≤ C) →
        (∀ y j, φ y j ∈ S) →
        ∫ p, π i (Function.update p i (φ (p i))) ∂μ ≤ ∫ p, π i p ∂μ := by
    intro i
    have hX : Measurable fun p : Profile J => p i := measurable_pi_apply i
    set ν := μ.map fun p => p i with hν
    have : IsProbabilityMeasure ν := ⟨by rw [hν, Measure.map_apply hX MeasurableSet.univ]; simp⟩
    set κ := condDistrib id (fun p : Profile J => p i) μ with hκ
    have hjoint : ν ⊗ₘ κ = μ.map fun p => (p i, p) :=
      compProd_map_condDistrib hX.aemeasurable aemeasurable_id
    have hpair : Measurable fun p : Profile J => (p i, p) := hX.prodMk measurable_id
    /- under `κ y` the firm's own coordinate is `y` -/
    have hown : ∀ᵐ y ∂ν, ∀ᵐ p ∂(κ y), p i = y := by
      refine Measure.ae_ae_of_ae_compProd (p := fun z : (J i → ℝ) × Profile J => z.2 i = z.1) ?_
      rw [hjoint, ae_map_iff hpair.aemeasurable]
      · exact Eventually.of_forall fun _ => rfl
      · exact measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_fst
    have hrec : ∀ᵐ y ∂ν, ∀ j, y j ∈ S := by
      have h1 : ∀ᵐ p ∂μ, ∀ j, p i j ∈ S := hS.mono fun p hp => hp i
      have h2 : ∀ᵐ p ∂μ, p i ∈ {y : J i → ℝ | ∀ j, y j ∈ S} := h1
      /- through a measurable null set, since `S` need not be measurable -/
      have h3 : ∀ᵐ y ∂ν, ∀ᵐ p ∂(κ y), ∀ j, p i j ∈ S := by
        refine Measure.ae_ae_of_ae_compProd (p := fun z : (J i → ℝ) × Profile J => ∀ j, z.2 i j ∈ S) ?_
        rw [hjoint]
        have h4 : ∀ᵐ p ∂μ, ∀ j, (p i) j ∈ S := h1
        obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 h4)
        rw [ae_iff]
        refine measure_mono_null (t := Prod.snd ⁻¹' t) (fun z hz => ht hz) ?_
        rw [Measure.map_apply hpair (measurable_snd htm)]
        exact ht0
      filter_upwards [h3, hown] with y h3 h4
      obtain ⟨p, hp, hp'⟩ := (h3.and h4).exists
      intro j
      rw [← hp']; exact hp j
    obtain ⟨M, hM⟩ := hr.above i
    have hπ := hr.meas i
    /- integrability -/
    have hint : Integrable (π i) μ := by
      have hneg : ∀ᵐ y ∂ν, ∫⁻ p, ENNReal.ofReal (-π i p) ∂(κ y) ≤ ENNReal.ofReal M := by
        filter_upwards [hbr i, hown, hrec] with y h1 h2 h3
        have h0 := h1 (c i) (hc i)
        simp only [hr.atCost, integral_zero] at h0
        have heq : (fun p => π i (Function.update p i y)) =ᵐ[κ y] π i :=
          h2.mono fun p hp => by
            show π i (Function.update p i y) = π i p
            rw [← hp, Function.update_eq_self]
        have hi : Integrable (π i) (κ y) := (hr.integrable_own i (κ y) y).congr heq
        rw [← hκ, integral_congr_ae heq, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
          at h0
        have hpos : ∫⁻ p, ENNReal.ofReal (π i p) ∂(κ y) ≤ ENNReal.ofReal M := by
          refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hM p)).trans ?_
          have : IsProbabilityMeasure (κ y) := by rw [hκ]; infer_instance
          simp
        have hfin : ∫⁻ p, ENNReal.ofReal (π i p) ∂(κ y) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpos
        have hfin' : ∫⁻ p, ENNReal.ofReal (-π i p) ∂(κ y) ≠ ⊤ := by
          have := hi.neg.hasFiniteIntegral
          rw [hasFiniteIntegral_iff_norm] at this
          refine ne_top_of_le_ne_top this.ne (lintegral_mono fun p => ?_)
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        refine le_trans ?_ hpos
        exact (ENNReal.toReal_le_toReal hfin' hfin).1 (by linarith)
      have htot : ∫⁻ p, ENNReal.ofReal (-π i p) ∂μ ≤ ENNReal.ofReal M := by
        have hf : Measurable fun z : (J i → ℝ) × Profile J => ENNReal.ofReal (-π i z.2) :=
          (hπ.comp measurable_snd).neg.ennreal_ofReal
        have h1 : ∫⁻ p, ENNReal.ofReal (-π i p) ∂μ
            = ∫⁻ y, ∫⁻ p, ENNReal.ofReal (-π i p) ∂(κ y) ∂ν := by
          rw [← Measure.lintegral_compProd hf, hjoint, lintegral_map hf hpair]
        rw [h1]
        refine (lintegral_mono_ae hneg).trans ?_
        simp
      have hpos : ∫⁻ p, ENNReal.ofReal (π i p) ∂μ ≤ ENNReal.ofReal M := by
        refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hM p)).trans ?_
        simp
      refine ⟨hπ.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have : ∀ p, ENNReal.ofReal ‖π i p‖ ≤
          ENNReal.ofReal (π i p) + ENNReal.ofReal (-π i p) := fun p => by
        rw [Real.norm_eq_abs]
        rcases le_total 0 (π i p) with h0 | h0
        · rw [abs_of_nonneg h0]; exact le_add_right le_rfl
        · rw [abs_of_nonpos h0]; exact le_add_left le_rfl
      refine lt_of_le_of_lt (lintegral_mono this) ?_
      rw [lintegral_add_left hπ.ennreal_ofReal]
      exact ENNReal.add_lt_top.2 ⟨hpos.trans_lt ENNReal.ofReal_lt_top,
        htot.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hint, fun φ hφ ⟨C, hC⟩ hφS => ?_⟩
    /- obedience -/
    obtain ⟨B, hB0⟩ := hr.own i C
    set f : (J i → ℝ) × Profile J → ℝ := fun z => π i (Function.update z.2 i (φ z.1)) with hf
    set g : (J i → ℝ) × Profile J → ℝ := fun z => π i z.2 with hg
    have hfm : Measurable f := hπ.comp ((measurable_upd i).comp
      ((hφ.comp measurable_fst).prodMk measurable_snd))
    have hgm : Measurable g := hπ.comp measurable_snd
    have hfi : Integrable f (ν ⊗ₘ κ) :=
      Integrable.of_bound hfm.aestronglyMeasurable B
        (Eventually.of_forall fun z => hB0 z.2 _ fun j => hC _ j)
    have hgi : Integrable g (ν ⊗ₘ κ) := by
      rw [hjoint]
      exact (integrable_map_measure hgm.aestronglyMeasurable hpair.aemeasurable).2 hint
    have ef : ∫ p, π i (Function.update p i (φ (p i))) ∂μ = ∫ y, ∫ p, f (y, p) ∂(κ y) ∂ν := by
      rw [← Measure.integral_compProd hfi, hjoint,
        integral_map hpair.aemeasurable hfm.aestronglyMeasurable]
    have eg : ∫ p, π i p ∂μ = ∫ y, ∫ p, g (y, p) ∂(κ y) ∂ν := by
      rw [← Measure.integral_compProd hgi, hjoint,
        integral_map hpair.aemeasurable hgm.aestronglyMeasurable]
    rw [ef, eg]
    have inner : ∀ F : (J i → ℝ) × Profile J → ℝ, Integrable F (ν ⊗ₘ κ) →
        Integrable (fun y => ∫ p, F (y, p) ∂(κ y)) ν := fun F hF =>
      ((Measure.integrable_compProd_iff hF.1).1 hF).2.mono' hF.1.integral_kernel_compProd
        (Eventually.of_forall fun _ => norm_integral_le_integral_norm _)
    refine integral_mono_ae (inner f hfi) (inner g hgi) ?_
    filter_upwards [hbr i, hown] with y h1 h2
    have h0 := h1 (φ y) (hφS y)
    refine h0.trans_eq (integral_congr_ae (h2.mono fun p hp => ?_))
    simp only [hg]
    rw [← hp, Function.update_eq_self]
  exact ⟨‹_›, hS, fun i => (main i).1, fun i => (main i).2⟩

/-- Finiteness of expected profit is not a restriction, for any regular `π`: the expectation,
read in `[-∞, ∞)`, is at least the 0 of pricing at cost only if profit is integrable. -/
theorem regular_integrable_of_nonneg (hr : Regular π c) (i : I) (μ : Measure (Profile J))
    [IsProbabilityMeasure μ]
    (h : (0 : EReal) ≤ ((∫⁻ p, ENNReal.ofReal (π i p) ∂μ : ENNReal) : EReal)
      - ((∫⁻ p, ENNReal.ofReal (-π i p) ∂μ : ENNReal) : EReal)) :
    Integrable (π i) μ := by
  obtain ⟨M, hM⟩ := hr.above i
  have hpos : (∫⁻ p, ENNReal.ofReal (π i p) ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) ?_
    refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hM p)).trans ?_
    simp
  have hneg : (∫⁻ p, ENNReal.ofReal (-π i p) ∂μ) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at h
    exact absurd h (by simp)
  refine ⟨(hr.meas i).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have : ∀ p, ENNReal.ofReal ‖π i p‖ ≤
      ENNReal.ofReal (π i p) + ENNReal.ofReal (-π i p) := fun p => by
    rw [Real.norm_eq_abs]
    rcases le_total 0 (π i p) with h0 | h0
    · rw [abs_of_nonneg h0]; exact le_add_right le_rfl
    · rw [abs_of_nonpos h0]; exact le_add_left le_rfl
  refine lt_of_le_of_lt (lintegral_mono this) ?_
  rw [lintegral_add_left (hr.meas i).ennreal_ofReal]
  exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hpos, lt_top_iff_ne_top.2 hneg⟩

/-! ## Independent mixed strategies -/

/-- Mixed Nash equilibrium: independent price laws `ν i` with prices in `S`, finite expected
profits, and no price vector in `S` earning a firm more than its expected profit. (Ruling out pure
deviations also rules out mixed ones.) -/
def IsMixedNE (π : I → Profile J → ℝ) (S : Set ℝ) (ν : ∀ i, Measure (J i → ℝ)) : Prop :=
  (∀ i, IsProbabilityMeasure (ν i)) ∧ (∀ i, ∀ᵐ y ∂(ν i), ∀ j, y j ∈ S) ∧
  (∀ i, Integrable (π i) (Measure.pi ν)) ∧
  ∀ (i : I) (z : J i → ℝ), (∀ j, z j ∈ S) →
    ∫ p, π i (Function.update p i z) ∂(Measure.pi ν) ≤ ∫ p, π i p ∂(Measure.pi ν)

/-- Replacing coordinate `i` by an independent draw from `ν i` does not change the product law. -/
lemma pi_update (ν : ∀ i, Measure (J i → ℝ)) [∀ i, IsProbabilityMeasure (ν i)] (i : I) :
    ((ν i).prod (Measure.pi ν)).map (fun z => Function.update z.2 i z.1) = Measure.pi ν := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_upd i) (MeasurableSet.univ_pi hs)]
  have : (fun z : (J i → ℝ) × Profile J => Function.update z.2 i z.1) ⁻¹' (Set.univ.pi s)
      = (s i) ×ˢ (Set.univ.pi (Function.update s i Set.univ)) := by
    ext ⟨y, p⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun k => ?_⟩
      by_cases hk : k = i
      · subst hk; simp
      · simpa [Function.update_of_ne hk] using h k
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk; simpa using h1
      · simpa [Function.update_of_ne hk] using h2 k
  rw [this, Measure.prod_prod, Measure.pi_pi,
    ← mul_prod_erase univ (fun k => ν k (s k)) (mem_univ i),
    ← mul_prod_erase univ (fun k => ν k (Function.update s i Set.univ k)) (mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]

/-- The product of a mixed Nash equilibrium satisfies the paper's best reply definition. -/
theorem mixedNE_bestReply (hr : Regular π c) {S : Set ℝ} (ν : ∀ i, Measure (J i → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] (h : IsMixedNE π S ν) :
    IsBestReplyLaw π S (Measure.pi ν) := by
  obtain ⟨_, hsupp, hint, hdev⟩ := h
  set μ := Measure.pi ν with hμ
  have heval : ∀ i, μ.map (fun p => p i) = ν i := fun i => (measurePreserving_eval ν i).map_eq
  refine ⟨?_, fun i => ?_⟩
  · exact ae_all_iff.2 fun i =>
      (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hsupp i)
  have hX : Measurable fun p : Profile J => p i := measurable_pi_apply i
  have hupd := measurable_upd (I := I) (J := J) i
  /- the conditional law given `p i = y` is the product law with coordinate `i` set to `y` -/
  set κ : Kernel (J i → ℝ) (Profile J) :=
    (Kernel.id ×ₖ Kernel.const (J i → ℝ) μ).map (fun z => Function.update z.2 i z.1) with hκ
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hupd
  have hκl : ∀ (y) (F : Profile J → ENNReal), Measurable F →
      ∫⁻ p, F p ∂(κ y) = ∫⁻ p, F (Function.update p i y) ∂μ := by
    intro y F hF
    rw [hκ, Kernel.lintegral_map _ hupd _ hF, Kernel.lintegral_id_prod]
    · simp
    · exact hF.comp hupd
  have hκm : ∀ y, κ y = μ.map (fun p => Function.update p i y) := fun y => by
    have hm : Measurable fun p : Profile J => Function.update p i y :=
      hupd.comp (measurable_const.prodMk measurable_id)
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [hκl y F hF, lintegral_map hF hm]
  have hjoint : μ.map (fun p => (p i, p)) = μ.map (fun p => p i) ⊗ₘ κ := by
    have hpair : Measurable fun p : Profile J => (p i, p) := hX.prodMk measurable_id
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hF' : Measurable fun z : (J i → ℝ) × Profile J => F (z.1, Function.update z.2 i z.1) :=
      hF.comp (measurable_fst.prodMk hupd)
    rw [heval, Measure.lintegral_compProd hF, lintegral_map hF hpair]
    have h1 : ∫⁻ p, F (p i, p) ∂μ = ∫⁻ z, F (z.1, Function.update z.2 i z.1) ∂((ν i).prod μ) := by
      have hu : ((ν i).prod μ).map (fun z => Function.update z.2 i z.1) = μ := pi_update ν i
      conv_lhs => rw [← hu]
      rw [lintegral_map (show Measurable (fun p : Profile J => F (p i, p)) from hF.comp hpair) hupd]
      simp only [Function.update_self, hμ]
    rw [h1, lintegral_prod _ hF'.aemeasurable]
    refine lintegral_congr fun y => ?_
    exact (hκl y (fun p => F (y, p)) (hF.comp (measurable_const.prodMk measurable_id))).symm
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd (μ := μ) (X := fun p : Profile J => p i)
    (Y := id) hX.aemeasurable aemeasurable_id hjoint
  /- the value of the price vector `z` against the others -/
  set V : (J i → ℝ) → ℝ := fun z => ∫ p, π i (Function.update p i z) ∂μ with hV
  have hVκ : ∀ y z, ∫ p, π i (Function.update p i z) ∂(κ y) = V z := by
    intro y z
    have hm : Measurable fun p : Profile J => Function.update p i y :=
      hupd.comp (measurable_const.prodMk measurable_id)
    rw [hκm, integral_map hm.aemeasurable]
    · simp only [hV, Function.update_idem]
    · exact ((hr.meas i).comp
        (hupd.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  /- a recommended price vector earns the expected profit -/
  have hmean : ∀ᵐ y ∂(ν i), V y = ∫ p, π i p ∂μ := by
    have hgm : Measurable fun z : (J i → ℝ) × Profile J => π i (Function.update z.2 i z.1) :=
      (hr.meas i).comp hupd
    have hgi : Integrable (fun z : (J i → ℝ) × Profile J => π i (Function.update z.2 i z.1))
        ((ν i).prod μ) := by
      have := (integrable_map_measure (μ := (ν i).prod μ)
        (f := fun z => Function.update z.2 i z.1) (g := π i)
        (hr.meas i).aestronglyMeasurable hupd.aemeasurable)
      rw [pi_update ν i] at this
      exact this.1 (hint i)
    have hVi : Integrable V (ν i) := hgi.integral_prod_left
    have htot : ∫ y, V y ∂(ν i) = ∫ p, π i p ∂μ := by
      have h1 : ∫ p, π i p ∂μ
          = ∫ z, π i (Function.update z.2 i z.1) ∂((ν i).prod μ) := by
        have hu : ((ν i).prod μ).map (fun z => Function.update z.2 i z.1) = μ := pi_update ν i
        conv_lhs => rw [← hu]
        rw [integral_map hupd.aemeasurable (hr.meas i).aestronglyMeasurable]
      rw [h1, integral_prod _ hgi]
    have hle : ∀ᵐ y ∂(ν i), 0 ≤ (∫ p, π i p ∂μ) - V y :=
      (hsupp i).mono fun y hy => sub_nonneg.2 (hdev i y hy)
    have h0 : ∫ y, ((∫ p, π i p ∂μ) - V y) ∂(ν i) = 0 := by
      rw [integral_sub (integrable_const _) hVi, htot]
      simp
    have := (integral_eq_zero_iff_of_nonneg_ae hle ((integrable_const _).sub hVi)).1 h0
    filter_upwards [this] with y hy
    have : (∫ p, π i p ∂μ) - V y = 0 := hy
    linarith
  rw [heval] at hcd ⊢
  filter_upwards [hcd, hmean] with y h1 h2 z hz
  rw [h1, hVκ, hVκ, h2]
  exact hdev i z hz

/-- A pure equilibrium, as point masses, is a mixed one. -/
lemma pi_dirac' (p : Profile J) :
    Measure.pi (fun i => Measure.dirac (p i)) = Measure.dirac p := by
  refine Measure.pi_eq fun s hs => ?_
  classical
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [fun i => Measure.dirac_apply' (p i) (hs i)]
  by_cases h : p ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem h, prod_eq_one fun i _ => ?_]
    · rfl
    · rw [Set.indicator_of_mem (h i (Set.mem_univ i))]; rfl
  · rw [Set.indicator_of_notMem h]
    simp only [Set.mem_univ_pi, not_forall] at h
    obtain ⟨i, hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm

lemma dirac_mixedNE {S : Set ℝ} (p : Profile J) (hp : ∀ i j, p i j ∈ S)
    (hn : ∀ i z, π i (Function.update p i z) ≤ π i p) :
    IsMixedNE π S (fun i => Measure.dirac (p i)) := by
  refine ⟨fun _ => inferInstance, fun i => ?_, fun i => ?_, fun i z _ => ?_⟩
  · rw [ae_dirac_eq]; exact hp i
  · rw [pi_dirac']; exact integrable_dirac (by simp)
  · rw [pi_dirac', integral_dirac, integral_dirac]; exact hn i z

end Bridge

/-! # Part 4: uniqueness from a dominating common markup

Profit of the form `N_i(p_i) / (1 + H_i(p_i) + sum of the rivals' H_k(p_k))`, where moving to a
common markup with the same `H_i` does not lower `N_i`. Plain and nested logit are instances. -/

section Aggregative

variable {I : Type*} [Fintype I] [DecidableEq I] {J : I → Type*} [∀ i, Fintype (J i)]
  [∀ i, Nonempty (J i)]

/-- What is used about `N`, `H`: `T i` is the value of `H i` at cost. -/
structure Aggregative (N H : ∀ i, (J i → ℝ) → ℝ) (c : ∀ i, J i → ℝ) (a T : I → ℝ) : Prop where
  a_pos : ∀ i, 0 < a i
  T_pos : ∀ i, 0 < T i
  N_cont : ∀ i, Continuous (N i)
  H_cont : ∀ i, Continuous (H i)
  H_pos : ∀ i y, 0 < H i y
  H_q : ∀ i x, H i (q c a i x) = T i * Real.exp (-x)
  N_q : ∀ i x, N i (q c a i x) = x / a i * H i (q c a i x)
  /-- the common markup with the same `H` earns at least as much, strictly unless already there -/
  dom : ∀ i y, N i y ≤ Real.log (T i / H i y) / a i * H i y ∧
    (N i y = Real.log (T i / H i y) / a i * H i y → y = q c a i (Real.log (T i / H i y)))

/-- The profit functions. -/
noncomputable def aprofit (N H : ∀ i, (J i → ℝ) → ℝ) (i : I) (p : Profile J) : ℝ :=
  N i (p i) / (1 + ∑ k, H k (p k))

noncomputable def Ro (H : ∀ i, (J i → ℝ) → ℝ) (i : I) (p : Profile J) : ℝ :=
  ∑ k ∈ univ.erase i, H k (p k)

/- The reduced game is the logit game of Part 2 with one product per firm, of quality `log T_i`
and zero cost. -/
noncomputable def v0 (T : I → ℝ) : ∀ _ : I, Unit → ℝ := fun i _ => Real.log (T i)
def c0 : ∀ _ : I, Unit → ℝ := fun _ _ => 0

/-- The equilibrium prices. -/
noncomputable def astar (c : ∀ i, J i → ℝ) (a T : I → ℝ) : Profile J :=
  fun i => q c a i (xstar (v0 T) c0 a i)

variable {N H : ∀ i, (J i → ℝ) → ℝ} {c : ∀ i, J i → ℝ} {a T : I → ℝ}

lemma T_v0 (h : Aggregative N H c a T) (i : I) : Q012.T (v0 T) c0 a i = T i := by
  simp [Q012.T, v0, c0, Real.exp_log (h.T_pos i)]

lemma Ro_nonneg (h : Aggregative N H c a T) (i : I) (p : Profile J) : 0 ≤ Ro H i p :=
  sum_nonneg fun _ _ => (h.H_pos _ _).le

lemma aprofit_update (i : I) (p : Profile J) (y : J i → ℝ) :
    aprofit N H i (Function.update p i y) = N i y / (1 + H i y + Ro H i p) := by
  have h : ∑ k, H k (Function.update p i y k) = H i y + Ro H i p := by
    rw [← add_sum_erase univ (fun k => H k (Function.update p i y k)) (mem_univ i)]
    refine congrArg₂ (· + ·) (by rw [Function.update_self]) (sum_congr rfl fun k hk => ?_)
    rw [Function.update_of_ne (ne_of_mem_erase hk)]
  show N i (Function.update p i y i) / (1 + ∑ k, H k (Function.update p i y k)) = _
  rw [h, Function.update_self, add_assoc]

lemma aprofit_self (i : I) (p : Profile J) :
    aprofit N H i p = N i (p i) / (1 + H i (p i) + Ro H i p) := by
  have h := aprofit_update (N := N) (H := H) i p (p i)
  rwa [Function.update_eq_self] at h

lemma N_cost (h : Aggregative N H c a T) (i : I) : N i (c i) = 0 := by
  have h0 : q c a i 0 = c i := by funext j; simp [q]
  have := h.N_q i 0
  rwa [h0, zero_div, zero_mul] at this

lemma aregular (h : Aggregative N H c a T) : Regular (aprofit N H) c := by
  have hden : ∀ i (y : J i → ℝ) (p : Profile J), 1 ≤ 1 + H i y + Ro H i p := fun i y p => by
    linarith [h.H_pos i y, Ro_nonneg h i p]
  refine ⟨fun i => ?_, fun i => ⟨T i / a i, fun p => ?_⟩, fun i C => ?_, fun i p => ?_⟩
  · refine (((h.N_cont i).comp (continuous_apply i)).measurable).div ?_
    exact (continuous_const.add (continuous_finsetSum _ fun k _ =>
      (h.H_cont k).comp (continuous_apply k))).measurable
  · rw [aprofit_self, div_le_iff₀ (by linarith [hden i (p i) p])]
    have hH := h.H_pos i (p i)
    have h1 : N i (p i) ≤ T i / a i := by
      refine (h.dom i (p i)).1.trans ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (h.a_pos i).le
      have h2 := Real.log_le_sub_one_of_pos (div_pos (h.T_pos i) hH)
      have h3 := mul_le_mul_of_nonneg_right h2 hH.le
      rw [sub_mul, div_mul_cancel₀ _ hH.ne', one_mul] at h3
      linarith
    exact h1.trans (le_mul_of_one_le_right (div_nonneg (h.T_pos i).le (h.a_pos i).le)
      (hden i (p i) p))
  · have hK : IsCompact (Set.univ.pi fun _ : J i => Set.Icc (-C) C) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨B, hB0⟩ := hK.exists_bound_of_continuousOn (h.N_cont i).continuousOn
    refine ⟨max B 0, fun p y hy => ?_⟩
    rw [aprofit_update, abs_div,
      abs_of_nonneg (show 0 ≤ 1 + H i y + Ro H i p by linarith [hden i y p])]
    refine (div_le_self (abs_nonneg _) (hden i y p)).trans (le_trans ?_ (le_max_left _ _))
    exact hB0 y fun j _ => abs_le.1 (hy j)
  · rw [aprofit_update, N_cost h, zero_div]

lemma ano_gain (h : Aggregative N H c a T) {S : Set ℝ} (hS : ∀ i j, c i j ∈ S)
    {μ : Measure (Profile J)} (hce : IsCEqOf (aprofit N H) S μ) (i : I)
    (φ : (J i → ℝ) → (J i → ℝ)) (hφ : Measurable φ) (hφS : ∀ y j, φ y j ∈ S)
    (hgain : ∀ᵐ p ∂μ, aprofit N H i p ≤ aprofit N H i (Function.update p i (φ (p i)))) :
    ∀ᵐ p ∂μ, aprofit N H i (Function.update p i (φ (p i))) = aprofit N H i p := by
  obtain ⟨hprob, _, hint, hdev⟩ := hce
  have hr := aregular h
  obtain ⟨M, hM⟩ := hr.above i
  set ψ : ℕ → (J i → ℝ) → (J i → ℝ) := fun n y => if ∀ j, |φ y j| ≤ (n : ℝ) then φ y else c i
    with hψ
  have hψm : ∀ n, Measurable (ψ n) := fun n => by
    refine Measurable.ite ?_ hφ measurable_const
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le
      (continuous_abs.measurable.comp ((measurable_pi_apply j).comp hφ)) measurable_const
  have hψC : ∀ n : ℕ, ∃ C, ∀ y j, |ψ n y j| ≤ C := fun n => by
    refine ⟨n + ∑ j, |c i j|, fun y j => ?_⟩
    have hs : 0 ≤ ∑ j, |c i j| := sum_nonneg fun _ _ => abs_nonneg _
    have h1 : |c i j| ≤ ∑ j, |c i j| :=
      single_le_sum (f := fun j => |c i j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    simp only [hψ]
    split_ifs with hh
    · linarith [hh j]
    · linarith [Nat.cast_nonneg (α := ℝ) n]
  have hψS : ∀ n y j, ψ n y j ∈ S := fun n y j => by
    simp only [hψ]; split_ifs
    exacts [hφS y j, hS i j]
  set F : ℕ → Profile J → ℝ := fun n p => aprofit N H i (Function.update p i (ψ n (p i))) with hF
  set G : Profile J → ℝ := fun p => aprofit N H i (Function.update p i (φ (p i))) with hG
  set bd : Profile J → ℝ := fun p => |aprofit N H i p| + |M| with hbd
  have hbdint : Integrable bd μ := (hint i).abs.add (integrable_const _)
  have hm : ∀ χ : (J i → ℝ) → (J i → ℝ), Measurable χ →
      AEStronglyMeasurable (fun p => aprofit N H i (Function.update p i (χ (p i)))) μ :=
    fun χ hχ => ((hr.meas i).comp (measurable_update_dev i hχ)).aestronglyMeasurable
  have hFG : ∀ᵐ p ∂μ, ∀ n, ‖F n p‖ ≤ bd p := by
    filter_upwards [hgain] with p hp n
    have up : F n p ≤ M := hM _
    have lo : -|aprofit N H i p| ≤ F n p := by
      simp only [hF, hψ]
      split_ifs
      · exact (neg_abs_le _).trans hp
      · rw [hr.atCost]
        exact neg_nonpos.2 (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    simp only [hbd]
    constructor
    · linarith [abs_nonneg M]
    · linarith [abs_nonneg (aprofit N H i p), le_abs_self M]
  have hlim : ∀ p, Tendsto (fun n => F n p) atTop (𝓝 (G p)) := fun p => by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n0, hn0⟩ := exists_nat_ge (∑ j, |φ (p i) j|)
    filter_upwards [eventually_ge_atTop n0] with n hn
    have : ∀ j, |φ (p i) j| ≤ (n : ℝ) := fun j =>
      (single_le_sum (f := fun j => |φ (p i) j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
        (hn0.trans (Nat.cast_le.2 hn))
    simp only [hF, hG, hψ, if_pos this]
  have htend : Tendsto (fun n => ∫ p, F n p ∂μ) atTop (𝓝 (∫ p, G p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence bd (fun n => hm _ (hψm n)) hbdint
      (fun n => ?_) (Eventually.of_forall hlim)
    filter_upwards [hFG] with p hp using hp n
  have hle : ∫ p, G p ∂μ ≤ ∫ p, aprofit N H i p ∂μ :=
    le_of_tendsto' htend fun n => hdev i (ψ n) (hψm n) (hψC n) (hψS n)
  have hGint : Integrable G μ := by
    refine hbdint.mono' (hm φ hφ) ?_
    filter_upwards [hFG] with p hp
    exact le_of_tendsto' (hlim p).norm hp
  have hnn : 0 ≤ᵐ[μ] fun p => G p - aprofit N H i p := by
    filter_upwards [hgain] with p hp using sub_nonneg.2 hp
  have hint0 : ∫ p, (G p - aprofit N H i p) ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hnn)
    rw [integral_sub hGint (hint i)]
    linarith
  have := (integral_eq_zero_iff_of_nonneg_ae hnn (hGint.sub (hint i))).1 hint0
  filter_upwards [this] with p hp
  exact sub_eq_zero.1 hp

/-- In a correlated equilibrium every recommendation has a common markup. -/
lemma ace_common (h : Aggregative N H c a T) {S : Set ℝ} (hS : ∀ i j, Set.Ici (c i j) ⊆ S)
    {μ : Measure (Profile J)} (hce : IsCEqOf (aprofit N H) S μ) (i : I) :
    ∀ᵐ p ∂μ, ∃ x, p i = q c a i x := by
  have hai := h.a_pos i
  set ms : (J i → ℝ) → ℝ := fun y => Real.log (T i / H i y) with hms
  set φ : (J i → ℝ) → (J i → ℝ) := fun y => q c a i (max 0 (ms y)) with hφ
  have hmsm : Measurable ms :=
    Real.measurable_log.comp (measurable_const.div (h.H_cont i).measurable)
  have hφm : Measurable φ := (measurable_q c a i).comp (measurable_const.max hmsm)
  have hφS : ∀ y j, φ y j ∈ S := fun y j => hS i j (by
    have := div_nonneg (le_max_left 0 (ms y)) hai.le
    simp only [hφ, q, Set.mem_Ici]; linarith)
  have key : ∀ p : Profile J, aprofit N H i p ≤ aprofit N H i (Function.update p i (φ (p i))) ∧
      (aprofit N H i (Function.update p i (φ (p i))) = aprofit N H i p →
        ∃ x, p i = q c a i x) := by
    intro p
    set y := p i with hy
    set x := ms y with hx
    have hHy := h.H_pos i y
    have hD : 0 < 1 + H i y + Ro H i p := by linarith [Ro_nonneg h i p]
    have hHq : H i (q c a i x) = H i y := by
      rw [h.H_q, hx, hms]
      simp only
      rw [Real.exp_neg, Real.exp_log (div_pos (h.T_pos i) hHy)]
      field_simp [(h.T_pos i).ne', hHy.ne']
    have hmid : aprofit N H i (Function.update p i (q c a i x))
        = x / a i * H i y / (1 + H i y + Ro H i p) := by
      rw [aprofit_update, h.N_q, hHq]
    have hle : aprofit N H i p ≤ aprofit N H i (Function.update p i (q c a i x)) := by
      rw [hmid, aprofit_self i p, ← hy]
      exact div_le_div_of_nonneg_right (h.dom i y).1 hD.le
    have hge : aprofit N H i (Function.update p i (q c a i x))
        ≤ aprofit N H i (Function.update p i (φ y)) := by
      rcases le_total 0 x with h0 | h0
      · simp only [hφ, ← hx, max_eq_right h0, le_refl]
      · have hz : aprofit N H i (Function.update p i (φ y)) = 0 := by
          simp only [hφ, ← hx, max_eq_left h0]
          rw [aprofit_update, h.N_q]; simp
        rw [hz, hmid]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg h0 hai.le) hHy.le) hD.le
    refine ⟨hle.trans hge, fun heq => ?_⟩
    have h1 : aprofit N H i (Function.update p i (q c a i x)) = aprofit N H i p :=
      le_antisymm (hge.trans heq.le) hle
    rw [hmid, aprofit_self i p, ← hy, div_left_inj' hD.ne'] at h1
    exact ⟨_, (h.dom i y).2 h1.symm⟩
  have := ano_gain h (fun i j => hS i j Set.self_mem_Ici) hce i φ hφm hφS
    (Eventually.of_forall fun p => (key p).1)
  filter_upwards [this] with p hp using (key p).2 hp

lemma aprofit_q (h : Aggregative N H c a T) (i : I) (p : Profile J) (x : ℝ) :
    aprofit N H i (Function.update p i (q c a i x))
      = hB (T i / (1 + Ro H i p)) x / a i := by
  have h1 : (0 : ℝ) < 1 + Ro H i p := by linarith [Ro_nonneg h i p]
  have h2 := h.T_pos i
  have h3 := Real.exp_pos x
  rw [aprofit_update, h.N_q, h.H_q, hB, Real.exp_neg]
  have h4 : Real.exp x * (1 + Ro H i p) + T i ≠ 0 := by positivity
  have h5 : 1 + T i * (Real.exp x)⁻¹ + Ro H i p
      = (Real.exp x * (1 + Ro H i p) + T i) / Real.exp x := by
    field_simp; ring
  have h6 : Real.exp x + T i / (1 + Ro H i p)
      = (Real.exp x * (1 + Ro H i p) + T i) / (1 + Ro H i p) := by
    field_simp
  rw [h5, h6]
  field_simp [(h.a_pos i).ne', h1.ne', h3.ne', h4]

lemma anash (h : Aggregative N H c a T) (i : I) (y : J i → ℝ) :
    aprofit N H i (Function.update (astar c a T) i y) ≤ aprofit N H i (astar c a T) := by
  set p := astar c a T with hp
  have hai := h.a_pos i
  have hR : T i / (1 + Ro H i p) = Bof (v0 T) c0 a i (xstar (v0 T) c0 a) := by
    unfold Bof Ro
    rw [T_v0 h]
    congr 2
    refine sum_congr rfl fun k _ => ?_
    rw [T_v0 h]
    exact h.H_q k _
  set x := Real.log (T i / H i y) with hx
  have h1 : aprofit N H i (Function.update p i y)
      ≤ aprofit N H i (Function.update p i (q c a i x)) := by
    have hHy := h.H_pos i y
    have hHq : H i (q c a i x) = H i y := by
      rw [h.H_q, hx, Real.exp_neg, Real.exp_log (div_pos (h.T_pos i) hHy)]
      field_simp [(h.T_pos i).ne', hHy.ne']
    rw [aprofit_update, aprofit_update, h.N_q, hHq]
    refine div_le_div_of_nonneg_right (h.dom i y).1 ?_
    linarith [Ro_nonneg h i p]
  refine h1.trans ?_
  have h2 : p = Function.update p i (q c a i (xstar (v0 T) c0 a i)) :=
    (Function.update_eq_self i p).symm
  conv_rhs => rw [h2]
  rw [aprofit_q h, aprofit_q h, hR]
  refine div_le_div_of_nonneg_right ?_ hai.le
  have : xstar (v0 T) c0 a i = beta (Bof (v0 T) c0 a i (xstar (v0 T) c0 a)) :=
    (xstar_spec (v0 T) c0 a).1 i
  rw [this]
  exact hB_max (Bof_pos (v0 T) c0 a i _) _

lemma astar_mem (h : Aggregative N H c a T) {S : Set ℝ} (hS : ∀ i j, Set.Ici (c i j) ⊆ S)
    (i : I) (j : J i) : astar c a T i j ∈ S := hS i j (by
  simp only [astar, q, Set.mem_Ici]
  have h0 : 0 ≤ xstar (v0 T) c0 a i / a i :=
    div_nonneg (by linarith [xstar_gt_one (v0 T) c0 a i]) (h.a_pos i).le
  linarith)

lemma ace_dirac (h : Aggregative N H c a T) {S : Set ℝ} (hS : ∀ i j, Set.Ici (c i j) ⊆ S) :
    IsCEqOf (aprofit N H) S (Measure.dirac (astar c a T)) := by
  refine ⟨inferInstance, ?_, fun i => integrable_dirac (by simp), fun i φ _ _ _ => ?_⟩
  · rw [ae_dirac_eq]
    exact astar_mem h hS
  · rw [integral_dirac, integral_dirac]
    exact anash h i _

lemma ace_unique (h : Aggregative N H c a T) {S : Set ℝ} (hS : ∀ i j, Set.Ici (c i j) ⊆ S)
    {μ : Measure (Profile J)} (hce : IsCEqOf (aprofit N H) S μ) :
    μ = Measure.dirac (astar c a T) := by
  have hprob : IsProbabilityMeasure μ := hce.1
  set j0 : ∀ i, J i := fun i => Classical.arbitrary (J i) with hj0
  set X : Profile J → I → ℝ := fun p i => a i * (p i (j0 i) - c i (j0 i)) with hX
  have hcommon : ∀ᵐ p ∂μ, ∀ i, p i = q c a i (X p i) := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [ace_common h hS hce i] with p hp
    obtain ⟨x, hx⟩ := hp
    have : X p i = x := by
      simp only [hX, hx, q]
      field_simp [(h.a_pos i).ne']
      ring
    rw [this]; exact hx
  have hB' : ∀ᵐ p ∂μ, ∀ i, T i / (1 + Ro H i p) = Bof (v0 T) c0 a i (X p) := by
    filter_upwards [hcommon] with p hp i
    unfold Bof Ro
    rw [T_v0 h]
    congr 2
    refine sum_congr rfl fun k _ => ?_
    rw [T_v0 h]
    conv_lhs => rw [hp k]
    exact h.H_q k _
  have step : ∀ (i : I) (L U : ℝ), 0 ≤ L →
      (∀ᵐ p ∂μ, L ≤ beta (Bof (v0 T) c0 a i (X p)) ∧ beta (Bof (v0 T) c0 a i (X p)) ≤ U) →
      ∀ᵐ p ∂μ, L ≤ X p i ∧ X p i ≤ U := by
    intro i L U hL0 hbr
    have hai := h.a_pos i
    set φ : (J i → ℝ) → (J i → ℝ) :=
      fun y => q c a i (max L (min U (a i * (y (j0 i) - c i (j0 i))))) with hφ
    have hφm : Measurable φ := (measurable_q c a i).comp (by fun_prop)
    have hφS : ∀ y j, φ y j ∈ S := fun y j => hS i j (by
      have h0 : 0 ≤ max L (min U (a i * (y (j0 i) - c i (j0 i)))) / a i :=
        div_nonneg (hL0.trans (le_max_left _ _)) hai.le
      simp only [hφ, q, Set.mem_Ici]; linarith)
    have key : ∀ᵐ p ∂μ, aprofit N H i p ≤ aprofit N H i (Function.update p i (φ (p i))) ∧
        (aprofit N H i (Function.update p i (φ (p i))) = aprofit N H i p →
          L ≤ X p i ∧ X p i ≤ U) := by
      filter_upwards [hcommon, hB', hbr] with p hp hB1 hbrp
      have h1 : aprofit N H i p = hB (Bof (v0 T) c0 a i (X p)) (X p i) / a i := by
        have : p = Function.update p i (q c a i (X p i)) := by
          rw [← hp i, Function.update_eq_self]
        conv_lhs => rw [this]
        rw [aprofit_q h, hB1 i]
      have h2 : aprofit N H i (Function.update p i (φ (p i)))
          = hB (Bof (v0 T) c0 a i (X p)) (max L (min U (X p i))) / a i := by
        rw [hφ]
        rw [aprofit_q h, hB1 i]
      have cg := clamp_gain (x := X p i) (Bof_pos (v0 T) c0 a i (X p)) hbrp.1 hbrp.2
      rw [h1, h2]
      refine ⟨div_le_div_of_nonneg_right cg.1 hai.le, fun heq => cg.2 ?_⟩
      exact (div_left_inj' hai.ne').1 heq
    have := ano_gain h (fun i j => hS i j Set.self_mem_Ici) hce i φ hφm hφS
      (key.mono fun p hp => hp.1)
    filter_upwards [this, key] with p hp hk using hk.2 hp
  have box : ∀ n, ∀ᵐ p ∂μ, ∀ i,
      lo (v0 T) c0 a n i ≤ X p i ∧ X p i ≤ hi (v0 T) c0 a n i := by
    intro n
    induction n with
    | zero =>
      refine ae_all_iff.2 fun i => ?_
      refine step i 1 (beta (Q012.T (v0 T) c0 a i)) zero_le_one ?_
      exact Eventually.of_forall fun p => Phi_bounds (v0 T) c0 a (X p) i
    | succ n ih =>
      refine ae_all_iff.2 fun i => ?_
      have lo0 : ∀ k, 1 ≤ lo (v0 T) c0 a (n + 1) k := fun k => by
        rw [lo_succ]; exact (Phi_bounds (v0 T) c0 a _ k).1
      refine step i _ _ (zero_le_one.trans (lo0 i)) ?_
      filter_upwards [ih] with p hp
      rw [lo_succ, hi_succ]
      exact ⟨Phi_mono (v0 T) c0 a (fun k => (hp k).1) i,
        Phi_mono (v0 T) c0 a (fun k => (hp k).2) i⟩
  have hpoint : ∀ᵐ p ∂μ, p = astar c a T := by
    filter_upwards [ae_all_iff.2 box, hcommon] with p hp hc
    funext i
    have hx : X p i = xstar (v0 T) c0 a i :=
      le_antisymm
        (ge_of_tendsto' ((xstar_spec (v0 T) c0 a).2.2 i) fun n => (hp n i).2)
        (le_of_tendsto' ((xstar_spec (v0 T) c0 a).2.1 i) fun n => (hp n i).1)
    rw [hc i, hx]
    rfl
  calc μ = μ.map id := Measure.map_id.symm
    _ = μ.map (fun _ => astar c a T) := Measure.map_congr hpoint
    _ = Measure.dirac (astar c a T) := by rw [Measure.map_const, measure_univ, one_smul]

/-- All conclusions for an aggregative game. -/
theorem aggregative_CE (h : Aggregative N H c a T) {S : Set ℝ} (hS : ∀ i j, Set.Ici (c i j) ⊆ S)
    (μ : Measure (Profile J)) : IsCEqOf (aprofit N H) S μ ↔ μ = Measure.dirac (astar c a T) :=
  ⟨ace_unique h hS, fun e => e ▸ ace_dirac h hS⟩

/-- The paper's best reply laws: exactly the point mass. -/
theorem aggregative_bestReply (h : Aggregative N H c a T) {S : Set ℝ}
    (hS : ∀ i j, Set.Ici (c i j) ⊆ S) (μ : Measure (Profile J)) [IsProbabilityMeasure μ] :
    IsBestReplyLaw (aprofit N H) S μ ↔ μ = Measure.dirac (astar c a T) := by
  constructor
  · intro hb
    exact ace_unique h hS
      (bestReply_isCEq (aregular h) (fun i j => hS i j Set.self_mem_Ici) μ hb)
  · intro e
    have hne : IsMixedNE (aprofit N H) S (fun i => Measure.dirac (astar c a T i)) :=
      dirac_mixedNE _ (astar_mem h hS) (anash h)
    have := mixedNE_bestReply (aregular h) _ hne
    simp only [pi_dirac'] at this
    subst e
    exact this

/-- Mixed Nash equilibria: exactly the pure one. -/
theorem aggregative_mixedNE (h : Aggregative N H c a T) {S : Set ℝ}
    (hS : ∀ i j, Set.Ici (c i j) ⊆ S) (ν : ∀ i, Measure (J i → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] :
    IsMixedNE (aprofit N H) S ν ↔ ∀ i, ν i = Measure.dirac (astar c a T i) := by
  constructor
  · intro hn i
    have hb := mixedNE_bestReply (aregular h) ν hn
    have := (aggregative_bestReply h hS _).1 hb
    have h1 := (measurePreserving_eval ν i).map_eq
    rw [this, Measure.map_dirac' (measurable_pi_apply i)] at h1
    exact h1.symm
  · intro e
    have : ν = fun i => Measure.dirac (astar c a T i) := funext e
    subst this
    exact dirac_mixedNE _ (astar_mem h hS) (anash h)

end Aggregative

/-! # Part 5: nested logit with whole nests owned by one firm, and plain logit -/

section Nested

variable {I : Type*} [Fintype I] [DecidableEq I] {G : I → Type*} [∀ i, Fintype (G i)]
  [∀ i, Nonempty (G i)] {K : ∀ i, G i → Type*} [∀ i g, Fintype (K i g)] [∀ i g, Nonempty (K i g)]

/- Firm `i` owns the nests `G i`; nest `g` holds the products `K i g`. A product of firm `i` is a
pair `⟨g, k⟩`. `σ i g` is the nest parameter. -/
variable (v c : ∀ i, (Σ g, K i g) → ℝ) (a : I → ℝ) (σ : ∀ i, G i → ℝ)

/-- `e_j = exp((v_j - a_i p_j) / sigma_g)`. -/
noncomputable def ne (i : I) (y : (Σ g, K i g) → ℝ) (g : G i) (k : K i g) : ℝ :=
  Real.exp ((v i ⟨g, k⟩ - a i * y ⟨g, k⟩) / σ i g)

/-- `D_g`, the sum of `e` over the nest. -/
noncomputable def nD (i : I) (y : (Σ g, K i g) → ℝ) (g : G i) : ℝ := ∑ k, ne v a σ i y g k

/-- `H_i = sum over own nests of D_g ^ sigma_g`. -/
noncomputable def nH (i : I) (y : (Σ g, K i g) → ℝ) : ℝ := ∑ g, nD v a σ i y g ^ σ i g

/-- Share of product `⟨g, k⟩` of firm `i`: `(e_j / D_g) D_g^sigma_g / (1 + sum_h D_h^sigma_h)`. -/
noncomputable def nshare (i : I) (p : Profile (fun i => Σ g, K i g)) (g : G i) (k : K i g) : ℝ :=
  ne v a σ i (p i) g k / nD v a σ i (p i) g * nD v a σ i (p i) g ^ σ i g /
    (1 + ∑ h, nH v a σ h (p h))

/-- Nested logit profit: markup times share, summed over the firm's products. -/
noncomputable def nprofit (i : I) (p : Profile (fun i => Σ g, K i g)) : ℝ :=
  ∑ g, ∑ k, (p i ⟨g, k⟩ - c i ⟨g, k⟩) * nshare v a σ i p g k

/-- The numerator of profit. -/
noncomputable def nN (i : I) (y : (Σ g, K i g) → ℝ) : ℝ :=
  ∑ g, nD v a σ i y g ^ (σ i g - 1) * ∑ k, (y ⟨g, k⟩ - c i ⟨g, k⟩) * ne v a σ i y g k

/-- `W_g`, the value of `D_g` at cost. -/
noncomputable def nW (i : I) (g : G i) : ℝ :=
  ∑ k : K i g, Real.exp (v i ⟨g, k⟩ / σ i g - a i / σ i g * c i ⟨g, k⟩)

/-- `T_i`, the value of `H_i` at cost. -/
noncomputable def nT (i : I) : ℝ := ∑ g, nW v c a σ i g ^ σ i g

instance (i : I) : Nonempty (Σ g, K i g) :=
  ⟨⟨Classical.arbitrary (G i), Classical.arbitrary _⟩⟩

/-- The equilibrium prices of the nested logit game. -/
noncomputable def npstar : Profile (fun i => Σ g, K i g) := astar c a (nT v c a σ)

lemma nD_pos (i : I) (y : (Σ g, K i g) → ℝ) (g : G i) : 0 < nD v a σ i y g :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

lemma nW_pos (i : I) (g : G i) : 0 < nW v c a σ i g :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

lemma nprofit_eq : nprofit v c a σ = aprofit (nN v c a σ) (nH v a σ) := by
  funext i p
  unfold nprofit aprofit nN nshare
  rw [sum_div]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [Real.rpow_sub_one (nD_pos v a σ i (p i) g).ne']
  ring

lemma nD_q (ha : ∀ i, 0 < a i) (hσ : ∀ i g, 0 < σ i g) (i : I) (x : ℝ) (g : G i) :
    nD v a σ i (q c a i x) g = nW v c a σ i g * Real.exp (-x / σ i g) := by
  unfold nD nW
  rw [sum_mul]
  refine sum_congr rfl fun k _ => ?_
  unfold ne q
  rw [← Real.exp_add]
  congr 1
  field_simp [(ha i).ne', (hσ i g).ne']
  ring

lemma nD_rpow_q (ha : ∀ i, 0 < a i) (hσ : ∀ i g, 0 < σ i g) (i : I) (x : ℝ) (g : G i) :
    nD v a σ i (q c a i x) g ^ σ i g = nW v c a σ i g ^ σ i g * Real.exp (-x) := by
  rw [nD_q v c a σ ha hσ, Real.mul_rpow (nW_pos v c a σ i g).le (Real.exp_pos _).le,
    ← Real.exp_mul, div_mul_cancel₀ _ (hσ i g).ne']

/-- Gibbs twice: first inside each nest at unchanged `D_g`, then across nests at unchanged `H`. -/
lemma ndom (ha : ∀ i, 0 < a i) (hσ : ∀ i g, 0 < σ i g) (i : I) (y : (Σ g, K i g) → ℝ) :
    nN v c a σ i y ≤ Real.log (nT v c a σ i / nH v a σ i y) / a i * nH v a σ i y ∧
    (nN v c a σ i y = Real.log (nT v c a σ i / nH v a σ i y) / a i * nH v a σ i y →
      y = q c a i (Real.log (nT v c a σ i / nH v a σ i y))) := by
  classical
  have hai := ha i
  /- inside the nests: a logit "firm" per nest, with price coefficient `a_i / sigma_g` -/
  set v1 : ∀ g : G i, K i g → ℝ := fun g k => v i ⟨g, k⟩ / σ i g with hv1
  set c1 : ∀ g : G i, K i g → ℝ := fun g k => c i ⟨g, k⟩ with hc1
  set a1 : G i → ℝ := fun g => a i / σ i g with ha1
  have a1pos : ∀ g, 0 < a1 g := fun g => div_pos hai (hσ i g)
  set y1 : ∀ g : G i, K i g → ℝ := fun g k => y ⟨g, k⟩ with hy1
  set z : G i → ℝ := fun g => mstar v1 c1 a1 g (y1 g) with hz
  have he : ∀ g k, e v1 a1 g (y1 g) k = ne v a σ i y g k := fun g k => by
    unfold e ne
    congr 1
    simp only [hv1, ha1, hy1]
    ring
  have hE : ∀ g, E v1 a1 g (y1 g) = nD v a σ i y g := fun g => sum_congr rfl fun k _ => he g k
  have hN1 : ∀ g, Q012.N v1 c1 a1 g (y1 g)
      = ∑ k, (y ⟨g, k⟩ - c i ⟨g, k⟩) * ne v a σ i y g k := fun g =>
    sum_congr rfl fun k _ => by rw [he g k]
  have hinner := fun g => gibbs v1 c1 a1 a1pos g (y1 g)
  set H : G i → ℝ := fun g => nD v a σ i y g ^ σ i g with hH
  have hpow : ∀ g, 0 < nD v a σ i y g ^ (σ i g - 1) := fun g =>
    Real.rpow_pos_of_pos (nD_pos v a σ i y g) _
  have hsplit : ∀ g, nD v a σ i y g ^ (σ i g - 1) * (z g * nD v a σ i y g) = z g * H g := by
    intro g
    simp only [hH]
    rw [Real.rpow_sub_one (nD_pos v a σ i y g).ne']
    field_simp [(nD_pos v a σ i y g).ne']
  have hterm : ∀ g, nD v a σ i y g ^ (σ i g - 1)
      * ∑ k, (y ⟨g, k⟩ - c i ⟨g, k⟩) * ne v a σ i y g k ≤ z g * H g := by
    intro g
    rw [← hsplit g, ← hN1, ← hE]
    exact mul_le_mul_of_nonneg_left (hinner g).1 (by rw [hE]; exact (hpow g).le)
  have hsum1 : nN v c a σ i y ≤ ∑ g, z g * H g := sum_le_sum fun g _ => hterm g
  /- across the nests: one logit firm per real firm, its "products" are the nests -/
  set v2 : ∀ i' : I, G i' → ℝ := fun i' g => σ i' g * Real.log (nW v c a σ i' g) with hv2
  set c2 : ∀ i' : I, G i' → ℝ := fun _ _ => 0 with hc2
  have he2 : ∀ g, e v2 a i z g = H g := by
    intro g
    have hW := nW_pos v c a σ i g
    have hD := nD_pos v a σ i y g
    have hW1 : Q012.T v1 c1 a1 g = nW v c a σ i g := rfl
    have hz1 : a i * z g = σ i g * (Real.log (nW v c a σ i g) - Real.log (nD v a σ i y g)) := by
      simp only [hz]
      unfold mstar
      rw [hW1, hE, Real.log_div hW.ne' hD.ne']
      simp only [ha1]
      field_simp [hai.ne', (hσ i g).ne']
    simp only [e, hv2, hH]
    rw [hz1, Real.rpow_def_of_pos hD]
    congr 1
    ring
  have hE2 : E v2 a i z = nH v a σ i y := sum_congr rfl fun g _ => he2 g
  have hN2 : Q012.N v2 c2 a i z = ∑ g, z g * H g :=
    sum_congr rfl fun g _ => by rw [he2 g]; simp [hc2]
  have hT2 : Q012.T v2 c2 a i = nT v c a σ i := by
    refine sum_congr rfl fun g _ => ?_
    simp only [hv2, hc2, mul_zero, sub_zero]
    rw [Real.rpow_def_of_pos (nW_pos v c a σ i g), mul_comm]
  have houter := gibbs v2 c2 a ha i z
  have hm2 : mstar v2 c2 a i z = Real.log (nT v c a σ i / nH v a σ i y) / a i := by
    unfold mstar
    rw [hT2, hE2]
  rw [hN2, hE2, hm2] at houter
  refine ⟨hsum1.trans houter.1, fun heq => ?_⟩
  set x := Real.log (nT v c a σ i / nH v a σ i y) with hx
  have h2 : ∑ g, z g * H g = x / a i * nH v a σ i y :=
    le_antisymm houter.1 (heq ▸ hsum1)
  have h1 : nN v c a σ i y = ∑ g, z g * H g := heq.trans h2.symm
  have hzx : ∀ g, z g = x / a i := by
    intro g
    have := congrFun (houter.2 h2) g
    rw [this]
    simp only [q, hc2, zero_add]
    field_simp [hai.ne']
  have heach := (sum_eq_sum_iff_of_le fun g (_ : g ∈ univ) => hterm g).1 h1
  funext ⟨g, k⟩
  have h3 := heach g (mem_univ g)
  rw [← hsplit g, ← hN1, ← hE] at h3
  have h4 := mul_left_cancel₀ (by rw [hE]; exact (hpow g).ne') h3
  have h5 := congrFun ((hinner g).2 h4) k
  have h6 : y1 g k = c1 g k + z g := by
    rw [h5]
    simp only [q]
    have : mstar v1 c1 a1 g (y1 g) = z g := rfl
    rw [this]
    field_simp [(a1pos g).ne']
  simp only [hy1, hc1] at h6
  rw [h6, hzx g]
  rfl

lemma nagg (ha : ∀ i, 0 < a i) (hσ : ∀ i g, 0 < σ i g) :
    Aggregative (nN v c a σ) (nH v a σ) c a (nT v c a σ) := by
  have hDc : ∀ i g, Continuous fun y => nD v a σ i y g := fun i g => by
    unfold nD
    exact continuous_finsetSum _ fun k _ => by unfold ne; fun_prop
  refine ⟨ha, fun i => ?_, fun i => ?_, fun i => ?_, fun i y => ?_, fun i x => ?_,
    fun i x => ?_, fun i y => ndom v c a σ ha hσ i y⟩
  · exact sum_pos (fun g _ => Real.rpow_pos_of_pos (nW_pos v c a σ i g) _) univ_nonempty
  · refine continuous_finsetSum _ fun g _ => Continuous.mul ?_ ?_
    · exact (hDc i g).rpow_const fun y => Or.inl (nD_pos v a σ i y g).ne'
    · exact continuous_finsetSum _ fun k _ => by unfold ne; fun_prop
  · exact continuous_finsetSum _ fun g _ => (hDc i g).rpow_const fun _ => Or.inr (hσ i g).le
  · exact sum_pos (fun g _ => Real.rpow_pos_of_pos (nD_pos v a σ i y g) _) univ_nonempty
  · unfold nH nT
    rw [sum_mul]
    exact sum_congr rfl fun g _ => nD_rpow_q v c a σ ha hσ i x g
  · unfold nN nH
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    have hD := nD_pos v a σ i (q c a i x) g
    have h1 : ∑ k, (q c a i x ⟨g, k⟩ - c i ⟨g, k⟩) * ne v a σ i (q c a i x) g k
        = x / a i * nD v a σ i (q c a i x) g := by
      unfold nD
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by simp [q]
    rw [h1, Real.rpow_sub_one hD.ne']
    field_simp [hD.ne']

/-- **Theorem B**, whole-nest nested logit: exactly one correlated equilibrium, the point mass at
`npstar`. Only `0 < sigma_g` is used. -/
theorem nested_theorem_B (ha : ∀ i, 0 < a i) (hσ : ∀ i g, 0 < σ i g ∧ σ i g ≤ 1) {S : Set ℝ}
    (hS : ∀ i j, Set.Ici (c i j) ⊆ S) (μ : Measure (Profile (fun i => Σ g, K i g))) :
    IsCEqOf (nprofit v c a σ) S μ ↔ μ = Measure.dirac (npstar v c a σ) := by
  rw [nprofit_eq]
  exact aggregative_CE (nagg v c a σ ha fun i g => (hσ i g).1) hS μ

theorem nested_theorem_B_real (ha : ∀ i, 0 < a i) (hσ : ∀ i g, 0 < σ i g ∧ σ i g ≤ 1) :
    ∃! μ, IsCEqOf (nprofit v c a σ) Set.univ μ :=
  ⟨_, (nested_theorem_B v c a σ ha hσ (fun _ _ => Set.subset_univ _) _).2 rfl,
    fun _ h => (nested_theorem_B v c a σ ha hσ (fun _ _ => Set.subset_univ _) _).1 h⟩

theorem nested_theorem_B_nonneg (ha : ∀ i, 0 < a i) (hσ : ∀ i g, 0 < σ i g ∧ σ i g ≤ 1)
    (hc : ∀ i j, 0 ≤ c i j) : ∃! μ, IsCEqOf (nprofit v c a σ) (Set.Ici 0) μ :=
  have hS := fun i j => Set.Ici_subset_Ici.2 (hc i j)
  ⟨_, (nested_theorem_B v c a σ ha hσ hS _).2 rfl,
    fun _ h => (nested_theorem_B v c a σ ha hσ hS _).1 h⟩

/-- `npstar` is a pure Nash equilibrium against all price vectors. -/
theorem nested_pstar_nash (ha : ∀ i, 0 < a i) (hσ : ∀ i g, 0 < σ i g) (i : I)
    (y : (Σ g, K i g) → ℝ) :
    nprofit v c a σ i (Function.update (npstar v c a σ) i y)
      ≤ nprofit v c a σ i (npstar v c a σ) := by
  rw [nprofit_eq]
  exact anash (nagg v c a σ ha hσ) i y

/-- The paper's definition (best reply to conditional beliefs), nested logit. -/
theorem nested_bestReply (ha : ∀ i, 0 < a i) (hσ : ∀ i g, 0 < σ i g ∧ σ i g ≤ 1) {S : Set ℝ}
    (hS : ∀ i j, Set.Ici (c i j) ⊆ S) (μ : Measure (Profile (fun i => Σ g, K i g)))
    [IsProbabilityMeasure μ] :
    IsBestReplyLaw (nprofit v c a σ) S μ ↔ μ = Measure.dirac (npstar v c a σ) := by
  rw [nprofit_eq]
  exact aggregative_bestReply (nagg v c a σ ha fun i g => (hσ i g).1) hS μ

/-- Mixed Nash equilibria, nested logit. -/
theorem nested_mixedNE (ha : ∀ i, 0 < a i) (hσ : ∀ i g, 0 < σ i g ∧ σ i g ≤ 1) {S : Set ℝ}
    (hS : ∀ i j, Set.Ici (c i j) ⊆ S) (ν : ∀ i, Measure ((Σ g, K i g) → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] :
    IsMixedNE (nprofit v c a σ) S ν ↔ ∀ i, ν i = Measure.dirac (npstar v c a σ i) := by
  rw [nprofit_eq]
  exact aggregative_mixedNE (nagg v c a σ ha fun i g => (hσ i g).1) hS ν

/-- With all `sigma_g = 1` nested logit profit is the logit profit of Part 2. -/
theorem nprofit_sigma_one : nprofit v c a (fun _ _ => 1) = profit v c a := by
  funext i p
  have hne : ∀ (h : I) (g : G h) (k : K h g),
      ne v a (fun _ _ => 1) h (p h) g k = e v a h (p h) ⟨g, k⟩ := fun h g k => by
    simp [ne, e]
  have hH : ∀ h : I, nH v a (fun _ _ => 1) h (p h) = E v a h (p h) := fun h => by
    unfold nH nD E
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun g _ => by rw [Real.rpow_one]; exact sum_congr rfl fun k _ => hne h g k
  unfold nprofit profit N nshare
  rw [Fintype.sum_sigma, sum_div]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun k _ => ?_
  have hD := nD_pos v a (fun _ _ => 1) i (p i) g
  rw [Real.rpow_one, div_mul_cancel₀ _ hD.ne', hne]
  simp only [hH]
  ring

/-- The logit result is the case `sigma = 1`. -/
theorem logit_from_nested (S : Set ℝ) (μ : Measure (Profile (fun i => Σ g, K i g))) :
    IsCEq v c a S μ ↔ IsCEqOf (nprofit v c a (fun _ _ => 1)) S μ := by
  rw [nprofit_sigma_one]
  rfl

end Nested

/-! ## The bridge for plain logit as stated in Part 2 -/

section LogitBridge

variable {I : Type*} [Fintype I] [DecidableEq I] {J : I → Type*} [∀ i, Fintype (J i)]
  [∀ i, Nonempty (J i)]
variable (v c : ∀ i, J i → ℝ) (a : I → ℝ)

lemma lagg (ha : ∀ i, 0 < a i) : Aggregative (N v c a) (E v a) c a (T v c a) := by
  refine ⟨ha, T_pos v c a, fun i => ?_, fun i => ?_, E_pos v a, E_q v c a ha, N_q v c a ha,
    fun i y => ?_⟩
  · unfold N e; fun_prop
  · unfold E e; fun_prop
  have h := gibbs v c a ha i y
  have hm : a i * mstar v c a i y = Real.log (T v c a i / E v a i y) := by
    unfold mstar; field_simp [(ha i).ne']
  rw [hm] at h
  exact h

lemma aprofit_logit : aprofit (N v c a) (E v a) = profit v c a := rfl

/-- A law whose recommendations are best replies to the conditional beliefs satisfies `IsCEq`. -/
theorem logit_bestReply_isCEq (ha : ∀ i, 0 < a i) {S : Set ℝ} (hc : ∀ i j, c i j ∈ S)
    (μ : Measure (Profile J)) [IsProbabilityMeasure μ]
    (h : IsBestReplyLaw (profit v c a) S μ) : IsCEq v c a S μ :=
  bestReply_isCEq (aprofit_logit v c a ▸ aregular (lagg v c a ha)) hc μ h

/-- So does the product of a mixed Nash equilibrium. -/
theorem logit_mixedNE_isCEq (ha : ∀ i, 0 < a i) {S : Set ℝ} (hc : ∀ i j, c i j ∈ S)
    (ν : ∀ i, Measure (J i → ℝ)) [∀ i, IsProbabilityMeasure (ν i)]
    (h : IsMixedNE (profit v c a) S ν) : IsCEq v c a S (Measure.pi ν) :=
  logit_bestReply_isCEq v c a ha hc _
    (mixedNE_bestReply (aprofit_logit v c a ▸ aregular (lagg v c a ha)) ν h)

/-- Every mixed Nash equilibrium of the logit game is the pure one. -/
theorem logit_mixedNE (ha : ∀ i, 0 < a i) {S : Set ℝ} (hS : ∀ i j, Set.Ici (c i j) ⊆ S)
    (ν : ∀ i, Measure (J i → ℝ)) [∀ i, IsProbabilityMeasure (ν i)] :
    IsMixedNE (profit v c a) S ν ↔ ∀ i, ν i = Measure.dirac (pstar v c a i) := by
  constructor
  · intro hn i
    have := ce_unique v c a ha hS
      (logit_mixedNE_isCEq v c a ha (fun i j => hS i j Set.self_mem_Ici) ν hn)
    have h1 := (measurePreserving_eval ν i).map_eq
    rw [this, Measure.map_dirac' (measurable_pi_apply i)] at h1
    exact h1.symm
  · intro e'
    have : ν = fun i => Measure.dirac (pstar v c a i) := funext e'
    subst this
    refine dirac_mixedNE _ (fun i j => hS i j ?_) (pstar_nash v c a ha)
    simp only [pstar, q, Set.mem_Ici]
    have h0 : 0 ≤ xstar v c a i / a i :=
      div_nonneg (by linarith [xstar_gt_one v c a i]) (ha i).le
    linarith

end LogitBridge

end Q012

#print axioms Q012.statement_S
#print axioms Q012.ne_exists
#print axioms Q012.logit_near
#print axioms Q012.logit_ce_above_every_ne
#print axioms Q012.theorem_B
#print axioms Q012.theorem_B_real
#print axioms Q012.theorem_B_nonneg
#print axioms Q012.pstar_nash
#print axioms Q012.nash_unique
#print axioms Q012.integrable_of_expected_nonneg
#print axioms Q012.bestReply_isCEq
#print axioms Q012.regular_integrable_of_nonneg
#print axioms Q012.mixedNE_bestReply
#print axioms Q012.aggregative_CE
#print axioms Q012.nested_theorem_B
#print axioms Q012.nested_theorem_B_real
#print axioms Q012.nested_theorem_B_nonneg
#print axioms Q012.nested_pstar_nash
#print axioms Q012.nested_bestReply
#print axioms Q012.nested_mixedNE
#print axioms Q012.nprofit_sigma_one
#print axioms Q012.logit_from_nested
#print axioms Q012.logit_bestReply_isCEq
#print axioms Q012.logit_mixedNE_isCEq
#print axioms Q012.logit_mixedNE
