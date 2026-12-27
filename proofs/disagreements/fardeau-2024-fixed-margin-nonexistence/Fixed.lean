import Mathlib

/-! Fardeau, "Arbitrage with financial constraints and market power", online appendix (January 2024),
section G.7.1.2: "There is no u0, c1 equilibrium when margins are m0 = m1 = m." This is false. -/

namespace FixedMargin

/- Parameters: `k = a σ²`, supply shock `s`, margin `m`, initial wealth `V0`. -/
variable (k s m V0 : ℝ)

/-- time-1 half-spread when the arbitrageur's total position is `X1` -/
def phi1 (X1 : ℝ) : ℝ := k * (s - X1)

/-- wealth at time 1 when hedgers expect the constraint to bind: `V1 = V0 + aσ² x0 (s - x0)` -/
def V1 (x0 : ℝ) : ℝ := V0 + k * x0 * (s - x0)

/-- unconstrained time-1 position -/
noncomputable def X1u (x0 : ℝ) : ℝ := (s + x0) / 2

/-- maximand (13): constraint binds at time 1 -/
noncomputable def payC (x0 : ℝ) : ℝ :=
  V1 k s V0 x0 + V1 k s V0 x0 / m * phi1 k s (V1 k s V0 x0 / m)

/-- maximand (15): deviation to a slack constraint at time 1, hedgers still expecting it to bind -/
noncomputable def payD (x0 : ℝ) : ℝ :=
  V0 + x0 * (k * (s - x0) + phi1 k s (V1 k s V0 x0 / m)) + k / 4 * (s - x0) ^ 2

/-- deviation payoff if instead hedgers correctly expect a slack constraint -/
noncomputable def payD' (x0 : ℝ) : ℝ :=
  V0 + x0 * (k * (s - x0) + phi1 k s (X1u s x0)) + (X1u s x0 - x0) * phi1 k s (X1u s x0)

/-- A `u0, c1` equilibrium with position `x0`. -/
structure IsU0C1 (x0 : ℝ) : Prop where
  /-- time-0 constraint is slack -/
  slack0 : m * x0 < V0
  /-- `x0` is optimal among all feasible positions, under binding expectations -/
  opt0 : ∀ y, m * y ≤ V0 → payC k s m V0 y ≤ payC k s m V0 x0
  /-- the constraint binds at time 1 (time consistency) -/
  bind1 : V1 k s V0 x0 < m * X1u s x0
  /-- at time 1 the constrained position is optimal -/
  opt1 : ∀ x1, m * (x0 + x1) ≤ V1 k s V0 x0 →
    x1 * phi1 k s (x0 + x1)
      ≤ (V1 k s V0 x0 / m - x0) * phi1 k s (V1 k s V0 x0 / m)
  /-- no profitable deviation to a slack time-1 constraint, constraint (14) -/
  nodev : ∀ y, m * y ≤ V0 → m * X1u s y ≤ V1 k s V0 y → payD k s m V0 y < payC k s m V0 x0
  /-- the same when hedgers revise their expectation after the deviation -/
  nodev' : ∀ y, m * y ≤ V0 → m * X1u s y ≤ V1 k s V0 y → payD' k s V0 y < payC k s m V0 x0

/-- With `aσ² = 1/2`, `s = m = 1`, every `V0 ∈ (1/2, 59/100)` has a `u0, c1` equilibrium at `x0 = 1/2`. -/
theorem exists_u0c1 (V0 : ℝ) (h1 : 1/2 < V0) (h2 : V0 < 59/100) : IsU0C1 (1/2) 1 1 V0 (1/2) := by
  have dev : ∀ y : ℝ, 1 * X1u 1 y ≤ V1 (1/2) 1 V0 y → -(1/2) ≤ y ∧ y ≤ 1/2 := by
    intro y hy
    simp only [X1u, V1] at hy
    constructor <;> nlinarith
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · intro y _
    have hV : V1 (1/2) 1 V0 y ≤ V1 (1/2) 1 V0 (1/2) := by
      simp only [V1]; nlinarith [sq_nonneg (y - 1/2)]
    have hb : V1 (1/2) 1 V0 (1/2) ≤ 3/4 := by simp only [V1]; linarith
    simp only [payC, phi1, div_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hV) (show (0:ℝ) ≤ 3/2 - (V1 (1/2) 1 V0 y + V1 (1/2) 1 V0 (1/2))/2 by linarith)]
  · simp only [V1, X1u]; linarith
  · intro x1 hx
    simp only [V1, phi1, div_one, one_mul] at hx ⊢
    nlinarith [mul_nonneg (show (0:ℝ) ≤ V0 + 1/8 - (1/2 + x1) by linarith)
      (show (0:ℝ) ≤ 1 - (V0 + 1/8) - x1 by linarith)]
  · intro y _ hy
    obtain ⟨a, b⟩ := dev y hy
    simp only [X1u, V1, one_mul] at hy
    simp only [payD, payC, V1, phi1, div_one]
    have hy2 : y^2 ≤ 2 * V0 - 1 := by nlinarith
    nlinarith [sq_nonneg (y - 1/2), sq_nonneg (V0 - 5/8), mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)) (sub_nonneg.mpr h1.le)]
  · intro y _ hy
    obtain ⟨a, b⟩ := dev y hy
    simp only [X1u, V1, one_mul] at hy
    simp only [payD', payC, V1, X1u, phi1, div_one]
    nlinarith [sq_nonneg (y - 2/5), sq_nonneg (V0 - 59/100), mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

/-- The printed result is false. -/
theorem printed_result_false :
    ¬ ∀ k s m V0 : ℝ, 0 < k → 0 < s → 0 < m → 0 < V0 → ¬ ∃ x0, IsU0C1 k s m V0 x0 := by
  intro h
  exact h (1/2) 1 1 (11/20) (by norm_num) one_pos one_pos (by norm_num)
    ⟨1/2, exists_u0c1 _ (by norm_num) (by norm_num)⟩

end FixedMargin

#print axioms FixedMargin.exists_u0c1
#print axioms FixedMargin.printed_result_false
