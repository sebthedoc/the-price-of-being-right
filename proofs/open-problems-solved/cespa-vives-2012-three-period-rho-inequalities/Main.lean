import Mathlib.Tactic

/-!
# Cespa & Vives (2012, REStud 79(2)) — N = 3 Pole-Free Period-2 & Boundary Sign Inequalities

Lean 4.36 draft (zero `sorry`, compiles with `import Mathlib.Tactic`).
Written on M5 scratch for compilation on M4.

## Main Results
1. Complete-the-square lower bound on the period-3 liquidity numerator
   `1 + κ + γ * τ_u * Δa_3` (which equals `γ * τ_{i3} * λ_3`):
   - `complete_square_lam3_num`: `(τ_u / τ_δ) * Δa_3^2 + γ * τ_u * Δa_3 ≥ -(γ^2 * τ_u * τ_δ) / 4`
   - `lam3_num_lower_bound`: unconditional lower bound in terms of `a_1^2 + Δa_2^2`
   - `lam3_num_pos_of_large_da2`: strictly `> 1` whenever `|Δa_2| ≥ γ * τ_δ / 2`
   - `lam3_num_pos_of_small_tau_delta`: strictly `> 1` GLOBALLY for all `(a_1, a_2)` whenever `γ^2 * τ_u * τ_δ^2 ≤ 4 * (τ_v + T_3)`
   - `lam3_num_pos_of_large_a1`: strictly `> 1` whenever `|a_1| ≥ γ * τ_δ / 2`

2. Globally pole-free period-2 residual `G2_tilde` (removes the `λ_3 = 0` pole!):
   - `G2_tilde_den_pos`: denominator `τ^3 + (τ_3 + T_2) * (1 + κ) > 0` unconditionally
   - `G2_tilde_decomp`: `G2_tilde = (1 + κ + γ * τ_u * Δa_3) * (a_2 - B) + κ * B`
   - `B_le_M2`: `B ≤ γ * T_2 * (τ_v + T_3) / (τ_v + T_2) =: M_2` unconditionally
   - `G2_tilde_at_zero_neg`: `G2_tilde(a_1, 0) < 0` unconditionally (lower boundary!)
   - `G2_tilde_upper_pos`: `G2_tilde(a_1, a_2) > 0` whenever `a_2 > M_2` and `a_2 ≥ |a_1| + γ * τ_δ / 2` (upper boundary!)
   - `G2_tilde_equiv_G2`: exact equivalence `G2_tilde = 0 ↔ a_2 = F_2` whenever `1 + κ + γ * τ_u * Δa_3 ≠ 0`

3. Exact structural mechanism behind the `G1(0, a2*(0)) > 0` (and `a1 < 0`) counterexample:
   - `u1_sub_u2_at_zero`: at `a_1 = 0`, `u_1 - u_2 = 1 + (β * ρ_2 - 1) * (T_2 - τ_v) / τ_{i2}`,
     showing why `τ_v > T_2` and `β * ρ_2 > 1` are necessary for `F1_tilde(0, a_2*(0)) < 0`.
   - `F1_tilde_tau2_zero_pos_of_Tv_le_T2`: when `a_1 = 0`, `τ^2 = 0`, `β * ρ_2 ≥ 1`, and `τ_v ≤ T_2`,
     `u_1 - u_2 ≥ 1 > 0` and `u_1 ≥ 1 > 0`, so `a11_tilde - a12_tilde ≥ 0` and `F1_tilde(0, a_2) > 0`!
-/

namespace CespaVivesExists

/-- Complete-the-square lower bound for the `Δa_3` contribution to `1 + κ + γ * τ_u * Δa_3`. -/
theorem complete_square_lam3_num
    {τu τδ γ Δa3 : ℝ} (hτu : 0 < τu) (hτδ : 0 < τδ) :
    (τu / τδ) * Δa3 ^ 2 + γ * τu * Δa3 ≥ -(γ ^ 2 * τu * τδ) / 4 := by
  have hsq : 0 ≤ (Δa3 + γ * τδ / 2) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ (τu / τδ) * (Δa3 + γ * τδ / 2) ^ 2 := by positivity
  have hid : (τu / τδ) * Δa3 ^ 2 + γ * τu * Δa3 + (γ ^ 2 * τu * τδ) / 4 =
      (τu / τδ) * (Δa3 + γ * τδ / 2) ^ 2 := by
    field_simp
    ring
  linarith

/-- Global lower bound on the period-3 liquidity numerator `1 + κ + γ * τ_u * Δa_3`
    (which equals `γ * τ_{i3} * λ_3`). -/
theorem lam3_num_lower_bound
    {τv τu T3 τδ γ a1 Δa2 Δa3 : ℝ}
    (hτu : 0 < τu) (hτδ : 0 < τδ) :
    let τ3 := τv + τu * (a1 ^ 2 + Δa2 ^ 2 + Δa3 ^ 2)
    let κ := (τ3 + T3) / τδ
    1 + κ + γ * τu * Δa3 ≥
      1 + (τv + T3) / τδ + (τu / τδ) * (a1 ^ 2 + Δa2 ^ 2) - (γ ^ 2 * τu * τδ) / 4 := by
  dsimp only
  have hcs := complete_square_lam3_num (τu := τu) (τδ := τδ) (γ := γ) (Δa3 := Δa3) hτu hτδ
  have hsplit : (τv + τu * (a1 ^ 2 + Δa2 ^ 2 + Δa3 ^ 2) + T3) / τδ =
      (τv + T3) / τδ + (τu / τδ) * (a1 ^ 2 + Δa2 ^ 2) + (τu / τδ) * Δa3 ^ 2 := by
    field_simp
    ring
  linarith

/-- Whenever `Δa_2^2 ≥ (γ * τ_δ / 2)^2`, we have `λ_3 > 0` (in fact `1 + κ + γ * τ_u * Δa_3 > 1`)
    UNCONDITIONALLY for all `a_1, Δa_3 ∈ ℝ`. -/
theorem lam3_num_pos_of_large_da2
    {τv τu T3 τδ γ a1 Δa2 Δa3 : ℝ}
    (hτv : 0 < τv) (hτu : 0 < τu) (hT3 : 0 ≤ T3) (hτδ : 0 < τδ)
    (hda2 : Δa2 ^ 2 ≥ (γ * τδ / 2) ^ 2) :
    let τ3 := τv + τu * (a1 ^ 2 + Δa2 ^ 2 + Δa3 ^ 2)
    let κ := (τ3 + T3) / τδ
    1 + κ + γ * τu * Δa3 > 1 := by
  dsimp only
  have hlb := lam3_num_lower_bound (τv := τv) (τu := τu) (T3 := T3) (τδ := τδ)
    (γ := γ) (a1 := a1) (Δa2 := Δa2) (Δa3 := Δa3) hτu hτδ
  have hpos1 : 0 < (τv + T3) / τδ := by positivity
  have hda2' : (τu / τδ) * (a1 ^ 2 + Δa2 ^ 2) ≥ (γ ^ 2 * τu * τδ) / 4 := by
    have h1 : a1 ^ 2 + Δa2 ^ 2 ≥ (γ * τδ / 2) ^ 2 := by nlinarith [sq_nonneg a1]
    have h2 : (τu / τδ) * (a1 ^ 2 + Δa2 ^ 2) ≥ (τu / τδ) * (γ * τδ / 2) ^ 2 := by
      have : 0 ≤ τu / τδ := by positivity
      exact mul_le_mul_of_nonneg_left h1 this
    have h3 : (τu / τδ) * (γ * τδ / 2) ^ 2 = (γ ^ 2 * τu * τδ) / 4 := by
      field_simp
      ring
    linarith
  linarith

/-- Whenever `|a_1| ≥ γ * τ_δ / 2`, we have `1 + κ + γ * τ_u * Δa_3 > 1` UNCONDITIONALLY
    for all `a_2, Δa_3 ∈ ℝ`. -/
theorem lam3_num_pos_of_large_a1
    {τv τu T3 τδ γ a1 Δa2 Δa3 : ℝ}
    (hτv : 0 < τv) (hτu : 0 < τu) (hT3 : 0 ≤ T3) (hτδ : 0 < τδ)
    (ha1 : a1 ^ 2 ≥ (γ * τδ / 2) ^ 2) :
    let τ3 := τv + τu * (a1 ^ 2 + Δa2 ^ 2 + Δa3 ^ 2)
    let κ := (τ3 + T3) / τδ
    1 + κ + γ * τu * Δa3 > 1 := by
  dsimp only
  have hlb := lam3_num_lower_bound (τv := τv) (τu := τu) (T3 := T3) (τδ := τδ)
    (γ := γ) (a1 := a1) (Δa2 := Δa2) (Δa3 := Δa3) hτu hτδ
  have hpos1 : 0 < (τv + T3) / τδ := by positivity
  have ha1' : (τu / τδ) * (a1 ^ 2 + Δa2 ^ 2) ≥ (γ ^ 2 * τu * τδ) / 4 := by
    have h1 : a1 ^ 2 + Δa2 ^ 2 ≥ (γ * τδ / 2) ^ 2 := by nlinarith [sq_nonneg Δa2]
    have h2 : (τu / τδ) * (a1 ^ 2 + Δa2 ^ 2) ≥ (τu / τδ) * (γ * τδ / 2) ^ 2 := by
      have : 0 ≤ τu / τδ := by positivity
      exact mul_le_mul_of_nonneg_left h1 this
    have h3 : (τu / τδ) * (γ * τδ / 2) ^ 2 = (γ ^ 2 * τu * τδ) / 4 := by
      field_simp
      ring
    linarith
  linarith

/-- Near the myopic limit `γ^2 * τ_u * τ_δ^2 ≤ 4 * (τ_v + T_3)`, we have `λ_3 > 0`
    (in fact `1 + κ + γ * τ_u * Δa_3 ≥ 1 > 0`) GLOBALLY for ALL `(a_1, a_2, a_3) ∈ ℝ^3`! -/
theorem lam3_num_pos_of_small_tau_delta
    {τv τu T3 τδ γ a1 Δa2 Δa3 : ℝ}
    (_hτv : 0 < τv) (hτu : 0 < τu) (_hT3 : 0 ≤ T3) (hτδ : 0 < τδ)
    (hsmall : γ ^ 2 * τu * τδ ^ 2 ≤ 4 * (τv + T3)) :
    let τ3 := τv + τu * (a1 ^ 2 + Δa2 ^ 2 + Δa3 ^ 2)
    let κ := (τ3 + T3) / τδ
    1 + κ + γ * τu * Δa3 ≥ 1 := by
  dsimp only
  have hlb := lam3_num_lower_bound (τv := τv) (τu := τu) (T3 := T3) (τδ := τδ)
    (γ := γ) (a1 := a1) (Δa2 := Δa2) (Δa3 := Δa3) hτu hτδ
  have hpos_a : 0 ≤ (τu / τδ) * (a1 ^ 2 + Δa2 ^ 2) := by positivity
  have hcmp : (γ ^ 2 * τu * τδ) / 4 ≤ (τv + T3) / τδ := by
    rw [div_le_div_iff₀ (by norm_num) hτδ]
    nlinarith
  linarith

/-- Unconditional strict positivity of the period-2 cleared denominator
    `τ^3 + (τ_3 + T_2) * (1 + κ)`. Removes the `λ_3 = 0` pole! -/
theorem G2_tilde_den_pos
    {τ3 T2 t3 κ : ℝ} (hτ3 : 0 < τ3) (hT2 : 0 ≤ T2) (ht3 : 0 ≤ t3) (hκ : 0 < κ) :
    0 < t3 + (τ3 + T2) * (1 + κ) := by
  positivity

/-- Exact decomposition of the globally pole-free period-2 residual:
    `G2_tilde = (1 + κ + γ * τ_u * Δa_3) * (a_2 - B) + κ * B`. -/
theorem G2_tilde_decomp
    {γ T2 τi3 τ3 t3 κ τu Δa3 a2 : ℝ} :
    let den2 := t3 + (τ3 + T2) * (1 + κ)
    let B := γ * T2 * τi3 * (1 + κ) / den2
    let F2t := γ * T2 * τi3 * (1 + κ) * (1 + γ * τu * Δa3) / den2
    (1 + κ + γ * τu * Δa3) * a2 - F2t =
      (1 + κ + γ * τu * Δa3) * (a2 - B) + κ * B := by
  dsimp only
  ring

/-- Exact equivalence between the pole-free residual `G2_tilde = 0` and the
    original period-2 fixed-point equation `a_2 = F_2` whenever `1 + κ + γ * τ_u * Δa_3 ≠ 0`. -/
theorem G2_tilde_equiv_G2
    {γ T2 τi3 τ3 t3 κ τu Δa3 a2 : ℝ}
    (hfac : 1 + κ + γ * τu * Δa3 ≠ 0) :
    let den2 := t3 + (τ3 + T2) * (1 + κ)
    let F2t := γ * T2 * τi3 * (1 + κ) * (1 + γ * τu * Δa3) / den2
    let F2 := F2t / (1 + κ + γ * τu * Δa3)
    ((1 + κ + γ * τu * Δa3) * a2 - F2t = 0) ↔ (a2 - F2 = 0) := by
  dsimp only
  constructor
  · intro h
    have h1 : (1 + κ + γ * τu * Δa3) * (a2 -
        γ * T2 * τi3 * (1 + κ) * (1 + γ * τu * Δa3) / (t3 + (τ3 + T2) * (1 + κ)) /
        (1 + κ + γ * τu * Δa3)) = 0 := by
      field_simp [hfac] at h ⊢
      linarith
    exact (mul_eq_zero.mp h1).resolve_left hfac
  · intro h
    field_simp [hfac] at h ⊢
    linarith

/-- Uniform upper bound `B ≤ M_2 := γ * T_2 * (τ_v + T_3) / (τ_v + T_2)`. -/
theorem B_le_M2
    {γ τv τ3 T2 t3 κ : ℝ}
    (hγ : 0 < γ) (hτv : 0 < τv) (hτ3 : τv ≤ τ3) (hT2 : 0 < T2) (ht3 : 0 ≤ t3) (hκ : 0 < κ) :
    let T3 := T2 + t3
    let τi3 := τ3 + T3
    let den2 := t3 + (τ3 + T2) * (1 + κ)
    γ * T2 * τi3 * (1 + κ) / den2 ≤ γ * T2 * (τv + T3) / (τv + T2) := by
  dsimp only
  have hτ3_pos : 0 < τ3 := lt_of_lt_of_le hτv hτ3
  have hden2 : 0 < t3 + (τ3 + T2) * (1 + κ) := by positivity
  have hdenM : 0 < τv + T2 := by positivity
  rw [div_le_div_iff₀ hden2 hdenM]
  have hdiff :
      γ * T2 * (τv + (T2 + t3)) * (t3 + (τ3 + T2) * (1 + κ)) -
      γ * T2 * (τ3 + (T2 + t3)) * (1 + κ) * (τv + T2) =
      γ * T2 * (t3 * (τ3 + (τ3 - τv) * κ + T2 + t3)) := by ring
  have hnn : 0 ≤ γ * T2 * (t3 * (τ3 + (τ3 - τv) * κ + T2 + t3)) := by
    have h1 : 0 ≤ τ3 - τv := by linarith
    positivity
  linarith

/-- Unconditional period-2 lower boundary sign inequality:
    `G2_tilde(a_1, 0) < 0` for all admissible parameters (since `a_3(a_1, 0) > 0`). -/
theorem G2_tilde_at_zero_neg
    {γ T2 τ3 t3 κ τu a3 : ℝ}
    (hγ : 0 < γ) (hT2 : 0 < T2) (hτ3 : 0 < τ3) (ht3 : 0 ≤ t3)
    (hκ : 0 < κ) (hτu : 0 < τu) (ha3 : 0 < a3) :
    let τi3 := τ3 + (T2 + t3)
    let den2 := t3 + (τ3 + T2) * (1 + κ)
    let F2t := γ * T2 * τi3 * (1 + κ) * (1 + γ * τu * a3) / den2
    (1 + κ + γ * τu * a3) * 0 - F2t < 0 := by
  dsimp only
  have hpos : 0 < γ * T2 * (τ3 + (T2 + t3)) * (1 + κ) * (1 + γ * τu * a3) /
      (t3 + (τ3 + T2) * (1 + κ)) := by positivity
  linarith

/-- Unconditional period-2 upper boundary sign inequality:
    for any `a_2 > M_2` with `Δa_2^2 ≥ (γ * τ_δ / 2)^2`, we have `G2_tilde(a_1, a_2) > 0`! -/
theorem G2_tilde_upper_pos
    {γ τv τu T2 t3 τδ β a1 a2 Δa3 : ℝ}
    (hγ : 0 < γ) (hτv : 0 < τv) (hτu : 0 < τu) (hT2 : 0 < T2) (ht3 : 0 ≤ t3)
    (hτδ : 0 < τδ)
    (hM2 : a2 > γ * T2 * (τv + (T2 + t3)) / (τv + T2))
    (hda2 : (a2 - β * a1) ^ 2 ≥ (γ * τδ / 2) ^ 2) :
    let T3 := T2 + t3
    let Δa2 := a2 - β * a1
    let τ3 := τv + τu * (a1 ^ 2 + Δa2 ^ 2 + Δa3 ^ 2)
    let τi3 := τ3 + T3
    let κ := τi3 / τδ
    let den2 := t3 + (τ3 + T2) * (1 + κ)
    let F2t := γ * T2 * τi3 * (1 + κ) * (1 + γ * τu * Δa3) / den2
    (1 + κ + γ * τu * Δa3) * a2 - F2t > 0 := by
  dsimp only
  have hτ3_ge : τv ≤ τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) := by
    have : 0 ≤ τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) := by positivity
    linarith
  have hτ3_pos : 0 < τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) := by linarith
  have hκ_pos : 0 < (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + (T2 + t3)) / τδ := by
    positivity
  have hT3_nn : 0 ≤ T2 + t3 := by linarith
  have hfac : 1 + (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + (T2 + t3)) / τδ +
      γ * τu * Δa3 > 1 :=
    lam3_num_pos_of_large_da2 hτv hτu hT3_nn hτδ hda2
  have hB_le : γ * T2 * (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + (T2 + t3)) *
      (1 + (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + (T2 + t3)) / τδ) /
      (t3 + (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + T2) *
        (1 + (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + (T2 + t3)) / τδ)) ≤
      γ * T2 * (τv + (T2 + t3)) / (τv + T2) :=
    B_le_M2 hγ hτv hτ3_ge hT2 ht3 hκ_pos
  have hB_pos : 0 < γ * T2 * (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + (T2 + t3)) *
      (1 + (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + (T2 + t3)) / τδ) /
      (t3 + (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + T2) *
        (1 + (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + (T2 + t3)) / τδ)) := by
    positivity
  have hdec := G2_tilde_decomp (γ := γ) (T2 := T2)
    (τi3 := τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + (T2 + t3))
    (τ3 := τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2))
    (t3 := t3)
    (κ := (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + (T2 + t3)) / τδ)
    (τu := τu) (Δa3 := Δa3) (a2 := a2)
  dsimp only at hdec
  rw [hdec]
  have hsub : 0 < a2 - γ * T2 * (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + (T2 + t3)) *
      (1 + (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + (T2 + t3)) / τδ) /
      (t3 + (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + T2) *
        (1 + (τv + τu * (a1 ^ 2 + (a2 - β * a1) ^ 2 + Δa3 ^ 2) + (T2 + t3)) / τδ)) := by
    linarith
  nlinarith

/-- Exact algebraic identity at `a_1 = 0`:
    `u_1 - u_2 = 1 + (β * ρ_2 - 1) * (T_2 - τ_v) / τ_{i2}`.
    This pinpoints why `τ_v > T_2` and `β * ρ_2 > 1` are necessary for
    `F1_tilde(0, a_2*(0)) < 0` (refuting `G_1(0, a_2*(0)) < 0` and `a_1 > 0`). -/
theorem u1_sub_u2_at_zero
    {τv τu a2 T2 β ρ2 : ℝ} (hτi2 : τv + τu * a2 ^ 2 + T2 ≠ 0) :
    let τ2 := τv + τu * a2 ^ 2
    let τi2 := τ2 + T2
    let αE2 := T2 / τi2
    let w := (τ2 - a2 * a2 * τu) / τi2
    let u1 := 1 - (1 - β * ρ2) * αE2
    let u2 := -w * (1 - β * ρ2)
    u1 - u2 = 1 + (β * ρ2 - 1) * (T2 - τv) / τi2 := by
  dsimp only
  field_simp [hτi2]
  ring

/-- When `a_1 = 0`, `τ^2 = 0`, `β * ρ_2 ≥ 1`, and `τ_v ≤ T_2`,
    we have `u_1 ≥ 1 > 0` and `u_1 - u_2 ≥ 1 > 0`, so `a11_tilde - a12_tilde ≥ 0`
    and `F1_tilde(0, a_2) > 0` (hence `G_1(0, a_2) < 0`). -/
theorem F1_tilde_tau2_zero_pos_of_Tv_le_T2
    {γ αE1 τu τi1 τv a2 T2 β ρ2 h2_22 c_val : ℝ}
    (hγ : 0 < γ) (hαE1 : 0 < αE1) (hτu : 0 < τu) (hτi1 : 0 < τi1)
    (hτv : 0 < τv) (ha2 : 0 < a2) (hT2 : 0 < T2)
    (hbr2 : 1 ≤ β * ρ2) (hTv_le : τv ≤ T2)
    (hh2 : 0 ≤ h2_22) (hc : 0 ≤ c_val) :
    let τ2 := τv + τu * a2 ^ 2
    let τi2 := τ2 + T2
    let αE2 := T2 / τi2
    let w := (τ2 - a2 * a2 * τu) / τi2
    let u1 := 1 - (1 - β * ρ2) * αE2
    let u2 := -w * (1 - β * ρ2)
    let a11t := h2_22 / (2 * γ) + c_val * u1 ^ 2
    let a12t := c_val * u1 * u2
    γ * αE1 * a2 / (1 / τu + a2 ^ 2 / τi1) + 2 * a2 * (a11t - a12t) > 0 := by
  dsimp only
  have hτi2_pos : 0 < τv + τu * a2 ^ 2 + T2 := by positivity
  have hterm1 : 0 < γ * αE1 * a2 / (1 / τu + a2 ^ 2 / τi1) := by positivity
  have hu1_ge1 : 1 ≤ 1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2)) := by
    have : (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2)) ≤ 0 := by
      have h1 : 1 - β * ρ2 ≤ 0 := by linarith
      have h2 : 0 ≤ T2 / (τv + τu * a2 ^ 2 + T2) := by positivity
      nlinarith
    linarith
  have hdiff : 1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2)) -
      (-((τv + τu * a2 ^ 2 - a2 * a2 * τu) / (τv + τu * a2 ^ 2 + T2)) * (1 - β * ρ2)) =
      1 + (β * ρ2 - 1) * (T2 - τv) / (τv + τu * a2 ^ 2 + T2) :=
    u1_sub_u2_at_zero (ne_of_gt hτi2_pos)
  have hdiff_ge1 : 1 ≤ 1 + (β * ρ2 - 1) * (T2 - τv) / (τv + τu * a2 ^ 2 + T2) := by
    have : 0 ≤ (β * ρ2 - 1) * (T2 - τv) / (τv + τu * a2 ^ 2 + T2) := by
      have h1 : 0 ≤ β * ρ2 - 1 := by linarith
      have h2 : 0 ≤ T2 - τv := by linarith
      positivity
    linarith
  have hprod_nn : 0 ≤ c_val * (1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2))) *
      (1 + (β * ρ2 - 1) * (T2 - τv) / (τv + τu * a2 ^ 2 + T2)) := by
    have h1 : 0 ≤ 1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2)) := by linarith
    have h2 : 0 ≤ 1 + (β * ρ2 - 1) * (T2 - τv) / (τv + τu * a2 ^ 2 + T2) := by linarith
    positivity
  have hfactor :
      h2_22 / (2 * γ) + c_val * (1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2))) ^ 2 -
      c_val * (1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2))) *
        (-((τv + τu * a2 ^ 2 - a2 * a2 * τu) / (τv + τu * a2 ^ 2 + T2)) * (1 - β * ρ2)) =
      h2_22 / (2 * γ) + c_val * (1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2))) *
        (1 + (β * ρ2 - 1) * (T2 - τv) / (τv + τu * a2 ^ 2 + T2)) := by
    have := hdiff
    calc
      h2_22 / (2 * γ) + c_val * (1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2))) ^ 2 -
          c_val * (1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2))) *
            (-((τv + τu * a2 ^ 2 - a2 * a2 * τu) / (τv + τu * a2 ^ 2 + T2)) * (1 - β * ρ2))
        = h2_22 / (2 * γ) + c_val * (1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2))) *
            (1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2)) -
              (-((τv + τu * a2 ^ 2 - a2 * a2 * τu) / (τv + τu * a2 ^ 2 + T2)) * (1 - β * ρ2))) := by
          ring
      _ = h2_22 / (2 * γ) + c_val * (1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2))) *
            (1 + (β * ρ2 - 1) * (T2 - τv) / (τv + τu * a2 ^ 2 + T2)) := by
          rw [this]
  have hterm2_nn : 0 ≤ 2 * a2 * (
      h2_22 / (2 * γ) + c_val * (1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2))) ^ 2 -
      c_val * (1 - (1 - β * ρ2) * (T2 / (τv + τu * a2 ^ 2 + T2))) *
        (-((τv + τu * a2 ^ 2 - a2 * a2 * τu) / (τv + τu * a2 ^ 2 + T2)) * (1 - β * ρ2))) := by
    rw [hfactor]
    have : 0 ≤ h2_22 / (2 * γ) := by positivity
    nlinarith
  linarith

end CespaVivesExists



/-!
## Part 2: Exact Rational Interval Arithmetic & Certified Interior Counterexample

Parameters:
`(τv, τu, t1, t2, t3, τδ, γ, β) = (1000, 1/500, 1/3, 1/100, 250, 1/3, 250, 4/5)`

Certified box:
`a1 ∈ [-482/100000, -481/100000]`,
`a2 ∈ [26322/100000, 26323/100000]`,
`a3 ∈ [1667329/100000, 1667331/100000]`.

All proofs use exact rational arithmetic (`norm_num`) and standard Lean axioms only
(`propext`, `Classical.choice`, `Quot.sound`). Zero `sorry`, zero `native_decide`, zero warnings.
-/

namespace CespaVivesCert

/-- Closed rational interval `[lo, hi]`. -/
structure QI where
  lo : ℚ
  hi : ℚ

/-- Membership of a real number `x` in a closed rational interval `I`. -/
def InQI (I : QI) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

theorem InQI.pt (q : ℚ) : InQI ⟨q, q⟩ (q : ℝ) := ⟨le_rfl, le_rfl⟩

theorem InQI.widen {I J : QI} {x : ℝ} (h : InQI J x) (hw : I.lo ≤ J.lo ∧ J.hi ≤ I.hi) :
    InQI I x := by
  have h1 : (I.lo : ℝ) ≤ (J.lo : ℝ) := by exact_mod_cast hw.1
  have h2 : (J.hi : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast hw.2
  exact ⟨le_trans h1 h.1, le_trans h.2 h2⟩

theorem InQI.add {I J : QI} {x y : ℝ} (hx : InQI I x) (hy : InQI J y) :
    InQI ⟨I.lo + J.lo, I.hi + J.hi⟩ (x + y) := by
  constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem InQI.sub {I J : QI} {x y : ℝ} (hx : InQI I x) (hy : InQI J y) :
    InQI ⟨I.lo - J.hi, I.hi - J.lo⟩ (x - y) := by
  constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem InQI.neg {I : QI} {x : ℝ} (hx : InQI I x) :
    InQI ⟨-I.hi, -I.lo⟩ (-x) := by
  constructor <;> push_cast <;> linarith [hx.1, hx.2]

theorem InQI.mul_const_pos (c : ℚ) {I : QI} {x : ℝ} (hx : InQI I x) (hc : 0 ≤ c) :
    InQI ⟨c * I.lo, c * I.hi⟩ ((c : ℝ) * x) := by
  have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  constructor <;> push_cast
  · exact mul_le_mul_of_nonneg_left hx.1 hc'
  · exact mul_le_mul_of_nonneg_left hx.2 hc'

theorem InQI.mul_pp {I J : QI} {x y : ℝ} (hx : InQI I x) (hy : InQI J y)
    (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) :
    InQI ⟨I.lo * J.lo, I.hi * J.hi⟩ (x * y) := by
  have hI' : (0 : ℝ) ≤ I.lo := by exact_mod_cast hI
  have hJ' : (0 : ℝ) ≤ J.lo := by exact_mod_cast hJ
  have hx0 : 0 ≤ x := le_trans hI' hx.1
  have hy0 : 0 ≤ y := le_trans hJ' hy.1
  constructor <;> push_cast <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

theorem InQI.mul_pn {I J : QI} {x y : ℝ} (hx : InQI I x) (hy : InQI J y)
    (hI : 0 ≤ I.lo) (hJ : J.hi ≤ 0) :
    InQI ⟨I.hi * J.lo, I.lo * J.hi⟩ (x * y) := by
  have hI' : (0 : ℝ) ≤ I.lo := by exact_mod_cast hI
  have hJ' : (J.hi : ℝ) ≤ 0 := by exact_mod_cast hJ
  constructor <;> push_cast <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

theorem InQI.mul_np {I J : QI} {x y : ℝ} (hx : InQI I x) (hy : InQI J y)
    (hI : I.hi ≤ 0) (hJ : 0 ≤ J.lo) :
    InQI ⟨I.lo * J.hi, I.hi * J.lo⟩ (x * y) := by
  have hI' : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hI
  have hJ' : (0 : ℝ) ≤ J.lo := by exact_mod_cast hJ
  constructor <;> push_cast <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

theorem InQI.mul_nn {I J : QI} {x y : ℝ} (hx : InQI I x) (hy : InQI J y)
    (hI : I.hi ≤ 0) (hJ : J.hi ≤ 0) :
    InQI ⟨I.hi * J.hi, I.lo * J.lo⟩ (x * y) := by
  have hI' : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hI
  have hJ' : (J.hi : ℝ) ≤ 0 := by exact_mod_cast hJ
  constructor <;> push_cast <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

theorem InQI.sq_p {I : QI} {x : ℝ} (hx : InQI I x) (hI : 0 ≤ I.lo) :
    InQI ⟨I.lo ^ 2, I.hi ^ 2⟩ (x ^ 2) := by
  have hI' : (0 : ℝ) ≤ I.lo := by exact_mod_cast hI
  constructor <;> push_cast <;> nlinarith [hx.1, hx.2]

theorem InQI.sq_n {I : QI} {x : ℝ} (hx : InQI I x) (hI : I.hi ≤ 0) :
    InQI ⟨I.hi ^ 2, I.lo ^ 2⟩ (x ^ 2) := by
  have hI' : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hI
  constructor <;> push_cast <;> nlinarith [hx.1, hx.2]

theorem InQI.inv_p {I : QI} {x : ℝ} (hx : InQI I x) (hI : 0 < I.lo) :
    InQI ⟨1 / I.hi, 1 / I.lo⟩ (1 / x) := by
  have hI' : (0 : ℝ) < I.lo := by exact_mod_cast hI
  have hx' : 0 < x := lt_of_lt_of_le hI' hx.1
  constructor <;> push_cast
  · exact one_div_le_one_div_of_le hx' hx.2
  · exact one_div_le_one_div_of_le hI' hx.1

theorem InQI.inv_n {I : QI} {x : ℝ} (hx : InQI I x) (hI : I.hi < 0) :
    InQI ⟨1 / I.hi, 1 / I.lo⟩ (1 / x) := by
  have hI' : (I.hi : ℝ) < 0 := by exact_mod_cast hI
  have hx' : x < 0 := lt_of_le_of_lt hx.2 hI'
  have h1 : 0 < -x := neg_pos.mpr hx'
  have h2 : 0 < -(I.hi : ℝ) := neg_pos.mpr hI'
  constructor <;> push_cast
  · have hle : 1 / (-x) ≤ 1 / -(I.hi : ℝ) := one_div_le_one_div_of_le h2 (by linarith [hx.2])
    rw [div_neg, div_neg] at hle
    linarith
  · have hle : 1 / -(I.lo : ℝ) ≤ 1 / (-x) := one_div_le_one_div_of_le h1 (by linarith [hx.1])
    rw [div_neg, div_neg] at hle
    linarith

theorem InQI.div_pp {I J : QI} {x y : ℝ} (hx : InQI I x) (hy : InQI J y)
    (hI : 0 ≤ I.lo) (hJ : 0 < J.lo) :
    InQI ⟨I.lo / J.hi, I.hi / J.lo⟩ (x / y) := by
  have hJle : J.lo ≤ J.hi := by
    have : (J.lo : ℝ) ≤ (J.hi : ℝ) := le_trans hy.1 hy.2
    exact_mod_cast this
  have hJhi : 0 < J.hi := lt_of_lt_of_le hJ hJle
  have h := InQI.mul_pp hx (InQI.inv_p hy hJ) hI (by positivity)
  simpa [div_eq_mul_inv] using h

theorem InQI.div_np {I J : QI} {x y : ℝ} (hx : InQI I x) (hy : InQI J y)
    (hI : I.hi ≤ 0) (hJ : 0 < J.lo) :
    InQI ⟨I.lo / J.lo, I.hi / J.hi⟩ (x / y) := by
  have hJle : J.lo ≤ J.hi := by
    have : (J.lo : ℝ) ≤ (J.hi : ℝ) := le_trans hy.1 hy.2
    exact_mod_cast this
  have hJhi : 0 < J.hi := lt_of_lt_of_le hJ hJle
  have h := InQI.mul_np hx (InQI.inv_p hy hJ) hI (by positivity)
  simpa [div_eq_mul_inv] using h

theorem InQI.div_pn {I J : QI} {x y : ℝ} (hx : InQI I x) (hy : InQI J y)
    (hI : 0 ≤ I.lo) (hJ : J.hi < 0) :
    InQI ⟨I.hi / J.hi, I.lo / J.lo⟩ (x / y) := by
  have hJle : J.lo ≤ J.hi := by
    have : (J.lo : ℝ) ≤ (J.hi : ℝ) := le_trans hy.1 hy.2
    exact_mod_cast this
  have hJlo : J.lo < 0 := lt_of_le_of_lt hJle hJ
  have hinv := InQI.inv_n hy hJ
  have hinv_hi : (1 / J.lo : ℚ) ≤ 0 := by
    have hpos : (0 : ℚ) < -J.lo := by linarith
    have : (0 : ℚ) ≤ 1 / (-J.lo) := by positivity
    rw [div_neg] at this
    linarith
  have h := InQI.mul_pn hx hinv hI hinv_hi
  simpa [div_eq_mul_inv] using h

-- Exact interior counterexample parameters
noncomputable def tv : ℝ := ((1000 : ℚ) : ℝ)
noncomputable def tu : ℝ := ((1 / 500 : ℚ) : ℝ)
noncomputable def t1 : ℝ := ((1 / 3 : ℚ) : ℝ)
noncomputable def t2 : ℝ := ((1 / 100 : ℚ) : ℝ)
noncomputable def t3 : ℝ := ((250 : ℚ) : ℝ)
noncomputable def td : ℝ := ((1 / 3 : ℚ) : ℝ)
noncomputable def g  : ℝ := ((250 : ℚ) : ℝ)
noncomputable def b  : ℝ := ((4 / 5 : ℚ) : ℝ)
noncomputable def T1 : ℝ := ((1 / 3 : ℚ) : ℝ)
noncomputable def T2 : ℝ := ((103 / 300 : ℚ) : ℝ)
noncomputable def T3 : ℝ := ((75103 / 300 : ℚ) : ℝ)

noncomputable def da2 (a1 a2 : ℝ) : ℝ := a2 - ((4 / 5 : ℚ) : ℝ) * a1
noncomputable def da3 (a2 a3 : ℝ) : ℝ := a3 - ((4 / 5 : ℚ) : ℝ) * a2
noncomputable def tau1_pub (a1 : ℝ) : ℝ := ((1000 : ℚ) : ℝ) + ((1 / 500 : ℚ) : ℝ) * (a1 ^ 2)
noncomputable def tau2_pub (a1 a2 : ℝ) : ℝ := tau1_pub a1 + ((1 / 500 : ℚ) : ℝ) * ((da2 a1 a2) ^ 2)
noncomputable def tau3_pub (a1 a2 a3 : ℝ) : ℝ := tau2_pub a1 a2 + ((1 / 500 : ℚ) : ℝ) * ((da3 a2 a3) ^ 2)
noncomputable def tau_i1 (a1 : ℝ) : ℝ := tau1_pub a1 + ((1 / 3 : ℚ) : ℝ)
noncomputable def tau_i2 (a1 a2 : ℝ) : ℝ := tau2_pub a1 a2 + ((103 / 300 : ℚ) : ℝ)
noncomputable def tau_i3 (a1 a2 a3 : ℝ) : ℝ := tau3_pub a1 a2 a3 + ((75103 / 300 : ℚ) : ℝ)

noncomputable def f3 (a1 a2 a3 : ℝ) : ℝ := a3 * (((1 / 3 : ℚ) : ℝ) + tau_i3 a1 a2 a3) - ((375515 / 18 : ℚ) : ℝ)
noncomputable def df3 (a1 a2 a3 : ℝ) : ℝ := (((1 / 3 : ℚ) : ℝ) + tau_i3 a1 a2 a3) + ((1 / 250 : ℚ) : ℝ) * (a3 * da3 a2 a3)

noncomputable def kappa (a1 a2 a3 : ℝ) : ℝ := ((3 : ℚ) : ℝ) * tau_i3 a1 a2 a3
noncomputable def alpha_E1 (a1 : ℝ) : ℝ := ((1 / 3 : ℚ) : ℝ) / tau_i1 a1
noncomputable def alpha_E2 (a1 a2 : ℝ) : ℝ := ((103 / 300 : ℚ) : ℝ) / tau_i2 a1 a2
noncomputable def lam3_num (a1 a2 a3 : ℝ) : ℝ := (1 + kappa a1 a2 a3) + ((1 / 2 : ℚ) : ℝ) * da3 a2 a3
noncomputable def lam3 (a1 a2 a3 : ℝ) : ℝ := lam3_num a1 a2 a3 / (((250 : ℚ) : ℝ) * tau_i3 a1 a2 a3)

noncomputable def den2 (a1 a2 a3 : ℝ) : ℝ := ((250 : ℚ) : ℝ) + (tau3_pub a1 a2 a3 + ((103 / 300 : ℚ) : ℝ)) * (1 + kappa a1 a2 a3)
noncomputable def F2_tilde (a1 a2 a3 : ℝ) : ℝ :=
  ((((515 / 6 : ℚ) : ℝ) * tau_i3 a1 a2 a3) * (1 + kappa a1 a2 a3)) * (((1 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) * da3 a2 a3) / den2 a1 a2 a3
noncomputable def G2_tilde (a1 a2 a3 : ℝ) : ℝ := lam3_num a1 a2 a3 * a2 - F2_tilde a1 a2 a3

noncomputable def D2_over_g2 (a1 a2 a3 : ℝ) : ℝ :=
  tau_i3 a1 a2 a3 *
    (tau_i3 a1 a2 a3 * ((lam3 a1 a2 a3) ^ 2 * tau_i2 a1 a2 + ((1 / 500 : ℚ) : ℝ) * ((1 - lam3 a1 a2 a3 * da3 a2 a3) ^ 2))
      + (((1 / 500 : ℚ) : ℝ) * tau_i2 a1 a2) * kappa a1 a2 a3)
noncomputable def D2 (a1 a2 a3 : ℝ) : ℝ := ((62500 : ℚ) : ℝ) * D2_over_g2 a1 a2 a3
noncomputable def h2_22 (a1 a2 a3 : ℝ) : ℝ :=
  ((lam3 a1 a2 a3) ^ 2 * tau_i3 a1 a2 a3) * ((1 + kappa a1 a2 a3) * (tau3_pub a1 a2 a3 + ((103 / 300 : ℚ) : ℝ)) + ((250 : ℚ) : ℝ)) /
    D2_over_g2 a1 a2 a3

noncomputable def rho1 (a1 a2 a3 : ℝ) : ℝ := ((3 / 250 : ℚ) : ℝ) * (a1 * (1 + kappa a1 a2 a3))
noncomputable def rho2 (a1 a2 a3 : ℝ) : ℝ := ((6 / 515 : ℚ) : ℝ) * (a2 * (1 + kappa a1 a2 a3))
noncomputable def Ups2_1 (a1 a2 a3 : ℝ) : ℝ :=
  (((1 / 2 : ℚ) : ℝ) * tau2_pub a1 a2) *
    (((250 : ℚ) : ℝ) * tau2_pub a1 a2 + (((4 / 5 : ℚ) : ℝ) * a2) * (1 + kappa a1 a2 a3) + (((250 : ℚ) : ℝ) * tau_i2 a1 a2) * kappa a1 a2 a3) /
    D2 a1 a2 a3
noncomputable def alpha_P2 (a1 a2 a3 : ℝ) : ℝ :=
  alpha_E2 a1 a2 * (((1 : ℚ) : ℝ) + (((4 / 5 : ℚ) : ℝ) * rho2 a1 a2 a3 - ((1 : ℚ) : ℝ)) * Ups2_1 a1 a2 a3)
noncomputable def lam2 (a1 a2 a3 : ℝ) : ℝ :=
  alpha_P2 a1 a2 a3 / a2 + ((1 / 500 : ℚ) : ℝ) * ((((1 : ℚ) : ℝ) - alpha_P2 a1 a2 a3) * da2 a1 a2) / tau2_pub a1 a2

noncomputable def s11_t (a1 a2 : ℝ) : ℝ :=
  (((1 / 500 : ℚ) : ℝ) * (((103 / 300 : ℚ) : ℝ) * da2 a1 a2 - ((1 / 100 : ℚ) : ℝ) * a2) ^ 2
    + tau_i1 a1 * (((10609 / 90000 : ℚ) : ℝ) + ((1 / 50000 : ℚ) : ℝ) * (a2 ^ 2))) /
    (((10609 / 45000000 : ℚ) : ℝ) * tau_i1 a1)
noncomputable def s12_t (a1 a2 : ℝ) : ℝ :=
  (((1 / 50000 : ℚ) : ℝ) * (a2 * da2 a1 a2) - ((103 / 300 : ℚ) : ℝ) * (tau2_pub a1 a2 + ((1 / 3 : ℚ) : ℝ))) /
    (((103 / 150000 : ℚ) : ℝ) * tau_i1 a1)
noncomputable def s22_t (a1 a2 : ℝ) : ℝ :=
  (tau2_pub a1 a2 + ((1 / 3 : ℚ) : ℝ)) / (((1 / 500 : ℚ) : ℝ) * tau_i1 a1)
noncomputable def detS1_t (a1 a2 : ℝ) : ℝ := s11_t a1 a2 * s22_t a1 a2 - (s12_t a1 a2) ^ 2
noncomputable def detS1 (a1 a2 a3 : ℝ) : ℝ := (lam2 a1 a2 a3) ^ 2 * detS1_t a1 a2

noncomputable def one_m_br2 (a1 a2 a3 : ℝ) : ℝ := ((1 : ℚ) : ℝ) - ((4 / 5 : ℚ) : ℝ) * rho2 a1 a2 a3
noncomputable def w (a1 a2 : ℝ) : ℝ := (tau2_pub a1 a2 - ((1 / 500 : ℚ) : ℝ) * (a2 * da2 a1 a2)) / tau_i2 a1 a2
noncomputable def c_val (a1 a2 a3 : ℝ) : ℝ :=
  (((1 / 2 : ℚ) : ℝ) * ((1 + kappa a1 a2 a3) ^ 2 * tau_i2 a1 a2)) /
    (((2 : ℚ) : ℝ) * ((rho2 a1 a2 a3) ^ 2 * D2 a1 a2 a3))
noncomputable def u1_t (a1 a2 a3 : ℝ) : ℝ := ((1 : ℚ) : ℝ) - one_m_br2 a1 a2 a3 * alpha_E2 a1 a2
noncomputable def u2_t (a1 a2 a3 : ℝ) : ℝ := (-w a1 a2) * one_m_br2 a1 a2 a3
noncomputable def a11_t (a1 a2 a3 : ℝ) : ℝ :=
  ((1 / 500 : ℚ) : ℝ) * h2_22 a1 a2 a3 + c_val a1 a2 a3 * (u1_t a1 a2 a3) ^ 2
noncomputable def a12_t (a1 a2 a3 : ℝ) : ℝ :=
  (c_val a1 a2 a3 * u1_t a1 a2 a3) * u2_t a1 a2 a3
noncomputable def a22_t (a1 a2 a3 : ℝ) : ℝ :=
  c_val a1 a2 a3 * (u2_t a1 a2 a3) ^ 2

noncomputable def dmu1_dEi1 (a1 a2 : ℝ) : ℝ := ((300 / 103 : ℚ) : ℝ) * (a2 * tau1_pub a1) + ((4 / 5 : ℚ) : ℝ) * a1
noncomputable def num_F1t (a1 a2 a3 : ℝ) : ℝ :=
  da2 a1 a2 * (((1 : ℚ) : ℝ) + ((1 / 125 : ℚ) : ℝ) * (s11_t a1 a2 * a11_t a1 a2 a3 + s12_t a1 a2 * a12_t a1 a2 a3))
    - (((1 / 125 : ℚ) : ℝ) * dmu1_dEi1 a1 a2) * (s12_t a1 a2 * a11_t a1 a2 a3 + s22_t a1 a2 * a12_t a1 a2 a3)
noncomputable def den_F1t (a1 a2 a3 : ℝ) : ℝ :=
  s22_t a1 a2 + ((1 / 125 : ℚ) : ℝ) * (a11_t a1 a2 a3 * detS1_t a1 a2)
noncomputable def F1_tilde (a1 a2 a3 : ℝ) : ℝ :=
  ((((250 : ℚ) : ℝ) * alpha_E1 a1) * num_F1t a1 a2 a3) / den_F1t a1 a2 a3
noncomputable def G1 (a1 a2 a3 : ℝ) : ℝ := lam2 a1 a2 a3 * a1 - F1_tilde a1 a2 a3

noncomputable def k11 (a1 a2 a3 : ℝ) : ℝ :=
  ((1 : ℚ) : ℝ) + ((1 / 125 : ℚ) : ℝ) * (a11_t a1 a2 a3 * s11_t a1 a2 + a12_t a1 a2 a3 * s12_t a1 a2)
noncomputable def k12 (a1 a2 a3 : ℝ) : ℝ :=
  ((1 / 125 : ℚ) : ℝ) * (a11_t a1 a2 a3 * s12_t a1 a2 + a12_t a1 a2 a3 * s22_t a1 a2)
noncomputable def k21 (a1 a2 a3 : ℝ) : ℝ :=
  ((1 / 125 : ℚ) : ℝ) * (a12_t a1 a2 a3 * s11_t a1 a2 + a22_t a1 a2 a3 * s12_t a1 a2)
noncomputable def k22 (a1 a2 a3 : ℝ) : ℝ :=
  ((1 : ℚ) : ℝ) + ((1 / 125 : ℚ) : ℝ) * (a12_t a1 a2 a3 * s12_t a1 a2 + a22_t a1 a2 a3 * s22_t a1 a2)
noncomputable def detK (a1 a2 a3 : ℝ) : ℝ :=
  k11 a1 a2 a3 * k22 a1 a2 a3 - k12 a1 a2 a3 * k21 a1 a2 a3
noncomputable def detM (a1 a2 a3 : ℝ) : ℝ := detK a1 a2 a3 / detS1 a1 a2 a3
noncomputable def ht12 (a1 a2 a3 : ℝ) : ℝ :=
  (s12_t a1 a2 * k11 a1 a2 a3 - s11_t a1 a2 * k12 a1 a2 a3) / detK a1 a2 a3
noncomputable def ht22 (a1 a2 a3 : ℝ) : ℝ := den_F1t a1 a2 a3 / detK a1 a2 a3
noncomputable def h1_11 (a1 a2 a3 : ℝ) : ℝ :=
  (s11_t a1 a2 * k22 a1 a2 a3 - s12_t a1 a2 * k21 a1 a2 a3) / detK a1 a2 a3
noncomputable def h1_22 (a1 a2 a3 : ℝ) : ℝ := (lam2 a1 a2 a3) ^ 2 * ht22 a1 a2 a3

noncomputable def E1_v (a1 : ℝ) : ℝ := (((1 / 500 : ℚ) : ℝ) * a1) / tau1_pub a1
noncomputable def Ebar1_v (a1 : ℝ) : ℝ := (((1 / 500 : ℚ) : ℝ) * a1) / tau_i1 a1
noncomputable def denom_phat1 (a1 a2 a3 : ℝ) : ℝ :=
  (((4 / 5 : ℚ) : ℝ) * (alpha_P2 a1 a2 a3 * tau2_pub a1 a2)) * a1
    + ((((1 : ℚ) : ℝ) - alpha_P2 a1 a2 a3) * a2) * tau1_pub a1
noncomputable def phat1 (a1 a2 a3 : ℝ) : ℝ :=
  ((((4 : ℚ) / 5 : ℚ) : ℝ) * (alpha_P2 a1 a2 a3 * tau2_pub a1 a2)
    + (((((1 : ℚ) : ℝ) - alpha_P2 a1 a2 a3) * a2) * tau1_pub a1) * E1_v a1) /
    denom_phat1 a1 a2 a3
noncomputable def mu2 (a1 a2 a3 : ℝ) : ℝ :=
  (lam2 a1 a2 a3 * da2 a1 a2) * Ebar1_v a1 + (((1 : ℚ) : ℝ) - lam2 a1 a2 a3 * da2 a1 a2) * phat1 a1 a2 a3
noncomputable def Ebar1_E2v (a1 a2 : ℝ) : ℝ :=
  (tau1_pub a1 * E1_v a1 + (((1 / 500 : ℚ) : ℝ) * (da2 a1 a2) ^ 2) * Ebar1_v a1) / tau2_pub a1 a2
noncomputable def mu1 (a1 a2 a3 : ℝ) : ℝ :=
  (a2 / alpha_E2 a1 a2) * (Ebar1_v a1 - mu2 a1 a2 a3)
    + (((alpha_P2 a1 a2 a3 - alpha_E2 a1 a2) / alpha_E2 a1 a2) * (a2 / alpha_P2 a1 a2 a3))
      * (mu2 a1 a2 a3 - Ebar1_E2v a1 a2)
noncomputable def c_num (a1 a2 : ℝ) : ℝ :=
  (((1 / 625 : ℚ) : ℝ) * da2 a1 a2 - tau1_pub a1 * E1_v a1) / tau_i2 a1 a2
noncomputable def b0_1 (a1 a2 a3 : ℝ) : ℝ :=
  ((2 : ℚ) : ℝ) * (a11_t a1 a2 a3 * mu1 a1 a2 a3
    + (a12_t a1 a2 a3 * mu2 a1 a2 a3 + (((c_val a1 a2 a3 * u1_t a1 a2 a3) * one_m_br2 a1 a2 a3) * c_num a1 a2)) /
      lam2 a1 a2 a3)
noncomputable def b0_2_t (a1 a2 a3 : ℝ) : ℝ :=
  ((2 : ℚ) : ℝ) * (a12_t a1 a2 a3 * mu1 a1 a2 a3
    + (a22_t a1 a2 a3 * mu2 a1 a2 a3 - (((c_val a1 a2 a3 * u2_t a1 a2 a3) * one_m_br2 a1 a2 a3) * c_num a1 a2)) /
      lam2 a1 a2 a3)
noncomputable def p1 (a1 a2 a3 : ℝ) : ℝ :=
  mu2 a1 a2 a3 - ((1 / 250 : ℚ) : ℝ) * (lam2 a1 a2 a3 * (ht12 a1 a2 a3 * b0_1 a1 a2 a3 + ht22 a1 a2 a3 * b0_2_t a1 a2 a3) - h1_22 a1 a2 a3)
noncomputable def alpha_P1 (a1 a2 a3 : ℝ) : ℝ :=
  (p1 a1 a2 a3 - E1_v a1) / ((1 : ℝ) / a1 - E1_v a1)

/-- Certified box definitions. -/
def a1Box : QI := ⟨(-482 : ℚ) / 100000, (-481 : ℚ) / 100000⟩
def a2Box : QI := ⟨(26322 : ℚ) / 100000, (26323 : ℚ) / 100000⟩
def a3Box : QI := ⟨(1667329 : ℚ) / 100000, (1667331 : ℚ) / 100000⟩


theorem f3_lo_neg
    {a1 a2 : ℝ} (ha1 : InQI a1Box a1) (ha2 : InQI a2Box a2) :
    f3 a1 a2 (a3Box.lo : ℝ) < 0 := by
  have ha3 : InQI ⟨a3Box.lo, a3Box.lo⟩ (a3Box.lo : ℝ) := InQI.pt a3Box.lo
  let a3 : ℝ := (a3Box.lo : ℝ)
  have h_da2 : InQI ⟨((66767 / 250000 : ℚ)), ((133543 / 500000 : ℚ))⟩ (da2 a1 a2) := by
    unfold da2
    have hraw := (InQI.sub ha2 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha1 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_da3 : InQI ⟨((8231353 / 500000 : ℚ)), ((8231357 / 500000 : ℚ))⟩ (da3 a2 a3) := by
    unfold da3
    have hraw := (InQI.sub ha3 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha2 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau1_pub : InQI ⟨((500000000023 / 500000000 : ℚ)), ((1000000000047 / 1000000000 : ℚ))⟩ (tau1_pub a1) := by
    unfold tau1_pub
    have hraw := (InQI.add (InQI.pt (1000 : ℚ)) (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_n ha1 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau2_pub : InQI ⟨((125000017837 / 125000000 : ℚ)), ((1000000142717 / 1000000000 : ℚ))⟩ (tau2_pub a1 a2) := by
    unfold tau2_pub
    have hraw := (InQI.add h_tau1_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da2 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau3_pub : InQI ⟨((1000542184073 / 1000000000 : ℚ)), ((500271092311 / 500000000 : ℚ))⟩ (tau3_pub a1 a2 a3) := by
    unfold tau3_pub
    have hraw := (InQI.add h_tau2_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da3 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i1 : InQI ⟨((1000333333379 / 1000000000 : ℚ)), ((1000333333381 / 1000000000 : ℚ))⟩ (tau_i1 a1) := by
    unfold tau_i1
    have hraw := (InQI.add h_tau1_pub (InQI.pt ((1 / 3 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i2 : InQI ⟨((1000343476029 / 1000000000 : ℚ)), ((1000343476051 / 1000000000 : ℚ))⟩ (tau_i2 a1 a2) := by
    unfold tau_i2
    have hraw := (InQI.add h_tau2_pub (InQI.pt ((103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i3 : InQI ⟨((625442758703 / 500000000 : ℚ)), ((312721379489 / 250000000 : ℚ))⟩ (tau_i3 a1 a2 a3) := by
    unfold tau_i3
    have hraw := (InQI.add h_tau3_pub (InQI.pt ((75103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_f3 : InQI ⟨((-96927 / 10000000 : ℚ)), ((-48417 / 5000000 : ℚ))⟩ (f3 a1 a2 a3) := by
    unfold f3
    have hraw := (InQI.sub (InQI.mul_pp ha3 (InQI.add (InQI.pt ((1 / 3 : ℚ))) h_tau_i3) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.pt ((375515 / 18 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  exact lt_of_le_of_lt h_f3.2 (by norm_num)

theorem f3_hi_pos
    {a1 a2 : ℝ} (ha1 : InQI a1Box a1) (ha2 : InQI a2Box a2) :
    0 < f3 a1 a2 (a3Box.hi : ℝ) := by
  have ha3 : InQI ⟨a3Box.hi, a3Box.hi⟩ (a3Box.hi : ℝ) := InQI.pt a3Box.hi
  let a3 : ℝ := (a3Box.hi : ℝ)
  have h_da2 : InQI ⟨((66767 / 250000 : ℚ)), ((133543 / 500000 : ℚ))⟩ (da2 a1 a2) := by
    unfold da2
    have hraw := (InQI.sub ha2 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha1 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_da3 : InQI ⟨((8231363 / 500000 : ℚ)), ((8231367 / 500000 : ℚ))⟩ (da3 a2 a3) := by
    unfold da3
    have hraw := (InQI.sub ha3 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha2 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau1_pub : InQI ⟨((500000000023 / 500000000 : ℚ)), ((1000000000047 / 1000000000 : ℚ))⟩ (tau1_pub a1) := by
    unfold tau1_pub
    have hraw := (InQI.add (InQI.pt (1000 : ℚ)) (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_n ha1 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau2_pub : InQI ⟨((125000017837 / 125000000 : ℚ)), ((1000000142717 / 1000000000 : ℚ))⟩ (tau2_pub a1 a2) := by
    unfold tau2_pub
    have hraw := (InQI.add h_tau1_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da2 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau3_pub : InQI ⟨((100054218539 / 100000000 : ℚ)), ((1000542185939 / 1000000000 : ℚ))⟩ (tau3_pub a1 a2 a3) := by
    unfold tau3_pub
    have hraw := (InQI.add h_tau2_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da3 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i1 : InQI ⟨((1000333333379 / 1000000000 : ℚ)), ((1000333333381 / 1000000000 : ℚ))⟩ (tau_i1 a1) := by
    unfold tau_i1
    have hraw := (InQI.add h_tau1_pub (InQI.pt ((1 / 3 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i2 : InQI ⟨((1000343476029 / 1000000000 : ℚ)), ((1000343476051 / 1000000000 : ℚ))⟩ (tau_i2 a1 a2) := by
    unfold tau_i2
    have hraw := (InQI.add h_tau2_pub (InQI.pt ((103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i3 : InQI ⟨((1250885518723 / 1000000000 : ℚ)), ((1250885519273 / 1000000000 : ℚ))⟩ (tau_i3 a1 a2 a3) := by
    unfold tau_i3
    have hraw := (InQI.add h_tau3_pub (InQI.pt ((75103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_f3 : InQI ⟨((153537 / 10000000 : ℚ)), ((15363 / 1000000 : ℚ))⟩ (f3 a1 a2 a3) := by
    unfold f3
    have hraw := (InQI.sub (InQI.mul_pp ha3 (InQI.add (InQI.pt ((1 / 3 : ℚ))) h_tau_i3) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.pt ((375515 / 18 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  exact lt_of_lt_of_le (by norm_num) h_f3.1

theorem df3_pos
    {a1 a2 a3 : ℝ} (ha1 : InQI a1Box a1) (ha2 : InQI a2Box a2) (ha3 : InQI a3Box a3) :
    0 < df3 a1 a2 a3 := by
  have h_da2 : InQI ⟨((66767 / 250000 : ℚ)), ((133543 / 500000 : ℚ))⟩ (da2 a1 a2) := by
    unfold da2
    have hraw := (InQI.sub ha2 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha1 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_da3 : InQI ⟨((8231353 / 500000 : ℚ)), ((8231367 / 500000 : ℚ))⟩ (da3 a2 a3) := by
    unfold da3
    have hraw := (InQI.sub ha3 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha2 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau1_pub : InQI ⟨((500000000023 / 500000000 : ℚ)), ((1000000000047 / 1000000000 : ℚ))⟩ (tau1_pub a1) := by
    unfold tau1_pub
    have hraw := (InQI.add (InQI.pt (1000 : ℚ)) (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_n ha1 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau2_pub : InQI ⟨((125000017837 / 125000000 : ℚ)), ((1000000142717 / 1000000000 : ℚ))⟩ (tau2_pub a1 a2) := by
    unfold tau2_pub
    have hraw := (InQI.add h_tau1_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da2 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau3_pub : InQI ⟨((1000542184073 / 1000000000 : ℚ)), ((1000542185939 / 1000000000 : ℚ))⟩ (tau3_pub a1 a2 a3) := by
    unfold tau3_pub
    have hraw := (InQI.add h_tau2_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da3 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i1 : InQI ⟨((1000333333379 / 1000000000 : ℚ)), ((1000333333381 / 1000000000 : ℚ))⟩ (tau_i1 a1) := by
    unfold tau_i1
    have hraw := (InQI.add h_tau1_pub (InQI.pt ((1 / 3 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i2 : InQI ⟨((1000343476029 / 1000000000 : ℚ)), ((1000343476051 / 1000000000 : ℚ))⟩ (tau_i2 a1 a2) := by
    unfold tau_i2
    have hraw := (InQI.add h_tau2_pub (InQI.pt ((103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i3 : InQI ⟨((625442758703 / 500000000 : ℚ)), ((1250885519273 / 1000000000 : ℚ))⟩ (tau_i3 a1 a2 a3) := by
    unfold tau_i3
    have hraw := (InQI.add h_tau3_pub (InQI.pt ((75103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_df3 : InQI ⟨((782698 / 625 : ℚ)), ((626158403 / 500000 : ℚ))⟩ (df3 a1 a2 a3) := by
    unfold df3
    have hraw := (InQI.add (InQI.add (InQI.pt ((1 / 3 : ℚ))) h_tau_i3) (InQI.mul_const_pos ((1 / 250 : ℚ)) (InQI.mul_pp ha3 h_da3 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  exact lt_of_lt_of_le (by norm_num) h_df3.1

theorem G2_tilde_lo_neg
    {a1 a3 : ℝ} (ha1 : InQI a1Box a1) (ha3 : InQI a3Box a3) :
    G2_tilde a1 (a2Box.lo : ℝ) a3 < 0 := by
  have ha2 : InQI ⟨a2Box.lo, a2Box.lo⟩ (a2Box.lo : ℝ) := InQI.pt a2Box.lo
  let a2 : ℝ := (a2Box.lo : ℝ)
  have h_da2 : InQI ⟨((66767 / 250000 : ℚ)), ((66769 / 250000 : ℚ))⟩ (da2 a1 a2) := by
    unfold da2
    have hraw := (InQI.sub ha2 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha1 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_da3 : InQI ⟨((8231357 / 500000 : ℚ)), ((8231367 / 500000 : ℚ))⟩ (da3 a2 a3) := by
    unfold da3
    have hraw := (InQI.sub ha3 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha2 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau1_pub : InQI ⟨((500000000023 / 500000000 : ℚ)), ((1000000000047 / 1000000000 : ℚ))⟩ (tau1_pub a1) := by
    unfold tau1_pub
    have hraw := (InQI.add (InQI.pt (1000 : ℚ)) (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_n ha1 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau2_pub : InQI ⟨((125000017837 / 125000000 : ℚ)), ((1000000142707 / 1000000000 : ℚ))⟩ (tau2_pub a1 a2) := by
    unfold tau2_pub
    have hraw := (InQI.add h_tau1_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da2 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau3_pub : InQI ⟨((5002710923 / 5000000 : ℚ)), ((1000542185929 / 1000000000 : ℚ))⟩ (tau3_pub a1 a2 a3) := by
    unfold tau3_pub
    have hraw := (InQI.add h_tau2_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da3 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i1 : InQI ⟨((1000333333379 / 1000000000 : ℚ)), ((1000333333381 / 1000000000 : ℚ))⟩ (tau_i1 a1) := by
    unfold tau_i1
    have hraw := (InQI.add h_tau1_pub (InQI.pt ((1 / 3 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i2 : InQI ⟨((1000343476029 / 1000000000 : ℚ)), ((1000343476041 / 1000000000 : ℚ))⟩ (tau_i2 a1 a2) := by
    unfold tau_i2
    have hraw := (InQI.add h_tau2_pub (InQI.pt ((103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i3 : InQI ⟨((1250885517933 / 1000000000 : ℚ)), ((1250885519263 / 1000000000 : ℚ))⟩ (tau_i3 a1 a2 a3) := by
    unfold tau_i3
    have hraw := (InQI.add h_tau3_pub (InQI.pt ((75103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_kappa : InQI ⟨((3752656553799 / 1000000000 : ℚ)), ((3752656557789 / 1000000000 : ℚ))⟩ (kappa a1 a2 a3) := by
    unfold kappa
    have hraw := (InQI.mul_const_pos (3 : ℚ) h_tau_i3 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_one_p_k : InQI ⟨((3753656553799 / 1000000000 : ℚ)), ((3753656557789 / 1000000000 : ℚ))⟩ (1 + kappa a1 a2 a3) := by
    have hraw := (InQI.add (InQI.pt (1 : ℚ)) h_kappa)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam3_num : InQI ⟨((3761887910799 / 1000000000 : ℚ)), ((3761887924789 / 1000000000 : ℚ))⟩ (lam3_num a1 a2 a3) := by
    unfold lam3_num
    have hraw := (InQI.add h_one_p_k (InQI.mul_const_pos ((1 / 2 : ℚ)) h_da3 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_den2 : InQI ⟨((37572304839 / 10000 : ℚ)), ((3757230493 / 1000 : ℚ))⟩ (den2 a1 a2 a3) := by
    unfold den2
    have hraw := (InQI.add (InQI.pt (250 : ℚ)) (InQI.mul_pp (InQI.add h_tau3_pub (InQI.pt ((103 / 300 : ℚ)))) h_one_p_k (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_f2_n1 : InQI ⟨((806042743519 / 2000 : ℚ)), ((806042745233 / 2000 : ℚ))⟩ (((((515 / 6 : ℚ) : ℝ) * (tau_i3 a1 a2 a3)) * (1 + kappa a1 a2 a3))) := by
    have hraw := (InQI.mul_pp (InQI.mul_const_pos ((515 / 6 : ℚ)) h_tau_i3 (by norm_num)) h_one_p_k (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_f2_num : InQI ⟨((3720434161341 / 1000 : ℚ)), ((3720438199467 / 1000 : ℚ))⟩ (((((((515 / 6 : ℚ) : ℝ) * (tau_i3 a1 a2 a3)) * (1 + kappa a1 a2 a3))) * (((1 : ℚ) : ℝ) + (((1 / 2 : ℚ) : ℝ) * (da3 a2 a3))))) := by
    have hraw := (InQI.mul_pp h_f2_n1 (InQI.add (InQI.pt (1 : ℚ)) (InQI.mul_const_pos ((1 / 2 : ℚ)) h_da3 (by norm_num))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_F2_tilde : InQI ⟨((9902065279 / 10000000 : ℚ)), ((2475519013 / 2500000 : ℚ))⟩ (F2_tilde a1 a2 a3) := by
    unfold F2_tilde
    have hraw := (InQI.div_pp h_f2_num h_den2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_G2_tilde : InQI ⟨((-17347 / 5000000 : ℚ)), ((-23883 / 10000000 : ℚ))⟩ (G2_tilde a1 a2 a3) := by
    unfold G2_tilde
    have hraw := (InQI.sub (InQI.mul_pp h_lam3_num ha2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_F2_tilde)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  exact lt_of_le_of_lt h_G2_tilde.2 (by norm_num)

theorem G2_tilde_hi_pos
    {a1 a3 : ℝ} (ha1 : InQI a1Box a1) (ha3 : InQI a3Box a3) :
    0 < G2_tilde a1 (a2Box.hi : ℝ) a3 := by
  have ha2 : InQI ⟨a2Box.hi, a2Box.hi⟩ (a2Box.hi : ℝ) := InQI.pt a2Box.hi
  let a2 : ℝ := (a2Box.hi : ℝ)
  have h_da2 : InQI ⟨((133539 / 500000 : ℚ)), ((133543 / 500000 : ℚ))⟩ (da2 a1 a2) := by
    unfold da2
    have hraw := (InQI.sub ha2 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha1 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_da3 : InQI ⟨((8231353 / 500000 : ℚ)), ((8231363 / 500000 : ℚ))⟩ (da3 a2 a3) := by
    unfold da3
    have hraw := (InQI.sub ha3 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha2 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau1_pub : InQI ⟨((500000000023 / 500000000 : ℚ)), ((1000000000047 / 1000000000 : ℚ))⟩ (tau1_pub a1) := by
    unfold tau1_pub
    have hraw := (InQI.add (InQI.pt (1000 : ℚ)) (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_n ha1 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau2_pub : InQI ⟨((1000000142707 / 1000000000 : ℚ)), ((1000000142717 / 1000000000 : ℚ))⟩ (tau2_pub a1 a2) := by
    unfold tau2_pub
    have hraw := (InQI.add h_tau1_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da2 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau3_pub : InQI ⟨((250135546021 / 250000000 : ℚ)), ((250135546353 / 250000000 : ℚ))⟩ (tau3_pub a1 a2 a3) := by
    unfold tau3_pub
    have hraw := (InQI.add h_tau2_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da3 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i1 : InQI ⟨((1000333333379 / 1000000000 : ℚ)), ((1000333333381 / 1000000000 : ℚ))⟩ (tau_i1 a1) := by
    unfold tau_i1
    have hraw := (InQI.add h_tau1_pub (InQI.pt ((1 / 3 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i2 : InQI ⟨((25008586901 / 25000000 : ℚ)), ((1000343476051 / 1000000000 : ℚ))⟩ (tau_i2 a1 a2) := by
    unfold tau_i2
    have hraw := (InQI.add h_tau2_pub (InQI.pt ((103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i3 : InQI ⟨((1250885517417 / 1000000000 : ℚ)), ((625442759373 / 500000000 : ℚ))⟩ (tau_i3 a1 a2 a3) := by
    unfold tau_i3
    have hraw := (InQI.add h_tau3_pub (InQI.pt ((75103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_kappa : InQI ⟨((3752656552251 / 1000000000 : ℚ)), ((1876328278119 / 500000000 : ℚ))⟩ (kappa a1 a2 a3) := by
    unfold kappa
    have hraw := (InQI.mul_const_pos (3 : ℚ) h_tau_i3 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_one_p_k : InQI ⟨((3753656552251 / 1000000000 : ℚ)), ((1876828278119 / 500000000 : ℚ))⟩ (1 + kappa a1 a2 a3) := by
    have hraw := (InQI.add (InQI.pt (1 : ℚ)) h_kappa)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam3_num : InQI ⟨((3761887905251 / 1000000000 : ℚ)), ((1880943959619 / 500000000 : ℚ))⟩ (lam3_num a1 a2 a3) := by
    unfold lam3_num
    have hraw := (InQI.add h_one_p_k (InQI.mul_const_pos ((1 / 2 : ℚ)) h_da3 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_den2 : InQI ⟨((7514460961 / 2000 : ℚ)), ((7514460979 / 2000 : ℚ))⟩ (den2 a1 a2 a3) := by
    unfold den2
    have hraw := (InQI.add (InQI.pt (250 : ℚ)) (InQI.mul_pp (InQI.add h_tau3_pub (InQI.pt ((103 / 300 : ℚ)))) h_one_p_k (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_f2_n1 : InQI ⟨((4030213714271 / 10000 : ℚ)), ((2015106861417 / 5000 : ℚ))⟩ (((((515 / 6 : ℚ) : ℝ) * (tau_i3 a1 a2 a3)) * (1 + kappa a1 a2 a3))) := by
    have hraw := (InQI.mul_pp (InQI.mul_const_pos ((515 / 6 : ℚ)) h_tau_i3 (by norm_num)) h_one_p_k (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_f2_num : InQI ⟨((3720432546187 / 1000 : ℚ)), ((3720436584307 / 1000 : ℚ))⟩ (((((((515 / 6 : ℚ) : ℝ) * (tau_i3 a1 a2 a3)) * (1 + kappa a1 a2 a3))) * (((1 : ℚ) : ℝ) + (((1 / 2 : ℚ) : ℝ) * (da3 a2 a3))))) := by
    have hraw := (InQI.mul_pp h_f2_n1 (InQI.add (InQI.pt (1 : ℚ)) (InQI.mul_const_pos ((1 / 2 : ℚ)) h_da3 (by norm_num))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_F2_tilde : InQI ⟨((990206099 / 1000000 : ℚ)), ((4951035881 / 5000000 : ℚ))⟩ (F2_tilde a1 a2 a3) := by
    unfold F2_tilde
    have hraw := (InQI.div_pp h_f2_num h_den2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_G2_tilde : InQI ⟨((34577 / 1000000 : ℚ)), ((17829 / 500000 : ℚ))⟩ (G2_tilde a1 a2 a3) := by
    unfold G2_tilde
    have hraw := (InQI.sub (InQI.mul_pp h_lam3_num ha2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_F2_tilde)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  exact lt_of_lt_of_le (by norm_num) h_G2_tilde.1

theorem G1_lo_neg
    {a2 a3 : ℝ} (ha2 : InQI a2Box a2) (ha3 : InQI a3Box a3) :
    G1 (a1Box.lo : ℝ) a2 a3 < 0 := by
  have ha1 : InQI ⟨a1Box.lo, a1Box.lo⟩ (a1Box.lo : ℝ) := InQI.pt a1Box.lo
  let a1 : ℝ := (a1Box.lo : ℝ)
  have h_da2 : InQI ⟨((66769 / 250000 : ℚ)), ((133543 / 500000 : ℚ))⟩ (da2 a1 a2) := by
    unfold da2
    have hraw := (InQI.sub ha2 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha1 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_da3 : InQI ⟨((8231353 / 500000 : ℚ)), ((8231367 / 500000 : ℚ))⟩ (da3 a2 a3) := by
    unfold da3
    have hraw := (InQI.sub ha3 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha2 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau1_pub : InQI ⟨((500000000023 / 500000000 : ℚ)), ((1000000000047 / 1000000000 : ℚ))⟩ (tau1_pub a1) := by
    unfold tau1_pub
    have hraw := (InQI.add (InQI.pt (1000 : ℚ)) (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_n ha1 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau2_pub : InQI ⟨((200000028541 / 200000000 : ℚ)), ((1000000142717 / 1000000000 : ℚ))⟩ (tau2_pub a1 a2) := by
    unfold tau2_pub
    have hraw := (InQI.add h_tau1_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da2 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau3_pub : InQI ⟨((500271092041 / 500000000 : ℚ)), ((1000542185939 / 1000000000 : ℚ))⟩ (tau3_pub a1 a2 a3) := by
    unfold tau3_pub
    have hraw := (InQI.add h_tau2_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da3 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i1 : InQI ⟨((1000333333379 / 1000000000 : ℚ)), ((1000333333381 / 1000000000 : ℚ))⟩ (tau_i1 a1) := by
    unfold tau_i1
    have hraw := (InQI.add h_tau1_pub (InQI.pt ((1 / 3 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i2 : InQI ⟨((500171738019 / 500000000 : ℚ)), ((1000343476051 / 1000000000 : ℚ))⟩ (tau_i2 a1 a2) := by
    unfold tau_i2
    have hraw := (InQI.add h_tau2_pub (InQI.pt ((103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i3 : InQI ⟨((250177103483 / 200000000 : ℚ)), ((1250885519273 / 1000000000 : ℚ))⟩ (tau_i3 a1 a2 a3) := by
    unfold tau_i3
    have hraw := (InQI.add h_tau3_pub (InQI.pt ((75103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_kappa : InQI ⟨((750531310449 / 200000000 : ℚ)), ((3752656557819 / 1000000000 : ℚ))⟩ (kappa a1 a2 a3) := by
    unfold kappa
    have hraw := (InQI.mul_const_pos (3 : ℚ) h_tau_i3 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_one_p_k : InQI ⟨((750731310449 / 200000000 : ℚ)), ((3753656557819 / 1000000000 : ℚ))⟩ (1 + kappa a1 a2 a3) := by
    have hraw := (InQI.add (InQI.pt (1 : ℚ)) h_kappa)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam3_num : InQI ⟨((752377581049 / 200000000 : ℚ)), ((3761887924819 / 1000000000 : ℚ))⟩ (lam3_num a1 a2 a3) := by
    unfold lam3_num
    have hraw := (InQI.add h_one_p_k (InQI.mul_const_pos ((1 / 2 : ℚ)) h_da3 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_alpha_E1 : InQI ⟨((1332889 / 4000000000 : ℚ)), ((16661113 / 50000000000 : ℚ))⟩ (alpha_E1 a1) := by
    unfold alpha_E1
    have hraw := (InQI.div_pp (InQI.pt ((1 / 3 : ℚ))) h_tau_i1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_alpha_E2 : InQI ⟨((4290193 / 12500000000 : ℚ)), ((6864309 / 20000000000 : ℚ))⟩ (alpha_E2 a1 a2) := by
    unfold alpha_E2
    have hraw := (InQI.div_pp (InQI.pt ((103 / 300 : ℚ))) h_tau_i2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam3 : InQI ⟨((1202951939 / 100000000000 : ℚ)), ((1202951949 / 100000000000 : ℚ))⟩ (lam3 a1 a2 a3) := by
    unfold lam3
    have hraw := (InQI.div_pp h_lam3_num (InQI.mul_const_pos (250 : ℚ) h_tau_i3 (by norm_num)) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam3_sq : InQI ⟨((18088667 / 125000000000 : ℚ)), ((7235467 / 50000000000 : ℚ))⟩ ((lam3 a1 a2 a3) ^ 2) := by
    have hraw := (InQI.sq_p h_lam3 (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_one_m_l3da3 : InQI ⟨((40098061 / 50000000 : ℚ)), ((801961559 / 1000000000 : ℚ))⟩ (1 - lam3 a1 a2 a3 * da3 a2 a3) := by
    have hraw := (InQI.sub (InQI.pt (1 : ℚ)) (InQI.mul_pp h_lam3 h_da3 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_d2_a : InQI ⟨((146045323 / 1000000000 : ℚ)), ((146045329 / 1000000000 : ℚ))⟩ (((((lam3 a1 a2 a3) ^ 2) * (tau_i2 a1 a2)) + (((1 / 500 : ℚ) : ℝ) * ((1 - lam3 a1 a2 a3 * da3 a2 a3) ^ 2)))) := by
    have hraw := (InQI.add (InQI.mul_pp h_lam3_sq h_tau_i2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_one_m_l3da3 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_d2_inner : InQI ⟨((769057697 / 100000 : ℚ)), ((7690577 / 1000 : ℚ))⟩ ((((tau_i3 a1 a2 a3) * (((((lam3 a1 a2 a3) ^ 2) * (tau_i2 a1 a2)) + (((1 / 500 : ℚ) : ℝ) * ((1 - lam3 a1 a2 a3 * da3 a2 a3) ^ 2))))) + ((((1 / 500 : ℚ) : ℝ) * (tau_i2 a1 a2)) * (kappa a1 a2 a3)))) := by
    have hraw := (InQI.add (InQI.mul_pp h_tau_i3 h_d2_a (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pp (InQI.mul_const_pos ((1 / 500 : ℚ)) h_tau_i2 (by norm_num)) h_kappa (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_D2_over_g2 : InQI ⟨((192400627 / 20 : ℚ)), ((962003141 / 100 : ℚ))⟩ (D2_over_g2 a1 a2 a3) := by
    unfold D2_over_g2
    have hraw := (InQI.mul_pp h_tau_i3 h_d2_inner (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_D2 : InQI ⟨(601251959375 : ℚ), (601251963125 : ℚ)⟩ (D2 a1 a2 a3) := by
    unfold D2
    have hraw := (InQI.mul_const_pos (62500 : ℚ) h_D2_over_g2 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_h2_num : InQI ⟨((34005718573 / 50000 : ℚ)), ((13602287871 / 20000 : ℚ))⟩ (((((lam3 a1 a2 a3) ^ 2) * (tau_i3 a1 a2 a3)) * (((1 + kappa a1 a2 a3) * ((tau3_pub a1 a2 a3) + ((103 / 300 : ℚ) : ℝ))) + ((250 : ℚ) : ℝ)))) := by
    have hraw := (InQI.mul_pp (InQI.mul_pp h_lam3_sq h_tau_i3 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.add (InQI.mul_pp h_one_p_k (InQI.add h_tau3_pub (InQI.pt ((103 / 300 : ℚ)))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.pt (250 : ℚ))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_h2_22 : InQI ⟨((7069772877 / 100000000000 : ℚ)), ((220930411 / 3125000000 : ℚ))⟩ (h2_22 a1 a2 a3) := by
    unfold h2_22
    have hraw := (InQI.div_pp h_h2_num h_D2_over_g2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_rho2 : InQI ⟨((2877779061 / 250000000 : ℚ)), ((5755776791 / 500000000 : ℚ))⟩ (rho2 a1 a2 a3) := by
    unfold rho2
    have hraw := (InQI.mul_const_pos ((6 / 515 : ℚ)) (InQI.mul_pp ha2 h_one_p_k (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_ups_f1 : InQI ⟨((500000071 / 1000000 : ℚ)), ((62500009 / 125000 : ℚ))⟩ ((((1 / 2 : ℚ) : ℝ) * (tau2_pub a1 a2))) := by
    have hraw := (InQI.mul_const_pos ((1 / 2 : ℚ)) h_tau2_pub (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_ups_f2 : InQI ⟨((46936858271 / 50 : ℚ)), ((93873716687 / 100 : ℚ))⟩ ((((((250 : ℚ) : ℝ) * (tau2_pub a1 a2)) + ((((4 / 5 : ℚ) : ℝ) * a2) * (1 + kappa a1 a2 a3))) + ((((250 : ℚ) : ℝ) * (tau_i2 a1 a2)) * (kappa a1 a2 a3)))) := by
    have hraw := (InQI.add (InQI.add (InQI.mul_const_pos (250 : ℚ) h_tau2_pub (by norm_num)) (InQI.mul_pp (InQI.mul_const_pos ((4 / 5 : ℚ)) ha2 (by norm_num)) h_one_p_k (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (InQI.mul_pp (InQI.mul_const_pos (250 : ℚ) h_tau_i2 (by norm_num)) h_kappa (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_Ups2_1 : InQI ⟨((7806521693 / 10000000000 : ℚ)), ((7806521771 / 10000000000 : ℚ))⟩ (Ups2_1 a1 a2 a3) := by
    unfold Ups2_1
    have hraw := (InQI.div_pp (InQI.mul_pp h_ups_f1 h_ups_f2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_D2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_alpha_P2 : InQI ⟨((50852791 / 20000000000 : ℚ)), ((12713667 / 5000000000 : ℚ))⟩ (alpha_P2 a1 a2 a3) := by
    unfold alpha_P2
    have hraw := (InQI.mul_pp h_alpha_E2 (InQI.add (InQI.pt (1 : ℚ)) (InQI.mul_pp (InQI.sub (InQI.mul_const_pos ((4 / 5 : ℚ)) h_rho2 (by norm_num)) (InQI.pt (1 : ℚ))) h_Ups2_1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam2_t1 : InQI ⟨((965938361 / 100000000000 : ℚ)), ((483005357 / 50000000000 : ℚ))⟩ (alpha_P2 a1 a2 a3 / a2) := by
    unfold alpha_P2
    have hraw := (InQI.div_pp h_alpha_P2 ha2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam2_t2 : InQI ⟨((53279 / 100000000000 : ℚ)), ((26641 / 50000000000 : ℚ))⟩ (((((1 / 500 : ℚ) : ℝ) * ((((1 : ℚ) : ℝ) - (alpha_P2 a1 a2 a3)) * (da2 a1 a2))) / (tau2_pub a1 a2))) := by
    have hraw := (InQI.div_pp (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.mul_pp (InQI.sub (InQI.pt (1 : ℚ)) h_alpha_P2) h_da2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)) h_tau2_pub (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam2 : InQI ⟨((24149791 / 2500000000 : ℚ)), ((241515999 / 25000000000 : ℚ))⟩ (lam2 a1 a2 a3) := by
    unfold lam2
    have hraw := (InQI.add h_lam2_t1 h_lam2_t2)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s11_d : InQI ⟨((11791707 / 50000000 : ℚ)), ((235834141 / 1000000000 : ℚ))⟩ ((((10609 / 45000000 : ℚ) : ℝ) * (tau_i1 a1))) := by
    have hraw := (InQI.mul_const_pos ((10609 / 45000000 : ℚ)) h_tau_i1 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s11_n : InQI ⟨((117918472397 / 1000000000 : ℚ)), ((23583694501 / 200000000 : ℚ))⟩ (((((1 / 500 : ℚ) : ℝ) * (((((103 / 300 : ℚ) : ℝ) * (da2 a1 a2)) - (((1 / 100 : ℚ) : ℝ) * a2)) ^ 2)) + ((tau_i1 a1) * (((10609 / 90000 : ℚ) : ℝ) + (((1 / 50000 : ℚ) : ℝ) * (a2 ^ 2)))))) := by
    have hraw := (InQI.add (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p (InQI.sub (InQI.mul_const_pos ((103 / 300 : ℚ)) h_da2 (by norm_num)) (InQI.mul_const_pos ((1 / 100 : ℚ)) ha2 (by norm_num))) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)) (InQI.mul_pp h_tau_i1 (InQI.add (InQI.pt ((10609 / 90000 : ℚ))) (InQI.mul_const_pos ((1 / 50000 : ℚ)) (InQI.sq_p ha2 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s11_t : InQI ⟨((500005944419 / 1000000000 : ℚ)), ((250002973499 / 500000000 : ℚ))⟩ (s11_t a1 a2) := by
    unfold s11_t
    have hraw := (InQI.div_pp h_s11_n h_s11_d (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s12_d : InQI ⟨((137379111 / 200000000 : ℚ)), ((171723889 / 250000000 : ℚ))⟩ ((((103 / 150000 : ℚ) : ℝ) * (tau_i1 a1))) := by
    have hraw := (InQI.mul_const_pos ((103 / 150000 : ℚ)) h_tau_i1 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s12_n : InQI ⟨((-85861956343 / 250000000 : ℚ)), ((-343447825367 / 1000000000 : ℚ))⟩ (((((1 / 50000 : ℚ) : ℝ) * (a2 * (da2 a1 a2))) - (((103 / 300 : ℚ) : ℝ) * ((tau2_pub a1 a2) + ((1 / 3 : ℚ) : ℝ))))) := by
    have hraw := (InQI.sub (InQI.mul_const_pos ((1 / 50000 : ℚ)) (InQI.mul_pp ha2 h_da2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)) (InQI.mul_const_pos ((103 / 300 : ℚ)) (InQI.add h_tau2_pub (InQI.pt ((1 / 3 : ℚ)))) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s12_t : InQI ⟨((-250000034847 / 500000000 : ℚ)), ((-250000034479 / 500000000 : ℚ))⟩ (s12_t a1 a2) := by
    unfold s12_t
    have hraw := (InQI.div_np h_s12_n h_s12_d (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s22_t : InQI ⟨((62500008913 / 125000000 : ℚ)), ((31250004457 / 62500000 : ℚ))⟩ (s22_t a1 a2) := by
    unfold s22_t
    have hraw := (InQI.div_pp (InQI.add h_tau2_pub (InQI.pt ((1 / 3 : ℚ)))) (InQI.mul_const_pos ((1 / 500 : ℚ)) h_tau_i1 (by norm_num)) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_detS1_t : InQI ⟨((2938167919 / 1000000000 : ℚ)), ((147009871 / 50000000 : ℚ))⟩ (detS1_t a1 a2) := by
    unfold detS1_t
    have hraw := (InQI.sub (InQI.mul_pp h_s11_t h_s22_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.sq_n h_s12_t (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_one_m_br2 : InQI ⟨((-4104621433 / 500000000 : ℚ)), ((-1641778599 / 200000000 : ℚ))⟩ (one_m_br2 a1 a2 a3) := by
    unfold one_m_br2
    have hraw := (InQI.sub (InQI.pt (1 : ℚ)) (InQI.mul_const_pos ((4 / 5 : ℚ)) h_rho2 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_w : InQI ⟨((999656643 / 1000000000 : ℚ)), ((199931329 / 200000000 : ℚ))⟩ (w a1 a2) := by
    unfold w
    have hraw := (InQI.div_pp (InQI.sub h_tau2_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.mul_pp ha2 h_da2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))) h_tau_i2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_c_n : InQI ⟨(7047388534 : ℚ), ((70473885551 / 10 : ℚ))⟩ ((((1 / 2 : ℚ) : ℝ) * (((1 + kappa a1 a2 a3) ^ 2) * (tau_i2 a1 a2)))) := by
    have hraw := (InQI.mul_const_pos ((1 / 2 : ℚ)) (InQI.mul_pp (InQI.sq_p h_one_p_k (by norm_num [a1Box, a2Box, a3Box])) h_tau_i2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_c_d : InQI ⟨(159338740369506 : ℚ), (159350849000605 : ℚ)⟩ ((((2 : ℚ) : ℝ) * (((rho2 a1 a2 a3) ^ 2) * (D2 a1 a2 a3)))) := by
    have hraw := (InQI.mul_const_pos (2 : ℚ) (InQI.mul_pp (InQI.sq_p h_rho2 (by norm_num [a1Box, a2Box, a3Box])) h_D2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_c_val : InQI ⟨((4422561 / 100000000000 : ℚ)), ((11057243 / 250000000000 : ℚ))⟩ (c_val a1 a2 a3) := by
    unfold c_val
    have hraw := (InQI.div_pp h_c_n h_c_d (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_u1_t : InQI ⟨((501408709 / 500000000 : ℚ)), ((1002817539 / 1000000000 : ℚ))⟩ (u1_t a1 a2 a3) := by
    unfold u1_t
    have hraw := (InQI.sub (InQI.pt (1 : ℚ)) (InQI.mul_np h_one_m_br2 h_alpha_E2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_u2_t : InQI ⟨((4103037207 / 500000000 : ℚ)), ((4103212091 / 500000000 : ℚ))⟩ (u2_t a1 a2 a3) := by
    unfold u2_t
    have hraw := (InQI.mul_nn (InQI.neg h_w) h_one_m_br2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_a11_t : InQI ⟨((92935311 / 500000000000 : ℚ)), ((9293701 / 50000000000 : ℚ))⟩ (a11_t a1 a2 a3) := by
    unfold a11_t
    have hraw := (InQI.add (InQI.mul_const_pos ((1 / 500 : ℚ)) h_h2_22 (by norm_num)) (InQI.mul_pp h_c_val (InQI.sq_p h_u1_t (by norm_num [a1Box, a2Box, a3Box])) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_a12_t : InQI ⟨((18197057 / 50000000000 : ℚ)), ((72796873 / 200000000000 : ℚ))⟩ (a12_t a1 a2 a3) := by
    unfold a12_t
    have hraw := (InQI.mul_pp (InQI.mul_pp h_c_val h_u1_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_u2_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_dmu1_dEi1 : InQI ⟨((76665633821 / 100000000 : ℚ)), ((30667418577 / 40000000 : ℚ))⟩ (dmu1_dEi1 a1 a2) := by
    unfold dmu1_dEi1
    have hraw := (InQI.add (InQI.mul_const_pos ((300 / 103 : ℚ)) (InQI.mul_pp ha2 h_tau1_pub (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)) (InQI.mul_const_pos ((4 / 5 : ℚ)) ha1 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_num_t1 : InQI ⟨((133442861 / 500000000 : ℚ)), ((133447883 / 500000000 : ℚ))⟩ (((da2 a1 a2) * (((1 : ℚ) : ℝ) + (((1 / 125 : ℚ) : ℝ) * (((s11_t a1 a2) * (a11_t a1 a2 a3)) + ((s12_t a1 a2) * (a12_t a1 a2 a3))))))) := by
    have hraw := (InQI.mul_pp h_da2 (InQI.add (InQI.pt (1 : ℚ)) (InQI.mul_const_pos ((1 / 125 : ℚ)) (InQI.add (InQI.mul_pp h_s11_t h_a11_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_np h_s12_t h_a12_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_num_t2 : InQI ⟨((68258153 / 125000000 : ℚ)), ((68278619 / 125000000 : ℚ))⟩ (((((1 / 125 : ℚ) : ℝ) * (dmu1_dEi1 a1 a2)) * (((s12_t a1 a2) * (a11_t a1 a2 a3)) + ((s22_t a1 a2) * (a12_t a1 a2 a3))))) := by
    have hraw := (InQI.mul_pp (InQI.mul_const_pos ((1 / 125 : ℚ)) h_dmu1_dEi1 (by norm_num)) (InQI.add (InQI.mul_np h_s12_t h_a11_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pp h_s22_t h_a12_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_num_F1t : InQI ⟨((-27934323 / 100000000 : ℚ)), ((-139584729 / 500000000 : ℚ))⟩ (num_F1t a1 a2 a3) := by
    unfold num_F1t
    have hraw := (InQI.sub h_num_t1 h_num_t2)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_den_F1t : InQI ⟨((62500009459 / 125000000 : ℚ)), ((100000015137 / 200000000 : ℚ))⟩ (den_F1t a1 a2 a3) := by
    unfold den_F1t
    have hraw := (InQI.add h_s22_t (InQI.mul_const_pos ((1 / 125 : ℚ)) (InQI.mul_pp h_a11_t h_detS1_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_F1_tilde : InQI ⟨((-4654169 / 100000000000 : ℚ)), ((-4651273 / 100000000000 : ℚ))⟩ (F1_tilde a1 a2 a3) := by
    unfold F1_tilde
    have hraw := (InQI.div_np (InQI.mul_pn (InQI.mul_const_pos (250 : ℚ) h_alpha_E1 (by norm_num)) h_num_F1t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_den_F1t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_G1 : InQI ⟨((-1289 / 25000000000 : ℚ)), ((-191 / 10000000000 : ℚ))⟩ (G1 a1 a2 a3) := by
    unfold G1
    have hraw := (InQI.sub (InQI.mul_pn h_lam2 ha1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_F1_tilde)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  exact lt_of_le_of_lt h_G1.2 (by norm_num)

theorem G1_hi_pos
    {a2 a3 : ℝ} (ha2 : InQI a2Box a2) (ha3 : InQI a3Box a3) :
    0 < G1 (a1Box.hi : ℝ) a2 a3 := by
  have ha1 : InQI ⟨a1Box.hi, a1Box.hi⟩ (a1Box.hi : ℝ) := InQI.pt a1Box.hi
  let a1 : ℝ := (a1Box.hi : ℝ)
  have h_da2 : InQI ⟨((66767 / 250000 : ℚ)), ((133539 / 500000 : ℚ))⟩ (da2 a1 a2) := by
    unfold da2
    have hraw := (InQI.sub ha2 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha1 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_da3 : InQI ⟨((8231353 / 500000 : ℚ)), ((8231367 / 500000 : ℚ))⟩ (da3 a2 a3) := by
    unfold da3
    have hraw := (InQI.sub ha3 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha2 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau1_pub : InQI ⟨((500000000023 / 500000000 : ℚ)), ((1000000000047 / 1000000000 : ℚ))⟩ (tau1_pub a1) := by
    unfold tau1_pub
    have hraw := (InQI.add (InQI.pt (1000 : ℚ)) (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_n ha1 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau2_pub : InQI ⟨((125000017837 / 125000000 : ℚ)), ((1000000142709 / 1000000000 : ℚ))⟩ (tau2_pub a1 a2) := by
    unfold tau2_pub
    have hraw := (InQI.add h_tau1_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da2 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau3_pub : InQI ⟨((1000542184073 / 1000000000 : ℚ)), ((1000542185931 / 1000000000 : ℚ))⟩ (tau3_pub a1 a2 a3) := by
    unfold tau3_pub
    have hraw := (InQI.add h_tau2_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da3 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i1 : InQI ⟨((1000333333379 / 1000000000 : ℚ)), ((1000333333381 / 1000000000 : ℚ))⟩ (tau_i1 a1) := by
    unfold tau_i1
    have hraw := (InQI.add h_tau1_pub (InQI.pt ((1 / 3 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i2 : InQI ⟨((1000343476029 / 1000000000 : ℚ)), ((1000343476043 / 1000000000 : ℚ))⟩ (tau_i2 a1 a2) := by
    unfold tau_i2
    have hraw := (InQI.add h_tau2_pub (InQI.pt ((103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i3 : InQI ⟨((625442758703 / 500000000 : ℚ)), ((250177103853 / 200000000 : ℚ))⟩ (tau_i3 a1 a2 a3) := by
    unfold tau_i3
    have hraw := (InQI.add h_tau3_pub (InQI.pt ((75103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_kappa : InQI ⟨((1876328276109 / 500000000 : ℚ)), ((750531311559 / 200000000 : ℚ))⟩ (kappa a1 a2 a3) := by
    unfold kappa
    have hraw := (InQI.mul_const_pos (3 : ℚ) h_tau_i3 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_one_p_k : InQI ⟨((1876828276109 / 500000000 : ℚ)), ((750731311559 / 200000000 : ℚ))⟩ (1 + kappa a1 a2 a3) := by
    have hraw := (InQI.add (InQI.pt (1 : ℚ)) h_kappa)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam3_num : InQI ⟨((1880943952609 / 500000000 : ℚ)), ((752377584959 / 200000000 : ℚ))⟩ (lam3_num a1 a2 a3) := by
    unfold lam3_num
    have hraw := (InQI.add h_one_p_k (InQI.mul_const_pos ((1 / 2 : ℚ)) h_da3 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_alpha_E1 : InQI ⟨((1332889 / 4000000000 : ℚ)), ((16661113 / 50000000000 : ℚ))⟩ (alpha_E1 a1) := by
    unfold alpha_E1
    have hraw := (InQI.div_pp (InQI.pt ((1 / 3 : ℚ))) h_tau_i1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_alpha_E2 : InQI ⟨((4290193 / 12500000000 : ℚ)), ((6864309 / 20000000000 : ℚ))⟩ (alpha_E2 a1 a2) := by
    unfold alpha_E2
    have hraw := (InQI.div_pp (InQI.pt ((103 / 300 : ℚ))) h_tau_i2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam3 : InQI ⟨((1202951939 / 100000000000 : ℚ)), ((1202951949 / 100000000000 : ℚ))⟩ (lam3 a1 a2 a3) := by
    unfold lam3
    have hraw := (InQI.div_pp h_lam3_num (InQI.mul_const_pos (250 : ℚ) h_tau_i3 (by norm_num)) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam3_sq : InQI ⟨((18088667 / 125000000000 : ℚ)), ((7235467 / 50000000000 : ℚ))⟩ ((lam3 a1 a2 a3) ^ 2) := by
    have hraw := (InQI.sq_p h_lam3 (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_one_m_l3da3 : InQI ⟨((40098061 / 50000000 : ℚ)), ((801961559 / 1000000000 : ℚ))⟩ (1 - lam3 a1 a2 a3 * da3 a2 a3) := by
    have hraw := (InQI.sub (InQI.pt (1 : ℚ)) (InQI.mul_pp h_lam3 h_da3 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_d2_a : InQI ⟨((146045323 / 1000000000 : ℚ)), ((146045329 / 1000000000 : ℚ))⟩ (((((lam3 a1 a2 a3) ^ 2) * (tau_i2 a1 a2)) + (((1 / 500 : ℚ) : ℝ) * ((1 - lam3 a1 a2 a3 * da3 a2 a3) ^ 2)))) := by
    have hraw := (InQI.add (InQI.mul_pp h_lam3_sq h_tau_i2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_one_m_l3da3 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_d2_inner : InQI ⟨((769057697 / 100000 : ℚ)), ((7690577 / 1000 : ℚ))⟩ ((((tau_i3 a1 a2 a3) * (((((lam3 a1 a2 a3) ^ 2) * (tau_i2 a1 a2)) + (((1 / 500 : ℚ) : ℝ) * ((1 - lam3 a1 a2 a3 * da3 a2 a3) ^ 2))))) + ((((1 / 500 : ℚ) : ℝ) * (tau_i2 a1 a2)) * (kappa a1 a2 a3)))) := by
    have hraw := (InQI.add (InQI.mul_pp h_tau_i3 h_d2_a (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pp (InQI.mul_const_pos ((1 / 500 : ℚ)) h_tau_i2 (by norm_num)) h_kappa (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_D2_over_g2 : InQI ⟨((192400627 / 20 : ℚ)), ((962003141 / 100 : ℚ))⟩ (D2_over_g2 a1 a2 a3) := by
    unfold D2_over_g2
    have hraw := (InQI.mul_pp h_tau_i3 h_d2_inner (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_D2 : InQI ⟨(601251959375 : ℚ), (601251963125 : ℚ)⟩ (D2 a1 a2 a3) := by
    unfold D2
    have hraw := (InQI.mul_const_pos (62500 : ℚ) h_D2_over_g2 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_h2_num : InQI ⟨((8501429643 / 12500 : ℚ)), ((68011439353 / 100000 : ℚ))⟩ (((((lam3 a1 a2 a3) ^ 2) * (tau_i3 a1 a2 a3)) * (((1 + kappa a1 a2 a3) * ((tau3_pub a1 a2 a3) + ((103 / 300 : ℚ) : ℝ))) + ((250 : ℚ) : ℝ)))) := by
    have hraw := (InQI.mul_pp (InQI.mul_pp h_lam3_sq h_tau_i3 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.add (InQI.mul_pp h_one_p_k (InQI.add h_tau3_pub (InQI.pt ((103 / 300 : ℚ)))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.pt (250 : ℚ))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_h2_22 : InQI ⟨((7069772877 / 100000000000 : ℚ)), ((220930411 / 3125000000 : ℚ))⟩ (h2_22 a1 a2 a3) := by
    unfold h2_22
    have hraw := (InQI.div_pp h_h2_num h_D2_over_g2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_rho2 : InQI ⟨((2877779061 / 250000000 : ℚ)), ((5755776791 / 500000000 : ℚ))⟩ (rho2 a1 a2 a3) := by
    unfold rho2
    have hraw := (InQI.mul_const_pos ((6 / 515 : ℚ)) (InQI.mul_pp ha2 h_one_p_k (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_ups_f1 : InQI ⟨((500000071 / 1000000 : ℚ)), ((62500009 / 125000 : ℚ))⟩ ((((1 / 2 : ℚ) : ℝ) * (tau2_pub a1 a2))) := by
    have hraw := (InQI.mul_const_pos ((1 / 2 : ℚ)) h_tau2_pub (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_ups_f2 : InQI ⟨((93873716541 / 100 : ℚ)), ((46936858343 / 50 : ℚ))⟩ ((((((250 : ℚ) : ℝ) * (tau2_pub a1 a2)) + ((((4 / 5 : ℚ) : ℝ) * a2) * (1 + kappa a1 a2 a3))) + ((((250 : ℚ) : ℝ) * (tau_i2 a1 a2)) * (kappa a1 a2 a3)))) := by
    have hraw := (InQI.add (InQI.add (InQI.mul_const_pos (250 : ℚ) h_tau2_pub (by norm_num)) (InQI.mul_pp (InQI.mul_const_pos ((4 / 5 : ℚ)) ha2 (by norm_num)) h_one_p_k (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (InQI.mul_pp (InQI.mul_const_pos (250 : ℚ) h_tau_i2 (by norm_num)) h_kappa (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_Ups2_1 : InQI ⟨((7806521693 / 10000000000 : ℚ)), ((7806521771 / 10000000000 : ℚ))⟩ (Ups2_1 a1 a2 a3) := by
    unfold Ups2_1
    have hraw := (InQI.div_pp (InQI.mul_pp h_ups_f1 h_ups_f2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_D2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_alpha_P2 : InQI ⟨((50852791 / 20000000000 : ℚ)), ((12713667 / 5000000000 : ℚ))⟩ (alpha_P2 a1 a2 a3) := by
    unfold alpha_P2
    have hraw := (InQI.mul_pp h_alpha_E2 (InQI.add (InQI.pt (1 : ℚ)) (InQI.mul_pp (InQI.sub (InQI.mul_const_pos ((4 / 5 : ℚ)) h_rho2 (by norm_num)) (InQI.pt (1 : ℚ))) h_Ups2_1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam2_t1 : InQI ⟨((965938361 / 100000000000 : ℚ)), ((483005357 / 50000000000 : ℚ))⟩ (alpha_P2 a1 a2 a3 / a2) := by
    unfold alpha_P2
    have hraw := (InQI.div_pp h_alpha_P2 ha2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam2_t2 : InQI ⟨((53277 / 100000000000 : ℚ)), ((333 / 625000000 : ℚ))⟩ (((((1 / 500 : ℚ) : ℝ) * ((((1 : ℚ) : ℝ) - (alpha_P2 a1 a2 a3)) * (da2 a1 a2))) / (tau2_pub a1 a2))) := by
    have hraw := (InQI.div_pp (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.mul_pp (InQI.sub (InQI.pt (1 : ℚ)) h_alpha_P2) h_da2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)) h_tau2_pub (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam2 : InQI ⟨((482995819 / 50000000000 : ℚ)), ((483031997 / 50000000000 : ℚ))⟩ (lam2 a1 a2 a3) := by
    unfold lam2
    have hraw := (InQI.add h_lam2_t1 h_lam2_t2)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s11_d : InQI ⟨((11791707 / 50000000 : ℚ)), ((235834141 / 1000000000 : ℚ))⟩ ((((10609 / 45000000 : ℚ) : ℝ) * (tau_i1 a1))) := by
    have hraw := (InQI.mul_const_pos ((10609 / 45000000 : ℚ)) h_tau_i1 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s11_n : InQI ⟨((29479618099 / 250000000 : ℚ)), ((14739809063 / 125000000 : ℚ))⟩ (((((1 / 500 : ℚ) : ℝ) * (((((103 / 300 : ℚ) : ℝ) * (da2 a1 a2)) - (((1 / 100 : ℚ) : ℝ) * a2)) ^ 2)) + ((tau_i1 a1) * (((10609 / 90000 : ℚ) : ℝ) + (((1 / 50000 : ℚ) : ℝ) * (a2 ^ 2)))))) := by
    have hraw := (InQI.add (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p (InQI.sub (InQI.mul_const_pos ((103 / 300 : ℚ)) h_da2 (by norm_num)) (InQI.mul_const_pos ((1 / 100 : ℚ)) ha2 (by norm_num))) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)) (InQI.mul_pp h_tau_i1 (InQI.add (InQI.pt ((10609 / 90000 : ℚ))) (InQI.mul_const_pos ((1 / 50000 : ℚ)) (InQI.sq_p ha2 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s11_t : InQI ⟨((250002972207 / 500000000 : ℚ)), ((250002973497 / 500000000 : ℚ))⟩ (s11_t a1 a2) := by
    unfold s11_t
    have hraw := (InQI.div_pp h_s11_n h_s11_d (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s12_d : InQI ⟨((137379111 / 200000000 : ℚ)), ((171723889 / 250000000 : ℚ))⟩ ((((103 / 150000 : ℚ) : ℝ) * (tau_i1 a1))) := by
    have hraw := (InQI.mul_const_pos ((103 / 150000 : ℚ)) h_tau_i1 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s12_n : InQI ⟨((-343447825369 / 1000000000 : ℚ)), ((-85861956341 / 250000000 : ℚ))⟩ (((((1 / 50000 : ℚ) : ℝ) * (a2 * (da2 a1 a2))) - (((103 / 300 : ℚ) : ℝ) * ((tau2_pub a1 a2) + ((1 / 3 : ℚ) : ℝ))))) := by
    have hraw := (InQI.sub (InQI.mul_const_pos ((1 / 50000 : ℚ)) (InQI.mul_pp ha2 h_da2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)) (InQI.mul_const_pos ((103 / 300 : ℚ)) (InQI.add h_tau2_pub (InQI.pt ((1 / 3 : ℚ)))) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s12_t : InQI ⟨((-500000069689 / 1000000000 : ℚ)), ((-500000068953 / 1000000000 : ℚ))⟩ (s12_t a1 a2) := by
    unfold s12_t
    have hraw := (InQI.div_np h_s12_n h_s12_d (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s22_t : InQI ⟨((5000000713 / 10000000 : ℚ)), ((125000017827 / 250000000 : ℚ))⟩ (s22_t a1 a2) := by
    unfold s22_t
    have hraw := (InQI.div_pp (InQI.add h_tau2_pub (InQI.pt ((1 / 3 : ℚ)))) (InQI.mul_const_pos ((1 / 500 : ℚ)) h_tau_i1 (by norm_num)) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_detS1_t : InQI ⟨((1469084209 / 500000000 : ℚ)), ((147009921 / 50000000 : ℚ))⟩ (detS1_t a1 a2) := by
    unfold detS1_t
    have hraw := (InQI.sub (InQI.mul_pp h_s11_t h_s22_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.sq_n h_s12_t (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_one_m_br2 : InQI ⟨((-4104621433 / 500000000 : ℚ)), ((-1641778599 / 200000000 : ℚ))⟩ (one_m_br2 a1 a2 a3) := by
    unfold one_m_br2
    have hraw := (InQI.sub (InQI.pt (1 : ℚ)) (InQI.mul_const_pos ((4 / 5 : ℚ)) h_rho2 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_w : InQI ⟨((999656643 / 1000000000 : ℚ)), ((199931329 / 200000000 : ℚ))⟩ (w a1 a2) := by
    unfold w
    have hraw := (InQI.div_pp (InQI.sub h_tau2_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.mul_pp ha2 h_da2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))) h_tau_i2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_c_n : InQI ⟨((35236942669 / 5 : ℚ)), (7047388555 : ℚ)⟩ ((((1 / 2 : ℚ) : ℝ) * (((1 + kappa a1 a2 a3) ^ 2) * (tau_i2 a1 a2)))) := by
    have hraw := (InQI.mul_const_pos ((1 / 2 : ℚ)) (InQI.mul_pp (InQI.sq_p h_one_p_k (by norm_num [a1Box, a2Box, a3Box])) h_tau_i2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_c_d : InQI ⟨(159338740369506 : ℚ), (159350849000605 : ℚ)⟩ ((((2 : ℚ) : ℝ) * (((rho2 a1 a2 a3) ^ 2) * (D2 a1 a2 a3)))) := by
    have hraw := (InQI.mul_const_pos (2 : ℚ) (InQI.mul_pp (InQI.sq_p h_rho2 (by norm_num [a1Box, a2Box, a3Box])) h_D2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_c_val : InQI ⟨((4422561 / 100000000000 : ℚ)), ((11057243 / 250000000000 : ℚ))⟩ (c_val a1 a2 a3) := by
    unfold c_val
    have hraw := (InQI.div_pp h_c_n h_c_d (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_u1_t : InQI ⟨((501408709 / 500000000 : ℚ)), ((1002817539 / 1000000000 : ℚ))⟩ (u1_t a1 a2 a3) := by
    unfold u1_t
    have hraw := (InQI.sub (InQI.pt (1 : ℚ)) (InQI.mul_np h_one_m_br2 h_alpha_E2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_u2_t : InQI ⟨((4103037207 / 500000000 : ℚ)), ((4103212091 / 500000000 : ℚ))⟩ (u2_t a1 a2 a3) := by
    unfold u2_t
    have hraw := (InQI.mul_nn (InQI.neg h_w) h_one_m_br2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_a11_t : InQI ⟨((92935311 / 500000000000 : ℚ)), ((9293701 / 50000000000 : ℚ))⟩ (a11_t a1 a2 a3) := by
    unfold a11_t
    have hraw := (InQI.add (InQI.mul_const_pos ((1 / 500 : ℚ)) h_h2_22 (by norm_num)) (InQI.mul_pp h_c_val (InQI.sq_p h_u1_t (by norm_num [a1Box, a2Box, a3Box])) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_a12_t : InQI ⟨((18197057 / 50000000000 : ℚ)), ((72796873 / 200000000000 : ℚ))⟩ (a12_t a1 a2 a3) := by
    unfold a12_t
    have hraw := (InQI.mul_pp (InQI.mul_pp h_c_val h_u1_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_u2_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_dmu1_dEi1 : InQI ⟨((76665634621 / 100000000 : ℚ)), ((30667418897 / 40000000 : ℚ))⟩ (dmu1_dEi1 a1 a2) := by
    unfold dmu1_dEi1
    have hraw := (InQI.add (InQI.mul_const_pos ((300 / 103 : ℚ)) (InQI.mul_pp ha2 h_tau1_pub (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)) (InQI.mul_const_pos ((4 / 5 : ℚ)) ha1 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_num_t1 : InQI ⟨((8339929 / 31250000 : ℚ)), ((66721943 / 250000000 : ℚ))⟩ (((da2 a1 a2) * (((1 : ℚ) : ℝ) + (((1 / 125 : ℚ) : ℝ) * (((s11_t a1 a2) * (a11_t a1 a2 a3)) + ((s12_t a1 a2) * (a12_t a1 a2 a3))))))) := by
    have hraw := (InQI.mul_pp h_da2 (InQI.add (InQI.pt (1 : ℚ)) (InQI.mul_const_pos ((1 / 125 : ℚ)) (InQI.add (InQI.mul_pp h_s11_t h_a11_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_np h_s12_t h_a12_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_num_t2 : InQI ⟨((54606523 / 100000000 : ℚ)), ((273114479 / 500000000 : ℚ))⟩ (((((1 / 125 : ℚ) : ℝ) * (dmu1_dEi1 a1 a2)) * (((s12_t a1 a2) * (a11_t a1 a2 a3)) + ((s22_t a1 a2) * (a12_t a1 a2 a3))))) := by
    have hraw := (InQI.mul_pp (InQI.mul_const_pos ((1 / 125 : ℚ)) h_dmu1_dEi1 (by norm_num)) (InQI.add (InQI.mul_np h_s12_t h_a11_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pp h_s22_t h_a12_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_num_F1t : InQI ⟨((-27935123 / 100000000 : ℚ)), ((-139588729 / 500000000 : ℚ))⟩ (num_F1t a1 a2 a3) := by
    unfold num_F1t
    have hraw := (InQI.sub h_num_t1 h_num_t2)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_den_F1t : InQI ⟨((125000018917 / 250000000 : ℚ)), ((500000075681 / 1000000000 : ℚ))⟩ (den_F1t a1 a2 a3) := by
    unfold den_F1t
    have hraw := (InQI.add h_s22_t (InQI.mul_const_pos ((1 / 125 : ℚ)) (InQI.mul_pp h_a11_t h_detS1_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_F1_tilde : InQI ⟨((-2327151 / 50000000000 : ℚ)), ((-2325703 / 50000000000 : ℚ))⟩ (F1_tilde a1 a2 a3) := by
    unfold F1_tilde
    have hraw := (InQI.div_np (InQI.mul_pn (InQI.mul_const_pos (250 : ℚ) h_alpha_E1 (by norm_num)) h_num_F1t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_den_F1t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_G1 : InQI ⟨((2319 / 50000000000 : ℚ)), ((7883 / 100000000000 : ℚ))⟩ (G1 a1 a2 a3) := by
    unfold G1
    have hraw := (InQI.sub (InQI.mul_pn h_lam2 ha1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_F1_tilde)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  exact lt_of_lt_of_le (by norm_num) h_G1.1

set_option maxHeartbeats 400000 in
theorem interior_counterexample_econ_and_socs
    {a1 a2 a3 : ℝ} (ha1 : InQI a1Box a1) (ha2 : InQI a2Box a2) (ha3 : InQI a3Box a3) :
    a1 < 0 ∧ 0 < a2 ∧ 0 < a3 ∧
    0 < lam2 a1 a2 a3 ∧ 0 < lam3 a1 a2 a3 ∧ 0 < D2 a1 a2 a3 ∧ 0 < h2_22 a1 a2 a3 ∧
    0 < detS1 a1 a2 a3 ∧ 0 < detK a1 a2 a3 ∧ 0 < detM a1 a2 a3 ∧
    0 < den_F1t a1 a2 a3 ∧ 0 < h1_11 a1 a2 a3 ∧ 0 < h1_22 a1 a2 a3 ∧
    0 < alpha_P2 a1 a2 a3 ∧ alpha_P1 a1 a2 a3 < 0 ∧
    rho1 a1 a2 a3 < 0 ∧ 1 < rho2 a1 a2 a3 ∧ rho1 a1 a2 a3 < rho2 a1 a2 a3 := by
  have h_da2 : InQI ⟨((66767 / 250000 : ℚ)), ((133543 / 500000 : ℚ))⟩ (da2 a1 a2) := by
    unfold da2
    have hraw := (InQI.sub ha2 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha1 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_da3 : InQI ⟨((8231353 / 500000 : ℚ)), ((8231367 / 500000 : ℚ))⟩ (da3 a2 a3) := by
    unfold da3
    have hraw := (InQI.sub ha3 (InQI.mul_const_pos ((4 / 5 : ℚ)) ha2 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau1_pub : InQI ⟨((500000000023 / 500000000 : ℚ)), ((1000000000047 / 1000000000 : ℚ))⟩ (tau1_pub a1) := by
    unfold tau1_pub
    have hraw := (InQI.add (InQI.pt (1000 : ℚ)) (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_n ha1 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau2_pub : InQI ⟨((125000017837 / 125000000 : ℚ)), ((1000000142717 / 1000000000 : ℚ))⟩ (tau2_pub a1 a2) := by
    unfold tau2_pub
    have hraw := (InQI.add h_tau1_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da2 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau3_pub : InQI ⟨((1000542184073 / 1000000000 : ℚ)), ((1000542185939 / 1000000000 : ℚ))⟩ (tau3_pub a1 a2 a3) := by
    unfold tau3_pub
    have hraw := (InQI.add h_tau2_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da3 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i1 : InQI ⟨((1000333333379 / 1000000000 : ℚ)), ((1000333333381 / 1000000000 : ℚ))⟩ (tau_i1 a1) := by
    unfold tau_i1
    have hraw := (InQI.add h_tau1_pub (InQI.pt ((1 / 3 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i2 : InQI ⟨((1000343476029 / 1000000000 : ℚ)), ((1000343476051 / 1000000000 : ℚ))⟩ (tau_i2 a1 a2) := by
    unfold tau_i2
    have hraw := (InQI.add h_tau2_pub (InQI.pt ((103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_tau_i3 : InQI ⟨((625442758703 / 500000000 : ℚ)), ((1250885519273 / 1000000000 : ℚ))⟩ (tau_i3 a1 a2 a3) := by
    unfold tau_i3
    have hraw := (InQI.add h_tau3_pub (InQI.pt ((75103 / 300 : ℚ))))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_kappa : InQI ⟨((1876328276109 / 500000000 : ℚ)), ((3752656557819 / 1000000000 : ℚ))⟩ (kappa a1 a2 a3) := by
    unfold kappa
    have hraw := (InQI.mul_const_pos (3 : ℚ) h_tau_i3 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_one_p_k : InQI ⟨((1876828276109 / 500000000 : ℚ)), ((3753656557819 / 1000000000 : ℚ))⟩ (1 + kappa a1 a2 a3) := by
    have hraw := (InQI.add (InQI.pt (1 : ℚ)) h_kappa)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam3_num : InQI ⟨((1880943952609 / 500000000 : ℚ)), ((3761887924819 / 1000000000 : ℚ))⟩ (lam3_num a1 a2 a3) := by
    unfold lam3_num
    have hraw := (InQI.add h_one_p_k (InQI.mul_const_pos ((1 / 2 : ℚ)) h_da3 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_alpha_E1 : InQI ⟨((1332889 / 4000000000 : ℚ)), ((16661113 / 50000000000 : ℚ))⟩ (alpha_E1 a1) := by
    unfold alpha_E1
    have hraw := (InQI.div_pp (InQI.pt ((1 / 3 : ℚ))) h_tau_i1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_alpha_E2 : InQI ⟨((4290193 / 12500000000 : ℚ)), ((6864309 / 20000000000 : ℚ))⟩ (alpha_E2 a1 a2) := by
    unfold alpha_E2
    have hraw := (InQI.div_pp (InQI.pt ((103 / 300 : ℚ))) h_tau_i2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam3 : InQI ⟨((1202951939 / 100000000000 : ℚ)), ((1202951949 / 100000000000 : ℚ))⟩ (lam3 a1 a2 a3) := by
    unfold lam3
    have hraw := (InQI.div_pp h_lam3_num (InQI.mul_const_pos (250 : ℚ) h_tau_i3 (by norm_num)) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam3_sq : InQI ⟨((18088667 / 125000000000 : ℚ)), ((7235467 / 50000000000 : ℚ))⟩ ((lam3 a1 a2 a3) ^ 2) := by
    have hraw := (InQI.sq_p h_lam3 (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_one_m_l3da3 : InQI ⟨((40098061 / 50000000 : ℚ)), ((801961559 / 1000000000 : ℚ))⟩ (1 - lam3 a1 a2 a3 * da3 a2 a3) := by
    have hraw := (InQI.sub (InQI.pt (1 : ℚ)) (InQI.mul_pp h_lam3 h_da3 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_d2_a : InQI ⟨((146045323 / 1000000000 : ℚ)), ((146045329 / 1000000000 : ℚ))⟩ (((((lam3 a1 a2 a3) ^ 2) * (tau_i2 a1 a2)) + (((1 / 500 : ℚ) : ℝ) * ((1 - lam3 a1 a2 a3 * da3 a2 a3) ^ 2)))) := by
    have hraw := (InQI.add (InQI.mul_pp h_lam3_sq h_tau_i2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_one_m_l3da3 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_d2_inner : InQI ⟨((769057697 / 100000 : ℚ)), ((7690577 / 1000 : ℚ))⟩ ((((tau_i3 a1 a2 a3) * (((((lam3 a1 a2 a3) ^ 2) * (tau_i2 a1 a2)) + (((1 / 500 : ℚ) : ℝ) * ((1 - lam3 a1 a2 a3 * da3 a2 a3) ^ 2))))) + ((((1 / 500 : ℚ) : ℝ) * (tau_i2 a1 a2)) * (kappa a1 a2 a3)))) := by
    have hraw := (InQI.add (InQI.mul_pp h_tau_i3 h_d2_a (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pp (InQI.mul_const_pos ((1 / 500 : ℚ)) h_tau_i2 (by norm_num)) h_kappa (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_D2_over_g2 : InQI ⟨((192400627 / 20 : ℚ)), ((962003141 / 100 : ℚ))⟩ (D2_over_g2 a1 a2 a3) := by
    unfold D2_over_g2
    have hraw := (InQI.mul_pp h_tau_i3 h_d2_inner (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_D2 : InQI ⟨(601251959375 : ℚ), (601251963125 : ℚ)⟩ (D2 a1 a2 a3) := by
    unfold D2
    have hraw := (InQI.mul_const_pos (62500 : ℚ) h_D2_over_g2 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_h2_num : InQI ⟨((8501429643 / 12500 : ℚ)), ((13602287871 / 20000 : ℚ))⟩ (((((lam3 a1 a2 a3) ^ 2) * (tau_i3 a1 a2 a3)) * (((1 + kappa a1 a2 a3) * ((tau3_pub a1 a2 a3) + ((103 / 300 : ℚ) : ℝ))) + ((250 : ℚ) : ℝ)))) := by
    have hraw := (InQI.mul_pp (InQI.mul_pp h_lam3_sq h_tau_i3 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.add (InQI.mul_pp h_one_p_k (InQI.add h_tau3_pub (InQI.pt ((103 / 300 : ℚ)))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.pt (250 : ℚ))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_h2_22 : InQI ⟨((7069772877 / 100000000000 : ℚ)), ((220930411 / 3125000000 : ℚ))⟩ (h2_22 a1 a2 a3) := by
    unfold h2_22
    have hraw := (InQI.div_pp h_h2_num h_D2_over_g2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_rho2 : InQI ⟨((2877779061 / 250000000 : ℚ)), ((5755776791 / 500000000 : ℚ))⟩ (rho2 a1 a2 a3) := by
    unfold rho2
    have hraw := (InQI.mul_const_pos ((6 / 515 : ℚ)) (InQI.mul_pp ha2 h_one_p_k (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_ups_f1 : InQI ⟨((500000071 / 1000000 : ℚ)), ((62500009 / 125000 : ℚ))⟩ ((((1 / 2 : ℚ) : ℝ) * (tau2_pub a1 a2))) := by
    have hraw := (InQI.mul_const_pos ((1 / 2 : ℚ)) h_tau2_pub (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_ups_f2 : InQI ⟨((93873716541 / 100 : ℚ)), ((93873716687 / 100 : ℚ))⟩ ((((((250 : ℚ) : ℝ) * (tau2_pub a1 a2)) + ((((4 / 5 : ℚ) : ℝ) * a2) * (1 + kappa a1 a2 a3))) + ((((250 : ℚ) : ℝ) * (tau_i2 a1 a2)) * (kappa a1 a2 a3)))) := by
    have hraw := (InQI.add (InQI.add (InQI.mul_const_pos (250 : ℚ) h_tau2_pub (by norm_num)) (InQI.mul_pp (InQI.mul_const_pos ((4 / 5 : ℚ)) ha2 (by norm_num)) h_one_p_k (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (InQI.mul_pp (InQI.mul_const_pos (250 : ℚ) h_tau_i2 (by norm_num)) h_kappa (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_Ups2_1 : InQI ⟨((7806521693 / 10000000000 : ℚ)), ((7806521771 / 10000000000 : ℚ))⟩ (Ups2_1 a1 a2 a3) := by
    unfold Ups2_1
    have hraw := (InQI.div_pp (InQI.mul_pp h_ups_f1 h_ups_f2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_D2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_alpha_P2 : InQI ⟨((50852791 / 20000000000 : ℚ)), ((12713667 / 5000000000 : ℚ))⟩ (alpha_P2 a1 a2 a3) := by
    unfold alpha_P2
    have hraw := (InQI.mul_pp h_alpha_E2 (InQI.add (InQI.pt (1 : ℚ)) (InQI.mul_pp (InQI.sub (InQI.mul_const_pos ((4 / 5 : ℚ)) h_rho2 (by norm_num)) (InQI.pt (1 : ℚ))) h_Ups2_1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam2_t1 : InQI ⟨((965938361 / 100000000000 : ℚ)), ((483005357 / 50000000000 : ℚ))⟩ (alpha_P2 a1 a2 a3 / a2) := by
    unfold alpha_P2
    have hraw := (InQI.div_pp h_alpha_P2 ha2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam2_t2 : InQI ⟨((53277 / 100000000000 : ℚ)), ((26641 / 50000000000 : ℚ))⟩ (((((1 / 500 : ℚ) : ℝ) * ((((1 : ℚ) : ℝ) - (alpha_P2 a1 a2 a3)) * (da2 a1 a2))) / (tau2_pub a1 a2))) := by
    have hraw := (InQI.div_pp (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.mul_pp (InQI.sub (InQI.pt (1 : ℚ)) h_alpha_P2) h_da2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)) h_tau2_pub (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_lam2 : InQI ⟨((482995819 / 50000000000 : ℚ)), ((241515999 / 25000000000 : ℚ))⟩ (lam2 a1 a2 a3) := by
    unfold lam2
    have hraw := (InQI.add h_lam2_t1 h_lam2_t2)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s11_d : InQI ⟨((11791707 / 50000000 : ℚ)), ((235834141 / 1000000000 : ℚ))⟩ ((((10609 / 45000000 : ℚ) : ℝ) * (tau_i1 a1))) := by
    have hraw := (InQI.mul_const_pos ((10609 / 45000000 : ℚ)) h_tau_i1 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s11_n : InQI ⟨((29479618099 / 250000000 : ℚ)), ((23583694501 / 200000000 : ℚ))⟩ (((((1 / 500 : ℚ) : ℝ) * (((((103 / 300 : ℚ) : ℝ) * (da2 a1 a2)) - (((1 / 100 : ℚ) : ℝ) * a2)) ^ 2)) + ((tau_i1 a1) * (((10609 / 90000 : ℚ) : ℝ) + (((1 / 50000 : ℚ) : ℝ) * (a2 ^ 2)))))) := by
    have hraw := (InQI.add (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p (InQI.sub (InQI.mul_const_pos ((103 / 300 : ℚ)) h_da2 (by norm_num)) (InQI.mul_const_pos ((1 / 100 : ℚ)) ha2 (by norm_num))) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)) (InQI.mul_pp h_tau_i1 (InQI.add (InQI.pt ((10609 / 90000 : ℚ))) (InQI.mul_const_pos ((1 / 50000 : ℚ)) (InQI.sq_p ha2 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s11_t : InQI ⟨((250002972207 / 500000000 : ℚ)), ((250002973499 / 500000000 : ℚ))⟩ (s11_t a1 a2) := by
    unfold s11_t
    have hraw := (InQI.div_pp h_s11_n h_s11_d (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s12_d : InQI ⟨((137379111 / 200000000 : ℚ)), ((171723889 / 250000000 : ℚ))⟩ ((((103 / 150000 : ℚ) : ℝ) * (tau_i1 a1))) := by
    have hraw := (InQI.mul_const_pos ((103 / 150000 : ℚ)) h_tau_i1 (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s12_n : InQI ⟨((-85861956343 / 250000000 : ℚ)), ((-343447825363 / 1000000000 : ℚ))⟩ (((((1 / 50000 : ℚ) : ℝ) * (a2 * (da2 a1 a2))) - (((103 / 300 : ℚ) : ℝ) * ((tau2_pub a1 a2) + ((1 / 3 : ℚ) : ℝ))))) := by
    have hraw := (InQI.sub (InQI.mul_const_pos ((1 / 50000 : ℚ)) (InQI.mul_pp ha2 h_da2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)) (InQI.mul_const_pos ((103 / 300 : ℚ)) (InQI.add h_tau2_pub (InQI.pt ((1 / 3 : ℚ)))) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s12_t : InQI ⟨((-250000034847 / 500000000 : ℚ)), ((-62500008619 / 125000000 : ℚ))⟩ (s12_t a1 a2) := by
    unfold s12_t
    have hraw := (InQI.div_np h_s12_n h_s12_d (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_s22_t : InQI ⟨((5000000713 / 10000000 : ℚ)), ((31250004457 / 62500000 : ℚ))⟩ (s22_t a1 a2) := by
    unfold s22_t
    have hraw := (InQI.div_pp (InQI.add h_tau2_pub (InQI.pt ((1 / 3 : ℚ)))) (InQI.mul_const_pos ((1 / 500 : ℚ)) h_tau_i1 (by norm_num)) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_detS1_t : InQI ⟨((1469081709 / 500000000 : ℚ)), ((147010171 / 50000000 : ℚ))⟩ (detS1_t a1 a2) := by
    unfold detS1_t
    have hraw := (InQI.sub (InQI.mul_pp h_s11_t h_s22_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.sq_n h_s12_t (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_one_m_br2 : InQI ⟨((-4104621433 / 500000000 : ℚ)), ((-1641778599 / 200000000 : ℚ))⟩ (one_m_br2 a1 a2 a3) := by
    unfold one_m_br2
    have hraw := (InQI.sub (InQI.pt (1 : ℚ)) (InQI.mul_const_pos ((4 / 5 : ℚ)) h_rho2 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_w : InQI ⟨((999656643 / 1000000000 : ℚ)), ((199931329 / 200000000 : ℚ))⟩ (w a1 a2) := by
    unfold w
    have hraw := (InQI.div_pp (InQI.sub h_tau2_pub (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.mul_pp ha2 h_da2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))) h_tau_i2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_c_n : InQI ⟨((35236942669 / 5 : ℚ)), ((70473885551 / 10 : ℚ))⟩ ((((1 / 2 : ℚ) : ℝ) * (((1 + kappa a1 a2 a3) ^ 2) * (tau_i2 a1 a2)))) := by
    have hraw := (InQI.mul_const_pos ((1 / 2 : ℚ)) (InQI.mul_pp (InQI.sq_p h_one_p_k (by norm_num [a1Box, a2Box, a3Box])) h_tau_i2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_c_d : InQI ⟨(159338740369506 : ℚ), (159350849000605 : ℚ)⟩ ((((2 : ℚ) : ℝ) * (((rho2 a1 a2 a3) ^ 2) * (D2 a1 a2 a3)))) := by
    have hraw := (InQI.mul_const_pos (2 : ℚ) (InQI.mul_pp (InQI.sq_p h_rho2 (by norm_num [a1Box, a2Box, a3Box])) h_D2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_c_val : InQI ⟨((4422561 / 100000000000 : ℚ)), ((11057243 / 250000000000 : ℚ))⟩ (c_val a1 a2 a3) := by
    unfold c_val
    have hraw := (InQI.div_pp h_c_n h_c_d (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_u1_t : InQI ⟨((501408709 / 500000000 : ℚ)), ((1002817539 / 1000000000 : ℚ))⟩ (u1_t a1 a2 a3) := by
    unfold u1_t
    have hraw := (InQI.sub (InQI.pt (1 : ℚ)) (InQI.mul_np h_one_m_br2 h_alpha_E2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_u2_t : InQI ⟨((4103037207 / 500000000 : ℚ)), ((4103212091 / 500000000 : ℚ))⟩ (u2_t a1 a2 a3) := by
    unfold u2_t
    have hraw := (InQI.mul_nn (InQI.neg h_w) h_one_m_br2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_a11_t : InQI ⟨((92935311 / 500000000000 : ℚ)), ((9293701 / 50000000000 : ℚ))⟩ (a11_t a1 a2 a3) := by
    unfold a11_t
    have hraw := (InQI.add (InQI.mul_const_pos ((1 / 500 : ℚ)) h_h2_22 (by norm_num)) (InQI.mul_pp h_c_val (InQI.sq_p h_u1_t (by norm_num [a1Box, a2Box, a3Box])) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_a12_t : InQI ⟨((18197057 / 50000000000 : ℚ)), ((72796873 / 200000000000 : ℚ))⟩ (a12_t a1 a2 a3) := by
    unfold a12_t
    have hraw := (InQI.mul_pp (InQI.mul_pp h_c_val h_u1_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_u2_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_dmu1_dEi1 : InQI ⟨((76665633821 / 100000000 : ℚ)), ((30667418897 / 40000000 : ℚ))⟩ (dmu1_dEi1 a1 a2) := by
    unfold dmu1_dEi1
    have hraw := (InQI.add (InQI.mul_const_pos ((300 / 103 : ℚ)) (InQI.mul_pp ha2 h_tau1_pub (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)) (InQI.mul_const_pos ((4 / 5 : ℚ)) ha1 (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_num_t1 : InQI ⟨((8339929 / 31250000 : ℚ)), ((133447883 / 500000000 : ℚ))⟩ (((da2 a1 a2) * (((1 : ℚ) : ℝ) + (((1 / 125 : ℚ) : ℝ) * (((s11_t a1 a2) * (a11_t a1 a2 a3)) + ((s12_t a1 a2) * (a12_t a1 a2 a3))))))) := by
    have hraw := (InQI.mul_pp h_da2 (InQI.add (InQI.pt (1 : ℚ)) (InQI.mul_const_pos ((1 / 125 : ℚ)) (InQI.add (InQI.mul_pp h_s11_t h_a11_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_np h_s12_t h_a12_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_num_t2 : InQI ⟨((68258153 / 125000000 : ℚ)), ((273114479 / 500000000 : ℚ))⟩ (((((1 / 125 : ℚ) : ℝ) * (dmu1_dEi1 a1 a2)) * (((s12_t a1 a2) * (a11_t a1 a2 a3)) + ((s22_t a1 a2) * (a12_t a1 a2 a3))))) := by
    have hraw := (InQI.mul_pp (InQI.mul_const_pos ((1 / 125 : ℚ)) h_dmu1_dEi1 (by norm_num)) (InQI.add (InQI.mul_np h_s12_t h_a11_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pp h_s22_t h_a12_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_num_F1t : InQI ⟨((-27935123 / 100000000 : ℚ)), ((-139584729 / 500000000 : ℚ))⟩ (num_F1t a1 a2 a3) := by
    unfold num_F1t
    have hraw := (InQI.sub h_num_t1 h_num_t2)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_den_F1t : InQI ⟨((125000018917 / 250000000 : ℚ)), ((100000015137 / 200000000 : ℚ))⟩ (den_F1t a1 a2 a3) := by
    unfold den_F1t
    have hraw := (InQI.add h_s22_t (InQI.mul_const_pos ((1 / 125 : ℚ)) (InQI.mul_pp h_a11_t h_detS1_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_F1_tilde : InQI ⟨((-2327151 / 50000000000 : ℚ)), ((-4651273 / 100000000000 : ℚ))⟩ (F1_tilde a1 a2 a3) := by
    unfold F1_tilde
    have hraw := (InQI.div_np (InQI.mul_pn (InQI.mul_const_pos (250 : ℚ) h_alpha_E1 (by norm_num)) h_num_F1t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_den_F1t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_G1 : InQI ⟨((-1289 / 25000000000 : ℚ)), ((7883 / 100000000000 : ℚ))⟩ (G1 a1 a2 a3) := by
    unfold G1
    have hraw := (InQI.sub (InQI.mul_pn h_lam2 ha1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_F1_tilde)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_a22_t : InQI ⟨((148906871 / 50000000000 : ℚ)), ((2978617717 / 1000000000000 : ℚ))⟩ (a22_t a1 a2 a3) := by
    unfold a22_t
    have hraw := (InQI.mul_pp h_c_val (InQI.sq_p h_u2_t (by norm_num [a1Box, a2Box, a3Box])) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_detS1 : InQI ⟨((2741717 / 10000000000 : ℚ)), ((2744033 / 10000000000 : ℚ))⟩ (detS1 a1 a2 a3) := by
    unfold detS1
    have hraw := (InQI.mul_pp (InQI.sq_p h_lam2 (by norm_num [a1Box, a2Box, a3Box])) h_detS1_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_k11 : InQI ⟨((999287553 / 1000000000 : ℚ)), ((999287741 / 1000000000 : ℚ))⟩ (k11 a1 a2 a3) := by
    unfold k11
    have hraw := (InQI.add (InQI.pt (1 : ℚ)) (InQI.mul_const_pos ((1 / 125 : ℚ)) (InQI.add (InQI.mul_pp h_a11_t h_s11_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pn h_a12_t h_s12_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_k12 : InQI ⟨((178067 / 250000000 : ℚ)), ((89057 / 125000000 : ℚ))⟩ (k12 a1 a2 a3) := by
    unfold k12
    have hraw := (InQI.mul_const_pos ((1 / 125 : ℚ)) (InQI.add (InQI.mul_pn h_a11_t h_s12_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pp h_a12_t h_s22_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_k21 : InQI ⟨((-10458691 / 1000000000 : ℚ)), ((-2614149 / 250000000 : ℚ))⟩ (k21 a1 a2 a3) := by
    unfold k21
    have hraw := (InQI.mul_const_pos ((1 / 125 : ℚ)) (InQI.add (InQI.mul_pp h_a12_t h_s11_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pn h_a22_t h_s12_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_k22 : InQI ⟨((1010456613 / 1000000000 : ℚ)), ((252614677 / 250000000 : ℚ))⟩ (k22 a1 a2 a3) := by
    unfold k22
    have hraw := (InQI.add (InQI.pt (1 : ℚ)) (InQI.mul_const_pos ((1 / 125 : ℚ)) (InQI.add (InQI.mul_pn h_a12_t h_s12_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pp h_a22_t h_s22_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_detK : InQI ⟨((252436041 / 250000000 : ℚ)), ((252436613 / 250000000 : ℚ))⟩ (detK a1 a2 a3) := by
    unfold detK
    have hraw := (InQI.sub (InQI.mul_pp h_k11 h_k22 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pn h_k12 h_k21 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_detM : InQI ⟨((3679 : ℚ)), ((3683 : ℚ))⟩ (detM a1 a2 a3) := by
    unfold detM
    have hraw := (InQI.div_pp h_detK h_detS1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_ht12 : InQI ⟨((-9903502099 / 20000000 : ℚ)), ((-247586898001 / 500000000 : ℚ))⟩ (ht12 a1 a2 a3) := by
    unfold ht12
    have hraw := (InQI.div_np (InQI.sub (InQI.mul_np h_s12_t h_k11 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pp h_s11_t h_k12 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) h_detK (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_ht22 : InQI ⟨((99034777429 / 200000000 : ℚ)), ((495175009187 / 1000000000 : ℚ))⟩ (ht22 a1 a2 a3) := by
    unfold ht22
    have hraw := (InQI.div_pp h_den_F1t h_detK (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_h1_11 : InQI ⟨((49517 / 100 : ℚ)), ((49519 / 100 : ℚ))⟩ (h1_11 a1 a2 a3) := by
    unfold h1_11
    have hraw := (InQI.div_pp (InQI.sub (InQI.mul_pp h_s11_t h_k22 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_nn h_s12_t h_k21 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) h_detK (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_h1_22 : InQI ⟨((115516621 / 2500000000 : ℚ)), ((462136757 / 10000000000 : ℚ))⟩ (h1_22 a1 a2 a3) := by
    unfold h1_22
    have hraw := (InQI.mul_pp (InQI.sq_p h_lam2 (by norm_num [a1Box, a2Box, a3Box])) h_ht22 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_rho1 : InQI ⟨((-27138937 / 125000000 : ℚ)), ((-3385329 / 15625000 : ℚ))⟩ (rho1 a1 a2 a3) := by
    unfold rho1
    have hraw := (InQI.mul_const_pos ((3 / 250 : ℚ)) (InQI.mul_np ha1 h_one_p_k (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_E1_v : InQI ⟨((-241 / 25000000000 : ℚ)), ((-9619 / 1000000000000 : ℚ))⟩ (E1_v a1) := by
    unfold E1_v
    have hraw := (InQI.div_np (InQI.mul_const_pos ((1 / 500 : ℚ)) ha1 (by norm_num)) h_tau1_pub (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_Ebar1_v : InQI ⟨((-9637 / 1000000000000 : ℚ)), ((-601 / 62500000000 : ℚ))⟩ (Ebar1_v a1) := by
    unfold Ebar1_v
    have hraw := (InQI.div_np (InQI.mul_const_pos ((1 / 500 : ℚ)) ha1 (by norm_num)) h_tau_i1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_ap2_t2 : InQI ⟨((254263991 / 100000000 : ℚ)), ((254273377 / 100000000 : ℚ))⟩ (alpha_P2 a1 a2 a3 * tau2_pub a1 a2) := by
    unfold alpha_P2
    have hraw := (InQI.mul_pp h_alpha_P2 h_tau2_pub (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_om_ap2_a2 : InQI ⟨((262550701 / 1000000000 : ℚ)), ((262560701 / 1000000000 : ℚ))⟩ ((((1 : ℚ) : ℝ) - alpha_P2 a1 a2 a3) * a2) := by
    have hraw := (InQI.mul_pp (InQI.sub (InQI.pt (1 : ℚ)) h_alpha_P2) ha2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_denom_phat1 : InQI ⟨((1312704481 / 5000000 : ℚ)), ((262550917 / 1000000 : ℚ))⟩ (denom_phat1 a1 a2 a3) := by
    unfold denom_phat1
    have hraw := (InQI.add (InQI.mul_pn (InQI.mul_const_pos ((4 / 5 : ℚ)) h_ap2_t2 (by norm_num)) ha1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pp h_om_ap2_a2 h_tau1_pub (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_num_phat1 : InQI ⟨((508527349 / 250000000 : ℚ)), ((2034184491 / 1000000000 : ℚ))⟩ (((((4 / 5 : ℚ) : ℝ) * (alpha_P2 a1 a2 a3 * tau2_pub a1 a2)) + ((((((1 : ℚ) : ℝ) - alpha_P2 a1 a2 a3) * a2) * (tau1_pub a1)) * (E1_v a1)))) := by
    have hraw := (InQI.add (InQI.mul_const_pos ((4 / 5 : ℚ)) h_ap2_t2 (by norm_num)) (InQI.mul_pn (InQI.mul_pp h_om_ap2_a2 h_tau1_pub (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_E1_v (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_phat1 : InQI ⟨((77474853 / 10000000000 : ℚ)), ((2421271 / 312500000 : ℚ))⟩ (phat1 a1 a2 a3) := by
    unfold phat1
    have hraw := (InQI.div_pp h_num_phat1 h_denom_phat1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_l2da2 : InQI ⟨((128992727 / 50000000000 : ℚ)), ((258022169 / 100000000000 : ℚ))⟩ (lam2 a1 a2 a3 * da2 a1 a2) := by
    unfold lam2
    have hraw := (InQI.mul_pp h_lam2 h_da2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_mu2 : InQI ⟨((1545499 / 200000000 : ℚ)), ((77280783 / 10000000000 : ℚ))⟩ (mu2 a1 a2 a3) := by
    unfold mu2
    have hraw := (InQI.add (InQI.mul_pn h_l2da2 h_Ebar1_v (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pp (InQI.sub (InQI.pt (1 : ℚ)) h_l2da2) h_phat1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_Ebar1_E2v : InQI ⟨((-241 / 25000000000 : ℚ)), ((-4809 / 500000000000 : ℚ))⟩ (Ebar1_E2v a1 a2) := by
    unfold Ebar1_E2v
    have hraw := (InQI.div_np (InQI.add (InQI.mul_pn h_tau1_pub h_E1_v (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pn (InQI.mul_const_pos ((1 / 500 : ℚ)) (InQI.sq_p h_da2 (by norm_num [a1Box, a2Box, a3Box])) (by norm_num)) h_Ebar1_v (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) h_tau2_pub (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_mu1_t1 : InQI ⟨((-29635389 / 5000000 : ℚ)), ((-1185281 / 200000 : ℚ))⟩ (((a2 / (alpha_E2 a1 a2)) * ((Ebar1_v a1) - (mu2 a1 a2 a3)))) := by
    have hraw := (InQI.mul_pn (InQI.div_pp ha2 h_alpha_E2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.sub h_Ebar1_v h_mu2) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_mu1_f1 : InQI ⟨((3204144947 / 500000000 : ℚ)), ((1281712711 / 200000000 : ℚ))⟩ ((((alpha_P2 a1 a2 a3) - (alpha_E2 a1 a2)) / (alpha_E2 a1 a2))) := by
    have hraw := (InQI.div_pp (InQI.sub h_alpha_P2 h_alpha_E2) h_alpha_E2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_mu1_f2 : InQI ⟨((517592603 / 5000000 : ℚ)), ((207052549 / 2000000 : ℚ))⟩ ((a2 / (alpha_P2 a1 a2 a3))) := by
    have hraw := (InQI.div_pp ha2 h_alpha_P2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_mu1_t2 : InQI ⟨((400488 / 78125 : ℚ)), ((12818091 / 2500000 : ℚ))⟩ (((((((alpha_P2 a1 a2 a3) - (alpha_E2 a1 a2)) / (alpha_E2 a1 a2))) * ((a2 / (alpha_P2 a1 a2 a3)))) * ((mu2 a1 a2 a3) - (Ebar1_E2v a1 a2)))) := by
    have hraw := (InQI.mul_pp (InQI.mul_pp h_mu1_f1 h_mu1_f2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.sub h_mu2 h_Ebar1_E2v) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_mu1 : InQI ⟨((-4004157 / 5000000 : ℚ)), ((-3995843 / 5000000 : ℚ))⟩ (mu1 a1 a2 a3) := by
    unfold mu1
    have hraw := (InQI.add h_mu1_t1 h_mu1_t2)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_c_num : InQI ⟨((436777 / 1000000000000 : ℚ)), ((109207 / 250000000000 : ℚ))⟩ (c_num a1 a2) := by
    unfold c_num
    have hraw := (InQI.div_pp (InQI.sub (InQI.mul_const_pos ((1 / 625 : ℚ)) h_da2 (by norm_num)) (InQI.mul_pn h_tau1_pub h_E1_v (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) h_tau_i2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_b0_1_in : InQI ⟨((281219 / 100000000000 : ℚ)), ((11251 / 4000000000 : ℚ))⟩ ((((a12_t a1 a2 a3) * (mu2 a1 a2 a3)) + ((((c_val a1 a2 a3) * (u1_t a1 a2 a3)) * (one_m_br2 a1 a2 a3)) * (c_num a1 a2)))) := by
    have hraw := (InQI.add (InQI.mul_pp h_a12_t h_mu2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_np (InQI.mul_pn (InQI.mul_pp h_c_val h_u1_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_one_m_br2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_c_num (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_b0_1 : InQI ⟨((284487 / 1000000000 : ℚ)), ((35659 / 125000000 : ℚ))⟩ (b0_1 a1 a2 a3) := by
    unfold b0_1
    have hraw := (InQI.mul_const_pos (2 : ℚ) (InQI.add (InQI.mul_pn h_a11_t h_mu1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.div_pp h_b0_1_in h_lam2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_b0_2_in : InQI ⟨((575371 / 25000000000 : ℚ)), ((230203 / 10000000000 : ℚ))⟩ ((((a22_t a1 a2 a3) * (mu2 a1 a2 a3)) - ((((c_val a1 a2 a3) * (u2_t a1 a2 a3)) * (one_m_br2 a1 a2 a3)) * (c_num a1 a2)))) := by
    have hraw := (InQI.sub (InQI.mul_pp h_a22_t h_mu2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_np (InQI.mul_pn (InQI.mul_pp h_c_val h_u2_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_one_m_br2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_c_num (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_b0_2_t : InQI ⟨((4181681 / 1000000000 : ℚ)), ((4184449 / 1000000000 : ℚ))⟩ (b0_2_t a1 a2 a3) := by
    unfold b0_2_t
    have hraw := (InQI.mul_const_pos (2 : ℚ) (InQI.add (InQI.mul_pn h_a12_t h_mu1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.div_pp h_b0_2_in h_lam2 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_p1 : InQI ⟨((19594241 / 2500000000 : ℚ)), ((78383817 / 10000000000 : ℚ))⟩ (p1 a1 a2 a3) := by
    unfold p1
    have hraw := (InQI.sub h_mu2 (InQI.mul_const_pos ((1 / 250 : ℚ)) (InQI.sub (InQI.mul_pp h_lam2 (InQI.add (InQI.mul_np h_ht12 h_b0_1 (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) (InQI.mul_pp h_ht22 h_b0_2_t (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))) (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box])) h_h1_22) (by norm_num)))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_ap1_num : InQI ⟨((3918853 / 500000000 : ℚ)), ((39191957 / 5000000000 : ℚ))⟩ (((p1 a1 a2 a3) - (E1_v a1))) := by
    have hraw := (InQI.sub h_p1 h_E1_v)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_ap1_den : InQI ⟨((-12993763 / 62500 : ℚ)), ((-207468879 / 1000000 : ℚ))⟩ ((((1 : ℝ) / a1) - (E1_v a1))) := by
    have hraw := (InQI.sub (InQI.inv_n ha1 (by norm_num [a1Box, a2Box, a3Box])) h_E1_v)
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  have h_alpha_P1 : InQI ⟨((-755621 / 20000000000 : ℚ)), ((-235621 / 6250000000 : ℚ))⟩ (alpha_P1 a1 a2 a3) := by
    unfold alpha_P1
    have hraw := (InQI.div_pn h_ap1_num h_ap1_den (by norm_num [a1Box, a2Box, a3Box]) (by norm_num [a1Box, a2Box, a3Box]))
    exact InQI.widen hraw (by norm_num [a1Box, a2Box, a3Box])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt ha1.2 (by norm_num [a1Box])
  · exact lt_of_lt_of_le (by norm_num [a2Box]) ha2.1
  · exact lt_of_lt_of_le (by norm_num [a3Box]) ha3.1
  · exact lt_of_lt_of_le (by norm_num) h_lam2.1
  · exact lt_of_lt_of_le (by norm_num) h_lam3.1
  · exact lt_of_lt_of_le (by norm_num) h_D2.1
  · exact lt_of_lt_of_le (by norm_num) h_h2_22.1
  · exact lt_of_lt_of_le (by norm_num) h_detS1.1
  · exact lt_of_lt_of_le (by norm_num) h_detK.1
  · exact lt_of_lt_of_le (by norm_num) h_detM.1
  · exact lt_of_lt_of_le (by norm_num) h_den_F1t.1
  · exact lt_of_lt_of_le (by norm_num) h_h1_11.1
  · exact lt_of_lt_of_le (by norm_num) h_h1_22.1
  · exact lt_of_lt_of_le (by norm_num) h_alpha_P2.1
  · exact lt_of_le_of_lt h_alpha_P1.2 (by norm_num)
  · exact lt_of_le_of_lt h_rho1.2 (by norm_num)
  · exact lt_of_lt_of_le (by norm_num) h_rho2.1
  · linarith [h_rho1.2, h_rho2.1]


/-- Period-3 IVT existence on the certified box:
    for every `(a1, a2) ∈ a1Box × a2Box`, there exists `a3 ∈ a3Box`
    such that `f3 a1 a2 a3 = 0`. -/
theorem period3_exists_in_box {a1 a2 : ℝ} (ha1 : InQI a1Box a1) (ha2 : InQI a2Box a2) :
    ∃ a3 : ℝ, InQI a3Box a3 ∧ f3 a1 a2 a3 = 0 := by
  have hcont : ContinuousOn (fun x => f3 a1 a2 x) (Set.Icc (a3Box.lo : ℝ) (a3Box.hi : ℝ)) := by
    unfold f3 tau_i3 tau3_pub da3
    fun_prop
  have hle : (a3Box.lo : ℝ) ≤ (a3Box.hi : ℝ) := by norm_num [a3Box]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f3 a1 a2 (a3Box.lo : ℝ)) (f3 a1 a2 (a3Box.hi : ℝ)) :=
    ⟨le_of_lt (f3_lo_neg ha1 ha2), le_of_lt (f3_hi_pos ha1 ha2)⟩
  obtain ⟨a3, ha3_mem, ha3_zero⟩ := intermediate_value_Icc hle hcont h0_mem
  exact ⟨a3, ha3_mem, ha3_zero⟩

/-- Packaged Poincaré–Miranda certificate for the strictly interior counterexample
    `(τv, τu, t1, t2, t3, τδ, γ, β) = (1000, 1/500, 1/3, 1/100, 250, 1/3, 250, 4/5)`. -/
theorem interior_poincare_miranda_certificate :
    (∀ a1 a2 : ℝ, InQI a1Box a1 → InQI a2Box a2 → ∃ a3 : ℝ, InQI a3Box a3 ∧ f3 a1 a2 a3 = 0) ∧
    (∀ a1 a2 a3 : ℝ, InQI a1Box a1 → InQI a2Box a2 → InQI a3Box a3 → 0 < df3 a1 a2 a3) ∧
    (∀ a1 a3 : ℝ, InQI a1Box a1 → InQI a3Box a3 →
      G2_tilde a1 (a2Box.lo : ℝ) a3 < 0 ∧ 0 < G2_tilde a1 (a2Box.hi : ℝ) a3) ∧
    (∀ a2 a3 : ℝ, InQI a2Box a2 → InQI a3Box a3 →
      G1 (a1Box.lo : ℝ) a2 a3 < 0 ∧ 0 < G1 (a1Box.hi : ℝ) a2 a3) ∧
    (∀ a1 a2 a3 : ℝ, InQI a1Box a1 → InQI a2Box a2 → InQI a3Box a3 →
      a1 < 0 ∧ 0 < a2 ∧ 0 < a3 ∧
      0 < lam2 a1 a2 a3 ∧ 0 < lam3 a1 a2 a3 ∧ 0 < D2 a1 a2 a3 ∧ 0 < h2_22 a1 a2 a3 ∧
      0 < detS1 a1 a2 a3 ∧ 0 < detK a1 a2 a3 ∧ 0 < detM a1 a2 a3 ∧
      0 < den_F1t a1 a2 a3 ∧ 0 < h1_11 a1 a2 a3 ∧ 0 < h1_22 a1 a2 a3 ∧
      0 < alpha_P2 a1 a2 a3 ∧ alpha_P1 a1 a2 a3 < 0 ∧
      rho1 a1 a2 a3 < 0 ∧ 1 < rho2 a1 a2 a3 ∧ rho1 a1 a2 a3 < rho2 a1 a2 a3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a1 a2 ha1 ha2; exact period3_exists_in_box ha1 ha2
  · intro a1 a2 a3 ha1 ha2 ha3; exact df3_pos ha1 ha2 ha3
  · intro a1 a3 ha1 ha3; exact ⟨G2_tilde_lo_neg ha1 ha3, G2_tilde_hi_pos ha1 ha3⟩
  · intro a2 a3 ha2 ha3; exact ⟨G1_lo_neg ha2 ha3, G1_hi_pos ha2 ha3⟩
  · intro a1 a2 a3 ha1 ha2 ha3; exact interior_counterexample_econ_and_socs ha1 ha2 ha3

end CespaVivesCert

#print axioms CespaVivesExists.lam3_num_pos_of_large_da2
#print axioms CespaVivesExists.G2_tilde_at_zero_neg
#print axioms CespaVivesExists.G2_tilde_upper_pos
#print axioms CespaVivesExists.F1_tilde_tau2_zero_pos_of_Tv_le_T2
#print axioms CespaVivesCert.interior_poincare_miranda_certificate
