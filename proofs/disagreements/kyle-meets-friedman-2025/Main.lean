import Mathlib

/-!
# Exact Counterexamples to Proposition 6 of Yan, Yang, Zhang, and Zhou (2025)

Target paper:
  Hongjun Yan, Liyan Yang, Xueyong Zhang, and Deqing Zhou (2025),
  "Kyle Meets Friedman: Informed Trading When Anticipating Future Information",
  Proposition 6 (PDF p. 29 / printed p. 27) and Theorem 5 (PDF p. 27 / printed p. 25).

We formalize two exact rational-parameter counterexamples for N = 2:

1. `prop6_cond52_insufficient`:
   Parameters: σ_u² = 1, σ_ε² = 1/3, σ_{F₁}² = 1, σ_{F₂}² = 1/5, ρ = √(3/4).
   - Condition (52) holds strictly: ((σ_u² - σ_ε²) / σ_u²) * σ_{F₁}² = 2/3 > 3/5 = (σ_{F₁}² + σ_{F₂}²) / 2.
   - (k₁, k₂) = (√(24/35), √(18/35)) is feasible and uniquely maximizes k₁ + ρ k₂
     subject to k₁, k₂ ≥ 0, k₁² ≤ 1, k₁² + k₂² ≤ 6/5.
   - Yet Proposition 6's formula for σ_{z₁}² evaluates to -1/70 < 0.

2. `prop6_violates_thm5_and_commitment`:
   Parameters: σ_u² = 1, σ_ε² = 1/3, σ_{F₁}² = 1, σ_{F₂}² = 0, ρ = √(3/4).
   - Condition (52) holds strictly: 2/3 > 1/2.
   - Proposition 6's maximizer of (53) is (k₁, k₂) = (√(4/7), √(3/7)) with Σ₁ = 3/7 and σ_{z₁}² = 1/14 > 0.
   - At Proposition 6's parameter values with α₁ = 1 / (4 λ₂), Theorem 5's equilibrium conditions
     (48) and (49) fail: 1 - 2 α₁ (λ₁' + γ₁) = -1/3 ≠ 0 and λ₁ - α₁ (λ₁' + γ₁)² ≠ 0.
   - At (k₁_eq, k₂_eq) = (√(3/7), √(4/7)) with Σ₁_eq = 4/7 and σ_{z₁}² = 5/28 > 0,
     both (48) and (49) hold exactly.
   - Moreover, total expected profit at the feasible strategy (k₁, k₂) = (√(4/7), √(3/7))
     strictly exceeds total expected profit at the no-commitment equilibrium (k₁_eq, k₂_eq).
-/

namespace KyleMeetsFriedman2025

/-- Helper: Cauchy-Schwarz optimality and uniqueness for `k₁ + ρ * k₂` on `k₁² + k₂² ≤ S`. -/
lemma cs_optimal_unique {ρ S k₁ k₂ k₁_star k₂_star : ℝ}
    (hρ : 0 < ρ) (hS : 0 < S)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hsum : k₁ ^ 2 + k₂ ^ 2 ≤ S)
    (hk₁s : k₁_star = Real.sqrt (S / (1 + ρ ^ 2)))
    (hk₂s : k₂_star = Real.sqrt (ρ ^ 2 * S / (1 + ρ ^ 2))) :
    k₁ + ρ * k₂ ≤ k₁_star + ρ * k₂_star ∧
    (k₁ + ρ * k₂ = k₁_star + ρ * k₂_star → k₁ = k₁_star ∧ k₂ = k₂_star) := by
  have hd : 0 < 1 + ρ ^ 2 := by positivity
  have h1s_pos : 0 < k₁_star := by rw [hk₁s]; exact Real.sqrt_pos.mpr (by positivity)
  have h2s_pos : 0 < k₂_star := by rw [hk₂s]; exact Real.sqrt_pos.mpr (by positivity)
  have h1s_sq : k₁_star ^ 2 = S / (1 + ρ ^ 2) := by
    rw [hk₁s, Real.sq_sqrt (by positivity)]
  have h2s_sq : k₂_star ^ 2 = ρ ^ 2 * S / (1 + ρ ^ 2) := by
    rw [hk₂s, Real.sq_sqrt (by positivity)]
  have h_ratio : k₂_star = ρ * k₁_star := by
    have hsq : k₂_star ^ 2 = (ρ * k₁_star) ^ 2 := by
      rw [h2s_sq, mul_pow, h1s_sq]; ring
    nlinarith [mul_pos hρ h1s_pos]
  have h_opt_val : k₁_star + ρ * k₂_star = (1 + ρ ^ 2) * k₁_star := by
    rw [h_ratio]; ring
  have h_sq_cs : (k₁ + ρ * k₂) ^ 2 ≤ (1 + ρ ^ 2) * (k₁ ^ 2 + k₂ ^ 2) := by
    nlinarith [sq_nonneg (ρ * k₁ - k₂)]
  have h_sq_bound : (1 + ρ ^ 2) * (k₁ ^ 2 + k₂ ^ 2) ≤ ((1 + ρ ^ 2) * k₁_star) ^ 2 := by
    have hrhs : ((1 + ρ ^ 2) * k₁_star) ^ 2 = (1 + ρ ^ 2) * S := by
      rw [mul_pow, h1s_sq]; field_simp
    rw [hrhs]
    nlinarith
  have h_le : k₁ + ρ * k₂ ≤ k₁_star + ρ * k₂_star := by
    rw [h_opt_val]
    have h_lhs_nn : 0 ≤ k₁ + ρ * k₂ := by positivity
    have h_rhs_nn : 0 ≤ (1 + ρ ^ 2) * k₁_star := by positivity
    nlinarith
  refine ⟨h_le, ?_⟩
  intro heq
  rw [h_opt_val] at heq
  have h_eq_sq : (k₁ + ρ * k₂) ^ 2 = (1 + ρ ^ 2) * S := by
    rw [heq, mul_pow, h1s_sq]; field_simp
  have h_zero_diff : (ρ * k₁ - k₂) ^ 2 = 0 := by nlinarith
  have h_eq_ratio : k₂ = ρ * k₁ := by nlinarith
  have h_k1_sq : k₁ ^ 2 = S / (1 + ρ ^ 2) := by
    have : (1 + ρ ^ 2) * k₁ ^ 2 = S := by nlinarith [h_eq_sq, h_eq_ratio]
    field_simp
    linarith
  have hk1_eq : k₁ = k₁_star := by nlinarith [h1s_sq]
  have hk2_eq : k₂ = k₂_star := by rw [h_eq_ratio, hk1_eq, h_ratio]
  exact ⟨hk1_eq, hk2_eq⟩

/-- Counterexample 1: Condition (52) holds strictly, `(k₁*, k₂*)` is the unique maximizer
of (53) subject to (15), yet Proposition 6's formula for `σ_{z₁}²` is strictly negative (-1/70). -/
theorem prop6_cond52_insufficient :
    let σu2 : ℝ := 1
    let σε2 : ℝ := 1 / 3
    let σF12 : ℝ := 1
    let σF22 : ℝ := 1 / 5
    let ρ : ℝ := Real.sqrt (σu2 / (σu2 + σε2))
    let S : ℝ := σF12 + σF22
    let k1s : ℝ := Real.sqrt (24 / 35)
    let k2s : ℝ := Real.sqrt (18 / 35)
    let Sig1 : ℝ := σF12 - k1s ^ 2
    let σz12 : ℝ := ((σu2 - σε2) / σu2 - k1s ^ 2 / (Sig1 + k1s ^ 2)) * (σu2 ^ 2 / (σu2 + σε2))
    -- Condition (52) for n = 1 holds strictly
    ((σu2 - σε2) / σu2) * σF12 > S / 2 ∧
    -- (k1s, k2s) is feasible for (15) with strictly positive Sig1
    (0 ≤ k1s ∧ 0 ≤ k2s ∧ k1s ^ 2 ≤ σF12 ∧ k1s ^ 2 + k2s ^ 2 = S ∧ 0 < Sig1) ∧
    -- (k1s, k2s) is the unique maximizer of (53) subject to (15)
    (∀ k1 k2 : ℝ, 0 ≤ k1 → 0 ≤ k2 → k1 ^ 2 ≤ σF12 → k1 ^ 2 + k2 ^ 2 ≤ S →
      k1 + ρ * k2 ≤ k1s + ρ * k2s ∧
      (k1 + ρ * k2 = k1s + ρ * k2s → k1 = k1s ∧ k2 = k2s)) ∧
    -- Yet Proposition 6's formula for σ_{z₁}² equals -1/70 < 0
    σz12 = -(1 / 70) ∧ σz12 < 0 := by
  dsimp only
  have hρ_pos : 0 < Real.sqrt ((1 : ℝ) / (1 + 1 / 3)) := Real.sqrt_pos.mpr (by norm_num)
  have hρ_sq : (Real.sqrt ((1 : ℝ) / (1 + 1 / 3))) ^ 2 = 3 / 4 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hk1s_sq : (Real.sqrt (24 / 35 : ℝ)) ^ 2 = 24 / 35 := Real.sq_sqrt (by norm_num)
  have hk2s_sq : (Real.sqrt (18 / 35 : ℝ)) ^ 2 = 18 / 35 := Real.sq_sqrt (by norm_num)
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · refine ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_, ?_, ?_⟩
    · rw [hk1s_sq]; norm_num
    · rw [hk1s_sq, hk2s_sq]; norm_num
    · rw [hk1s_sq]; norm_num
  · intro k1 k2 hk1 hk2 _ hsum
    apply cs_optimal_unique hρ_pos (by norm_num : (0 : ℝ) < 1 + 1 / 5) hk1 hk2 hsum
    · congr 1; rw [hρ_sq]; norm_num
    · congr 1; rw [hρ_sq]; norm_num
  · rw [hk1s_sq]; norm_num
  · rw [hk1s_sq]; norm_num

/-- Counterexample 2: Even when condition (52) holds strictly AND Proposition 6's `σ_{z₁}² > 0`,
Proposition 6's parameters violate Theorem 5's equilibrium equations (48) and (49),
the true Theorem 5 equilibrium swaps `k₁` and `k₂` (satisfying (48)-(49) exactly),
and the feasible commitment strategy `(√(4/7), √(3/7))` achieves strictly higher total
expected profit than the no-commitment equilibrium `(√(3/7), √(4/7))`. -/
theorem prop6_violates_thm5_and_commitment :
    let σu : ℝ := 1
    let σu2 : ℝ := 1
    let σε2 : ℝ := 1 / 3
    let σF12 : ℝ := 1
    let σF22 : ℝ := 0
    let due : ℝ := Real.sqrt (σu2 + σε2)
    -- Proposition 6's (53) maximizer: k1² = 4/7, k2² = 3/7
    let k1p : ℝ := Real.sqrt (4 / 7)
    let k2p : ℝ := Real.sqrt (3 / 7)
    let Sig1p : ℝ := σF12 - k1p ^ 2
    let σz12p : ℝ := ((σu2 - σε2) / σu2 - k1p ^ 2 / (Sig1p + k1p ^ 2)) * (σu2 ^ 2 / (σu2 + σε2))
    let lam1p : ℝ := due / (2 * σu2) * k1p
    let lam1p' : ℝ := σε2 * k1p / (σu2 * due)
    let γ1p : ℝ := k1p / due
    let lam2p : ℝ := k2p / (2 * σu)
    let α1p : ℝ := 1 / (4 * lam2p)
    -- True Theorem 5 mixed-then-pure equilibrium: k1² = 3/7, k2² = 4/7
    let k1e : ℝ := Real.sqrt (3 / 7)
    let k2e : ℝ := Real.sqrt (4 / 7)
    let Sig1e : ℝ := σF12 - k1e ^ 2
    let σz12e : ℝ := ((σu2 - σε2) / σu2 - k1e ^ 2 / (Sig1e + k1e ^ 2)) * (σu2 ^ 2 / (σu2 + σε2))
    let lam1e : ℝ := due / (2 * σu2) * k1e
    let lam1e' : ℝ := σε2 * k1e / (σu2 * due)
    let γ1e : ℝ := k1e / due
    let lam2e : ℝ := k2e / (2 * σu)
    let α1e : ℝ := 1 / (4 * lam2e)
    -- (a) Condition (52) holds strictly and Prop 6's σz1² = 1/14 > 0
    ((σu2 - σε2) / σu2) * σF12 > (σF12 + σF22) / 2 ∧
    σz12p = 1 / 14 ∧ 0 < σz12p ∧
    -- (b) Prop 6 violates Theorem 5 eq. (48) and eq. (49)
    1 - 2 * α1p * (lam1p' + γ1p) = -(1 / 3) ∧
    lam1p - α1p * (lam1p' + γ1p) ^ 2 < 0 ∧
    -- (c) True Theorem 5 eq has σz1² = 5/28 > 0 and satisfies (48) and (49) exactly
    σz12e = 5 / 28 ∧ 0 < σz12e ∧
    1 - 2 * α1e * (lam1e' + γ1e) = 0 ∧
    lam1e - α1e * (lam1e' + γ1e) ^ 2 = 0 ∧
    -- (d) Total expected profit at feasible commitment strategy strictly exceeds no-commitment eq
    (lam1e + lam2e) * σu2 < (lam1p + lam2p) * σu2 := by
  dsimp only
  have hdue_pos : 0 < Real.sqrt ((1 : ℝ) + 1 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hdue_sq : (Real.sqrt ((1 : ℝ) + 1 / 3)) ^ 2 = 4 / 3 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h37_pos : 0 < Real.sqrt (3 / 7 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h47_pos : 0 < Real.sqrt (4 / 7 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h37_sq : (Real.sqrt (3 / 7 : ℝ)) ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)
  have h47_sq : (Real.sqrt (4 / 7 : ℝ)) ^ 2 = 4 / 7 := Real.sq_sqrt (by norm_num)
  have h_sum_p : (1 / 3 : ℝ) * Real.sqrt (4 / 7) / (1 * Real.sqrt ((1 : ℝ) + 1 / 3)) +
      Real.sqrt (4 / 7) / Real.sqrt ((1 : ℝ) + 1 / 3) =
      Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (4 / 7) := by
    field_simp [hdue_pos.ne']
    nlinarith [hdue_sq]
  have h_sum_e : (1 / 3 : ℝ) * Real.sqrt (3 / 7) / (1 * Real.sqrt ((1 : ℝ) + 1 / 3)) +
      Real.sqrt (3 / 7) / Real.sqrt ((1 : ℝ) + 1 / 3) =
      Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (3 / 7) := by
    field_simp [hdue_pos.ne']
    nlinarith [hdue_sq]
  have h_48_p : 1 - 2 * (1 / (4 * (Real.sqrt (3 / 7) / (2 * 1)))) *
      ((1 / 3) * Real.sqrt (4 / 7) / (1 * Real.sqrt ((1 : ℝ) + 1 / 3)) +
        Real.sqrt (4 / 7) / Real.sqrt ((1 : ℝ) + 1 / 3)) = -(1 / 3) := by
    rw [h_sum_p]
    have hprod_pos : 0 < Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (4 / 7) / Real.sqrt (3 / 7) :=
      by positivity
    have hprod_sq : (Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (4 / 7) / Real.sqrt (3 / 7)) ^ 2 =
        (4 / 3 : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, hdue_sq, h47_sq, h37_sq]; norm_num
    have hprod : Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (4 / 7) / Real.sqrt (3 / 7) = 4 / 3 := by
      nlinarith
    have h_simp : 2 * (1 / (4 * (Real.sqrt (3 / 7) / (2 * 1)))) *
        (Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (4 / 7)) =
        Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (4 / 7) / Real.sqrt (3 / 7) := by
      field_simp [h37_pos.ne']
      ring
    rw [h_simp, hprod]; norm_num
  have h_49_p : Real.sqrt ((1 : ℝ) + 1 / 3) / (2 * 1) * Real.sqrt (4 / 7) -
      (1 / (4 * (Real.sqrt (3 / 7) / (2 * 1)))) *
        ((1 / 3) * Real.sqrt (4 / 7) / (1 * Real.sqrt ((1 : ℝ) + 1 / 3)) +
          Real.sqrt (4 / 7) / Real.sqrt ((1 : ℝ) + 1 / 3)) ^ 2 < 0 := by
    rw [h_sum_p]
    have h_rewrite : Real.sqrt ((1 : ℝ) + 1 / 3) / (2 * 1) * Real.sqrt (4 / 7) -
        (1 / (4 * (Real.sqrt (3 / 7) / (2 * 1)))) *
          (Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (4 / 7)) ^ 2 =
        (Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (4 / 7) / 2) *
          (1 - Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (4 / 7) / Real.sqrt (3 / 7)) := by
      field_simp [h37_pos.ne']
      ring
    rw [h_rewrite]
    have hprod_pos : 0 < Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (4 / 7) / Real.sqrt (3 / 7) :=
      by positivity
    have hprod_sq : (Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (4 / 7) / Real.sqrt (3 / 7)) ^ 2 =
        (4 / 3 : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, hdue_sq, h47_sq, h37_sq]; norm_num
    have hprod : Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (4 / 7) / Real.sqrt (3 / 7) = 4 / 3 := by
      nlinarith
    rw [hprod]
    nlinarith [mul_pos hdue_pos h47_pos]
  have h_48_e : 1 - 2 * (1 / (4 * (Real.sqrt (4 / 7) / (2 * 1)))) *
      ((1 / 3) * Real.sqrt (3 / 7) / (1 * Real.sqrt ((1 : ℝ) + 1 / 3)) +
        Real.sqrt (3 / 7) / Real.sqrt ((1 : ℝ) + 1 / 3)) = 0 := by
    rw [h_sum_e]
    have hprod_pos : 0 < Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (3 / 7) / Real.sqrt (4 / 7) :=
      by positivity
    have hprod_sq : (Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (3 / 7) / Real.sqrt (4 / 7)) ^ 2 = 1 := by
      rw [div_pow, mul_pow, hdue_sq, h37_sq, h47_sq]; norm_num
    have hprod : Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (3 / 7) / Real.sqrt (4 / 7) = 1 := by
      nlinarith
    have h_simp : 2 * (1 / (4 * (Real.sqrt (4 / 7) / (2 * 1)))) *
        (Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (3 / 7)) =
        Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (3 / 7) / Real.sqrt (4 / 7) := by
      field_simp [h47_pos.ne']
      ring
    rw [h_simp, hprod]; norm_num
  have h_49_e : Real.sqrt ((1 : ℝ) + 1 / 3) / (2 * 1) * Real.sqrt (3 / 7) -
      (1 / (4 * (Real.sqrt (4 / 7) / (2 * 1)))) *
        ((1 / 3) * Real.sqrt (3 / 7) / (1 * Real.sqrt ((1 : ℝ) + 1 / 3)) +
          Real.sqrt (3 / 7) / Real.sqrt ((1 : ℝ) + 1 / 3)) ^ 2 = 0 := by
    rw [h_sum_e]
    have h_rewrite : Real.sqrt ((1 : ℝ) + 1 / 3) / (2 * 1) * Real.sqrt (3 / 7) -
        (1 / (4 * (Real.sqrt (4 / 7) / (2 * 1)))) *
          (Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (3 / 7)) ^ 2 =
        (Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (3 / 7) / 2) *
          (1 - Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (3 / 7) / Real.sqrt (4 / 7)) := by
      field_simp [h47_pos.ne']
      ring
    rw [h_rewrite]
    have hprod_pos : 0 < Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (3 / 7) / Real.sqrt (4 / 7) :=
      by positivity
    have hprod_sq : (Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (3 / 7) / Real.sqrt (4 / 7)) ^ 2 = 1 := by
      rw [div_pow, mul_pow, hdue_sq, h37_sq, h47_sq]; norm_num
    have hprod : Real.sqrt ((1 : ℝ) + 1 / 3) * Real.sqrt (3 / 7) / Real.sqrt (4 / 7) = 1 := by
      nlinarith
    rw [hprod]; ring
  have h_profit : (Real.sqrt ((1 : ℝ) + 1 / 3) / (2 * 1) * Real.sqrt (3 / 7) +
      Real.sqrt (4 / 7) / (2 * 1)) * 1 <
      (Real.sqrt ((1 : ℝ) + 1 / 3) / (2 * 1) * Real.sqrt (4 / 7) +
      Real.sqrt (3 / 7) / (2 * 1)) * 1 := by
    have h_diff : (Real.sqrt ((1 : ℝ) + 1 / 3) / (2 * 1) * Real.sqrt (4 / 7) +
        Real.sqrt (3 / 7) / (2 * 1)) * 1 -
        (Real.sqrt ((1 : ℝ) + 1 / 3) / (2 * 1) * Real.sqrt (3 / 7) +
        Real.sqrt (4 / 7) / (2 * 1)) * 1 =
        (Real.sqrt ((1 : ℝ) + 1 / 3) - 1) * (Real.sqrt (4 / 7) - Real.sqrt (3 / 7)) / 2 := by
      ring
    have h1 : 1 < Real.sqrt ((1 : ℝ) + 1 / 3) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt (3 / 7 : ℝ) < Real.sqrt (4 / 7 : ℝ) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [div_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)) (by norm_num : (0 : ℝ) < 2)]
  refine ⟨by norm_num, ?_, ?_, h_48_p, h_49_p, ?_, ?_, h_48_e, h_49_e, h_profit⟩
  · rw [h47_sq]; norm_num
  · rw [h47_sq]; norm_num
  · rw [h37_sq]; norm_num
  · rw [h37_sq]; norm_num

end KyleMeetsFriedman2025
