import Mathlib

/-!
# Audit of Theorem 1 in Ostrizek and Sartori (July 2026)

Target paper: Franz Ostrizek and Elia Sartori,
"The Noise is in the Mind: Existence of Trading Equilibria with Transparent Prices"
(working paper, July 2026, 37 PDF pages).

Theorem 1 (p. 11) states that under Assumption 1 (p. 7: regular economy in the
sense of Definition 1, `N ≥ 3`, and `Λ₁ < 1 Λ₂ᵀ + Λₚ`), an equilibrium
(Definition 2, p. 9) exists if and only if:
  (1) `Λ_z > 0`, or
  (2) `Λ_z = 0` and either (a) `b(ϑ) > 0`, or (b) `b(ϑ) < 0` and (3.6) holds.

In the proof of Proposition 1 (p. 29), rearranging the matching-coefficients
condition (2.12) yields
  `β * (τ₀ + τ̂_s + τ̂_p(β)) = γ * (τ̂_s + τ̂_p(β) * (1 + Λₚ / (1 Λ₂ᵀ - Σ₁₁⁻¹ Σ₁₂ Λ₂ᵀ)))`.
Inverting this to write eq. (3.4) silently divides by the factor
  `D(β) := τ̂_s + τ̂_p(β) * (1 + Λₚ / (1 Λ₂ᵀ - Σ₁₁⁻¹ Σ₁₂ Λ₂ᵀ))`.

When `1 Λ₂ᵀ - Σ₁₁⁻¹ Σ₁₂ Λ₂ᵀ < 0` and `Λₚ > -(1 Λ₂ᵀ - Σ₁₁⁻¹ Σ₁₂ Λ₂ᵀ)`,
`1 + Λₚ / (1 Λ₂ᵀ - Σ₁₁⁻¹ Σ₁₂ Λ₂ᵀ) < 0`, so `D(β)` can vanish identically.

This file gives two concrete, strictly positive-definite `N = 3` counterexamples
satisfying Definition 1, Assumption 1, and all positivity/symmetry restrictions
from Section 2:
  1. `linearWitness` (`Λ_z = 0`, `b(ϑ) = 6 > 0`): violates Theorem 1(2)(a).
  2. `nonlinearWitness` (`Λ_z = 7/2 > 0`): violates Theorem 1(1).
-/

namespace OstrizekSartori2026Audit

/-- An `N = 3` economy `(ϑ, τ)` as defined in Section 2 (pp. 5–7). -/
structure Economy where
  N : Nat
  tau0 : ℝ
  taus : ℝ
  rho : ℝ
  S11 : ℝ
  S12_0 : ℝ
  S12_1 : ℝ
  S22_00 : ℝ
  S22_01 : ℝ
  S22_10 : ℝ
  S22_11 : ℝ
  L1 : ℝ
  L2_0 : ℝ
  L2_1 : ℝ
  Lp : ℝ
  Lz : ℝ

/-- Quadratic form `vᵀ Σ v` for the `3 × 3` perceived covariance matrix `Σ`. -/
def quadForm (e : Economy) (v0 v1 v2 : ℝ) : ℝ :=
  e.S11 * v0 ^ 2
    + 2 * e.S12_0 * v0 * v1
    + 2 * e.S12_1 * v0 * v2
    + e.S22_00 * v1 ^ 2
    + (e.S22_01 + e.S22_10) * v1 * v2
    + e.S22_11 * v2 ^ 2

/-- Valid `N = 3` economy parameters with strictly positive-definite `Σ`
(stronger than positive semi-definiteness required on p. 6). -/
def isValidEconomy (e : Economy) : Prop :=
  e.N = 3 ∧
  e.tau0 > 0 ∧ e.taus > 0 ∧ e.rho > 0 ∧
  e.S11 > 0 ∧
  e.S22_01 = e.S22_10 ∧
  (∀ v0 v1 v2 : ℝ, ¬(v0 = 0 ∧ v1 = 0 ∧ v2 = 0) → quadForm e v0 v1 v2 > 0) ∧
  e.L1 > 0 ∧ e.L2_0 ≥ 0 ∧ e.L2_1 ≥ 0 ∧ e.Lp ≥ 0 ∧ e.Lz ≥ 0

/-- `1 Λ₂ᵀ`. -/
def oneL2 (e : Economy) : ℝ := e.L2_0 + e.L2_1

/-- `Σ₁₁⁻¹ Σ₁₂ Λ₂ᵀ`. -/
noncomputable def corrTerm (e : Economy) : ℝ := (e.S12_0 * e.L2_0 + e.S12_1 * e.L2_1) / e.S11

/-- `1 Λ₂ᵀ - Σ₁₁⁻¹ Σ₁₂ Λ₂ᵀ`. -/
noncomputable def regDenom (e : Economy) : ℝ := oneL2 e - corrTerm e

/-- Definition 1 (p. 7): regular economy. -/
def isRegular (e : Economy) : Prop :=
  regDenom e ≠ 0 ∧ oneL2 e + e.Lp > 0

/-- Definition 1 (p. 7): linear economy. -/
def isLinear (e : Economy) : Prop :=
  isRegular e ∧ e.Lz = 0

/-- Assumption 1 (p. 7): regular, `N ≥ 3`, and `Λ₁ < 1 Λ₂ᵀ + Λₚ`. -/
def satisfiesAssumption1 (e : Economy) : Prop :=
  isRegular e ∧ e.N ≥ 3 ∧ e.L1 < oneL2 e + e.Lp

/-- `Λ₂ (Σ₂₂ - Σ₁₂ᵀ Σ₁₁⁻¹ Σ₁₂) Λ₂ᵀ`. -/
noncomputable def schurQuad (e : Economy) : ℝ :=
  e.L2_0 ^ 2 * (e.S22_00 - e.S12_0 ^ 2 / e.S11)
    + e.L2_0 * e.L2_1 * ((e.S22_01 - e.S12_0 * e.S12_1 / e.S11)
        + (e.S22_10 - e.S12_1 * e.S12_0 / e.S11))
    + e.L2_1 ^ 2 * (e.S22_11 - e.S12_1 ^ 2 / e.S11)

/-- `τ̂_s = τ_s Σ₁₁⁻¹` from Lemma 1 (2.11), p. 9. -/
noncomputable def hatTauS (e : Economy) : ℝ := e.taus / e.S11

/-- `τ̂_p(β)` from Lemma 1 (2.10), p. 9. -/
noncomputable def hatTauP (e : Economy) (beta : ℝ) : ℝ :=
  e.taus * (regDenom e) ^ 2 / (schurQuad e + e.Lz ^ 2 / beta ^ 2)

/-- `τ₀ + τ̂_s + τ̂_p(β)`. -/
noncomputable def totalPrec (e : Economy) (beta : ℝ) : ℝ :=
  e.tau0 + hatTauS e + hatTauP e beta

/-- Perceived price impact `λ = Λ₁ / (γ (1 Λ₂ᵀ + Λₚ))` from (2.6), p. 7. -/
noncomputable def lam (e : Economy) (gamma : ℝ) : ℝ :=
  e.L1 / (gamma * (oneL2 e + e.Lp))

/-- The denominator `D(β)` of eq. (3.4), p. 10. -/
noncomputable def gammaDenom (e : Economy) (beta : ℝ) : ℝ :=
  hatTauS e + hatTauP e beta * (1 + e.Lp / regDenom e)

/-- The candidate loading `b(ϑ)` from eq. (3.5), p. 11 (for `Λ_z = 0`). -/
noncomputable def bCand (e : Economy) : ℝ :=
  (e.taus / e.rho) *
    ((1 / e.S11) * (1 - e.L1 / (oneL2 e + e.Lp))
      - (regDenom e / schurQuad e) *
        (2 * e.L1 + corrTerm e * (1 - e.L1 / (oneL2 e + e.Lp))))

/-- Equilibrium per Definition 2 (p. 9), expressed directly from the
matching-coefficients condition (2.12) without invoking Proposition 1. -/
def isEquilibrium (e : Economy) (beta gamma : ℝ) : Prop :=
  beta ≠ 0 ∧
  gamma ≠ 0 ∧
  totalPrec e beta ≠ 0 ∧
  2 * lam e gamma + e.rho / totalPrec e beta ≠ 0 ∧
  beta * (2 * lam e gamma + e.rho / totalPrec e beta) =
    hatTauS e / totalPrec e beta
      + (hatTauP e beta / totalPrec e beta) * ((-e.L1 - corrTerm e) / regDenom e)
      + e.L1 * beta / (gamma * (oneL2 e + e.Lp)) ∧
  -gamma * (2 * lam e gamma + e.rho / totalPrec e beta) =
    (hatTauP e beta / totalPrec e beta) *
        ((oneL2 e + e.Lp + e.L1) * gamma / (beta * regDenom e))
      - (1 + e.L1 / (oneL2 e + e.Lp)) ∧
  2 * lam e gamma * totalPrec e beta + e.rho > 0

/-- Exact algebraic identity implied by the matching-coefficients equations (2.12):
`β * (τ₀ + τ̂_s + τ̂_p(β)) = γ * D(β)`. -/
lemma matching_ratio_identity {e : Economy} {beta gamma : ℝ}
    (hReg : isRegular e) (hEq : isEquilibrium e beta gamma) :
    beta * totalPrec e beta = gamma * gammaDenom e beta := by
  rcases hReg with ⟨hd, hAP⟩
  rcases hEq with ⟨hb, hg, hT, _, hs, hp, _⟩
  have hAP_ne : oneL2 e + e.Lp ≠ 0 := ne_of_gt hAP
  have hd' : oneL2 e - corrTerm e ≠ 0 := by simpa [regDenom] using hd
  have hcomb :
      gamma * (beta * (2 * lam e gamma + e.rho / totalPrec e beta))
        + beta * (-gamma * (2 * lam e gamma + e.rho / totalPrec e beta))
      = gamma * (hatTauS e / totalPrec e beta
          + (hatTauP e beta / totalPrec e beta) * ((-e.L1 - corrTerm e) / regDenom e)
          + e.L1 * beta / (gamma * (oneL2 e + e.Lp)))
        + beta * ((hatTauP e beta / totalPrec e beta) *
            ((oneL2 e + e.Lp + e.L1) * gamma / (beta * regDenom e))
          - (1 + e.L1 / (oneL2 e + e.Lp))) := by
    rw [hs, hp]
  unfold gammaDenom regDenom at *
  field_simp [hb, hg, hT, hd', hAP_ne] at hcomb
  have hzero :
      (oneL2 e + e.Lp) *
        (beta * totalPrec e beta * (oneL2 e - corrTerm e)
          - gamma * (hatTauS e * (oneL2 e - corrTerm e)
              + hatTauP e beta * (oneL2 e - corrTerm e + e.Lp))) = 0 := by
    linear_combination hcomb
  have h1 := (mul_eq_zero.mp hzero).resolve_left hAP_ne
  have h2 :
      (oneL2 e - corrTerm e) *
        (beta * totalPrec e beta
          - gamma * (hatTauS e + hatTauP e beta * (1 + e.Lp / (oneL2 e - corrTerm e)))) = 0 := by
    field_simp [hd']
    linarith
  have h3 := (mul_eq_zero.mp h2).resolve_left hd'
  linarith

/-- Concrete linear economy (`Λ_z = 0`) with strictly positive-definite `Σ`
and `b(ϑ) = 6 > 0`, refuting Theorem 1(2)(a). -/
noncomputable def linearWitness : Economy :=
  { N := 3
    tau0 := 1
    taus := 1
    rho := 1
    S11 := 1
    S12_0 := 2
    S12_1 := 2
    S22_00 := 5
    S22_01 := 4
    S22_10 := 4
    S22_11 := 5
    L1 := 1
    L2_0 := 1
    L2_1 := 1
    Lp := 3
    Lz := 0 }

theorem counterexample_theorem1_part2a :
    isValidEconomy linearWitness ∧
    isLinear linearWitness ∧
    satisfiesAssumption1 linearWitness ∧
    bCand linearWitness > 0 ∧
    ¬ ∃ beta gamma : ℝ, isEquilibrium linearWitness beta gamma := by
  have hValid : isValidEconomy linearWitness := by
    refine ⟨rfl, by norm_num [linearWitness], by norm_num [linearWitness],
      by norm_num [linearWitness], by norm_num [linearWitness], rfl, ?_,
      by norm_num [linearWitness], by norm_num [linearWitness],
      by norm_num [linearWitness], by norm_num [linearWitness],
      by norm_num [linearWitness]⟩
    intro v0 v1 v2 hne
    have hsq : quadForm linearWitness v0 v1 v2 =
        (v0 + 2 * v1 + 2 * v2) ^ 2 + v1 ^ 2 + v2 ^ 2 := by
      unfold quadForm linearWitness
      ring
    rw [hsq]
    by_contra hle
    push Not at hle
    have h1 : v1 = 0 := by nlinarith [sq_nonneg (v0 + 2 * v1 + 2 * v2), sq_nonneg v2]
    have h2 : v2 = 0 := by nlinarith [sq_nonneg (v0 + 2 * v1 + 2 * v2), sq_nonneg v1]
    have h0 : v0 = 0 := by nlinarith [sq_nonneg (v0 + 2 * v1 + 2 * v2)]
    exact hne ⟨h0, h1, h2⟩
  have hReg : isRegular linearWitness := by
    unfold isRegular regDenom oneL2 corrTerm linearWitness
    norm_num
  have hLin : isLinear linearWitness := ⟨hReg, rfl⟩
  have hAss : satisfiesAssumption1 linearWitness := by
    refine ⟨hReg, by norm_num [linearWitness], ?_⟩
    unfold oneL2 linearWitness
    norm_num
  have hbPos : bCand linearWitness > 0 := by
    unfold bCand regDenom oneL2 corrTerm schurQuad linearWitness
    norm_num
  have hNoEq : ¬ ∃ beta gamma : ℝ, isEquilibrium linearWitness beta gamma := by
    rintro ⟨beta, gamma, hEq⟩
    have hRatio := matching_ratio_identity hReg hEq
    have hD0 : gammaDenom linearWitness beta = 0 := by
      unfold gammaDenom hatTauS hatTauP regDenom oneL2 corrTerm schurQuad linearWitness
      norm_num
    rw [hD0, mul_zero] at hRatio
    have hTne : totalPrec linearWitness beta ≠ 0 := hEq.2.2.1
    have hBeta0 : beta = 0 := (mul_eq_zero.mp hRatio).resolve_right hTne
    exact hEq.1 hBeta0
  exact ⟨hValid, hLin, hAss, hbPos, hNoEq⟩

/-- Concrete nonlinear economy (`Λ_z = 7/2 > 0`) with strictly positive-definite `Σ`,
refuting Theorem 1(1). -/
noncomputable def nonlinearWitness : Economy :=
  { N := 3
    tau0 := 1
    taus := 1
    rho := 1
    S11 := 1
    S12_0 := 2
    S12_1 := 2
    S22_00 := 11 / 2
    S22_01 := 4
    S22_10 := 4
    S22_11 := 11 / 2
    L1 := 1
    L2_0 := 1
    L2_1 := 1
    Lp := 4
    Lz := 7 / 2 }

theorem counterexample_theorem1_part1 :
    isValidEconomy nonlinearWitness ∧
    satisfiesAssumption1 nonlinearWitness ∧
    nonlinearWitness.Lz > 0 ∧
    ¬ ∃ beta gamma : ℝ, isEquilibrium nonlinearWitness beta gamma := by
  have hValid : isValidEconomy nonlinearWitness := by
    refine ⟨rfl, by norm_num [nonlinearWitness], by norm_num [nonlinearWitness],
      by norm_num [nonlinearWitness], by norm_num [nonlinearWitness], rfl, ?_,
      by norm_num [nonlinearWitness], by norm_num [nonlinearWitness],
      by norm_num [nonlinearWitness], by norm_num [nonlinearWitness],
      by norm_num [nonlinearWitness]⟩
    intro v0 v1 v2 hne
    have hsq : quadForm nonlinearWitness v0 v1 v2 =
        (v0 + 2 * v1 + 2 * v2) ^ 2 + (3 / 2) * v1 ^ 2 + (3 / 2) * v2 ^ 2 := by
      unfold quadForm nonlinearWitness
      ring
    rw [hsq]
    by_contra hle
    push Not at hle
    have h1 : v1 = 0 := by nlinarith [sq_nonneg (v0 + 2 * v1 + 2 * v2), sq_nonneg v2]
    have h2 : v2 = 0 := by nlinarith [sq_nonneg (v0 + 2 * v1 + 2 * v2), sq_nonneg v1]
    have h0 : v0 = 0 := by nlinarith [sq_nonneg (v0 + 2 * v1 + 2 * v2)]
    exact hne ⟨h0, h1, h2⟩
  have hReg : isRegular nonlinearWitness := by
    unfold isRegular regDenom oneL2 corrTerm nonlinearWitness
    norm_num
  have hAss : satisfiesAssumption1 nonlinearWitness := by
    refine ⟨hReg, by norm_num [nonlinearWitness], ?_⟩
    unfold oneL2 nonlinearWitness
    norm_num
  have hLzPos : nonlinearWitness.Lz > 0 := by
    norm_num [nonlinearWitness]
  have hNoEq : ¬ ∃ beta gamma : ℝ, isEquilibrium nonlinearWitness beta gamma := by
    rintro ⟨beta, gamma, hEq⟩
    have hRatio := matching_ratio_identity hReg hEq
    rcases hEq with ⟨hb, hg, hT, _, hs, _, _⟩
    have hs_mul :
        beta * totalPrec nonlinearWitness beta * (2 * lam nonlinearWitness gamma)
          + beta * nonlinearWitness.rho
        = hatTauS nonlinearWitness
          + hatTauP nonlinearWitness beta * ((-nonlinearWitness.L1 - corrTerm nonlinearWitness)
              / regDenom nonlinearWitness)
          + nonlinearWitness.L1 * (beta * totalPrec nonlinearWitness beta)
              / (gamma * (oneL2 nonlinearWitness + nonlinearWitness.Lp)) := by
      have hmul := congrArg (fun x => x * totalPrec nonlinearWitness beta) hs
      field_simp [hT, hg] at hmul ⊢
      linarith
    rw [hRatio] at hs_mul
    have hOneL2Lp : oneL2 nonlinearWitness + nonlinearWitness.Lp = 6 := by
      unfold oneL2 nonlinearWitness; norm_num
    have hRegD : regDenom nonlinearWitness = -2 := by
      unfold regDenom oneL2 corrTerm nonlinearWitness; norm_num
    have hCorr : corrTerm nonlinearWitness = 4 := by
      unfold corrTerm nonlinearWitness; norm_num
    have hSchur : schurQuad nonlinearWitness = 3 := by
      unfold schurQuad nonlinearWitness; norm_num
    have hHTs : hatTauS nonlinearWitness = 1 := by
      unfold hatTauS nonlinearWitness; norm_num
    have hHTp : hatTauP nonlinearWitness beta = 16 * beta ^ 2 / (12 * beta ^ 2 + 49) := by
      unfold hatTauP
      rw [hRegD, hSchur]
      unfold nonlinearWitness
      have hb2 : beta ^ 2 ≠ 0 := pow_ne_zero 2 hb
      have hden : 12 * beta ^ 2 + 49 ≠ 0 := by positivity
      field_simp [hb2, hden]
      ring
    have hGD : gammaDenom nonlinearWitness beta = 1 - hatTauP nonlinearWitness beta := by
      unfold gammaDenom
      rw [hHTs, hRegD]
      unfold nonlinearWitness
      ring
    have hLam : lam nonlinearWitness gamma = 1 / (6 * gamma) := by
      unfold lam
      rw [hOneL2Lp]
      unfold nonlinearWitness
      ring
    have hEqBeta :
        beta = 5 / 6 + (8 / 3) * (16 * beta ^ 2 / (12 * beta ^ 2 + 49)) := by
      have hden_ne : 12 * beta ^ 2 + 49 ≠ 0 := by positivity
      rw [hLam, hGD, hHTs, hRegD, hCorr, hOneL2Lp, hHTp] at hs_mul
      unfold nonlinearWitness at hs_mul
      field_simp [hg, hden_ne] at hs_mul ⊢
      linarith
    have hden_pos : 12 * beta ^ 2 + 49 > 0 := by positivity
    have hden_ne : 12 * beta ^ 2 + 49 ≠ 0 := ne_of_gt hden_pos
    have hCubic : 72 * beta ^ 3 - 316 * beta ^ 2 + 294 * beta - 245 = 0 := by
      field_simp [hden_ne] at hEqBeta
      linarith
    have hFac : (2 * beta - 7) * (36 * beta ^ 2 - 32 * beta + 35) = 0 := by
      linarith
    have hQuadPos : 36 * beta ^ 2 - 32 * beta + 35 > 0 := by
      nlinarith [sq_nonneg (6 * beta - 8 / 3)]
    have hBetaVal : beta = 7 / 2 := by
      have hlin : 2 * beta - 7 = 0 :=
        (mul_eq_zero.mp hFac).resolve_right (ne_of_gt hQuadPos)
      linarith
    have hGD0 : gammaDenom nonlinearWitness beta = 0 := by
      rw [hGD, hHTp, hBetaVal]
      norm_num
    rw [hGD0, mul_zero] at hRatio
    have hBeta0 : beta = 0 := (mul_eq_zero.mp hRatio).resolve_right hT
    linarith
  exact ⟨hValid, hAss, hLzPos, hNoEq⟩

#print axioms counterexample_theorem1_part2a
#print axioms counterexample_theorem1_part1

end OstrizekSartori2026Audit
