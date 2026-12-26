# Problem 202 (Part): Cespa and Vives (2012): Three-Period Inequalities and Equilibrium Counterexamples

**Paper:** Giovanni Cespa and Xavier Vives, *Dynamic Trading and Asset Prices: Keynes vs. Hayek*, *Review of Economic Studies* 79(2), 539-580 (2012), DOI `10.1093/restud/rdr040`.

**Status:** Part only (partial Lean formalization and certified interior box edge-sign hypotheses; global N = 3 existence, 2D Poincare-Miranda, and A.46 derivation remain outside Lean).

## What Lean checks (`Main.lean`)

`Main.lean` (1,735 lines, Lean 4.36 + Mathlib, exit 0, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms; axioms strictly `[propext, Classical.choice, Quot.sound]`, commit `5d56e65c3` with both `detM` and `h1_11` formulas corrected and independently confirmed) proves:

- General pole-free algebraic lemmas in namespace `CespaVivesExists`: complete-the-square lower bounds on `1 + κ + γ * τ_u * Δa_3` (`complete_square_lam3_num`, `lam3_num_lower_bound`, `lam3_num_pos_of_large_da2`, `lam3_num_pos_of_large_a1`, `lam3_num_pos_of_small_tau_delta`), pole-free period-2 denominator positivity and decomposition (`G2_tilde_den_pos`, `G2_tilde_decomp`, `G2_tilde_equiv_G2`, `B_le_M2`), period-2 boundary sign inequalities (`G2_tilde_at_zero_neg`, `G2_tilde_upper_pos`), and the `τ² = 0`, `a_1 = 0`, `τ_v ≤ T_2`, `β * ρ_2 ≥ 1` positivity lemma (`u1_sub_u2_at_zero`, `F1_tilde_tau2_zero_pos_of_Tv_le_T2`).
- Self-contained, sound exact-rational interval arithmetic (`CespaVivesCert.QI`, `InQI`) certifying the interior counterexample at `(τ_v, τ_u, τ¹, τ², τ³, τ_δ, γ, β) = (1000, 1/500, 1/3, 1/100, 250, 1/3, 250, 4/5)` on the compact box `[-482/100000, -481/100000] × [26322/100000, 26323/100000] × [1667329/100000, 1667331/100000]`.
- `CespaVivesCert.period3_exists_in_box` (via Mathlib `intermediate_value_Icc`) and `CespaVivesCert.interior_poincare_miranda_certificate`: proves period-3 existence and `df3 > 0`, the Poincare-Miranda edge signs for `G2_tilde` and `G1`, `a_1 < 0`, `alpha_P1 < 0`, `rho_1 < 0 < 1 < rho_2`, and strict positivity of all 10 second-order conditions and denominators (including corrected `detM = detK / detS1` in `[3679, 3683]` and `h1_11 = (s11_t * k22 - s12_t * k21) / detK` in `[495.17, 495.19]`).

## What remains outside Lean or open

- The 2D Poincare-Miranda theorem itself, `HasDerivAt (f3 a1 a2) (df3 a1 a2 a3) a3`, and continuity of the implicit function `a3(a1, a2)` are not formalized in Lean.
- The derivation of the specialized rational expressions (`f3`, `G2_tilde`, `G1`, `alpha_P1`, `rho1`, `rho2`, `lam2`, `lam3`) from Cespa and Vives (2012) eq. (A.46) is not formalized in Lean.
- Global N = 3 continuous existence remains unformalized in Lean (the 2,000/2,000 boundary sweep is numerical).
- Note on `λ_2 < 0`: on the Round-2/3 interior counterexamples (including the Lean-certified box), `λ_2 > 0`. The separate `λ_2 < 0` witness (`lam2_lt_0_multi_eq2`, `λ_2 ≈ -0.0009035`) comes from Round-1 high-precision Python checks against direct eq. (A.46) with all SOCs strictly positive, and is not formalized in Lean.
