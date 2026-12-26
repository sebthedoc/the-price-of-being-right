# Problem 203 (Part): Monograph OP-2.6 (Law 2g): Rescaled Hurwitz and Continuous Positivity

**Source:** Monograph open problem OP-2.6 (Law 2g): continuous positivity of the 7-variable Lyapunov/Riccati Hurwitz system `Q(ω) = N(ω^2) / (p_0 D(ω^2)) > 0` for all `ε ∈ (0, 0.5]`, using the singular-perturbation rescaling `δ = ε^(1/4)`.

**Status:** Part only (partial Lean formalization over `ℝ` and `ℚ` plus outward-rounded interval certificates on sub-regions; continuous `N_k > 0` across all 119 gaps, `boundary_1e-30`, and continuous `|ρ_k| ≤ δ` remain open).

## What Lean checks (`Main.lean`)

`Main.lean` (418 lines, Lean 4.36 + Mathlib, exit 0, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms; axioms strictly `[propext, Classical.choice, Quot.sound]`, commit `de6df2549`) proves over `ℝ` and `ℚ`:

- `OP26Law2g.poly5_pos_of_pos_coeffs`, `poly5_pos_of_abs_remainder`, `poly5_pos_of_rel_remainder`, and `rat_poly5_pos_of_abs_remainder`: degree-5 numerator positivity on `[0, ∞)` under positive coefficients or remainder bounds.
- `OP26Law2g.quartic_D_pos_of_hurwitz` and `Qval_pos_certificate`: exact quartic Hurwitz denominator positivity and full `Q(ω) > 0` certificate.
- `OP26Law2g.rescaled_denomD_eq`, `rescaled_poly5_eq`, `rescaled_Qval_invariance`, `rescaled_H1_eq`, `rescaled_H2_eq`, `hurwitz_iff_rescaled`, and `Qval_pos_of_delta_rescaled`: exact `δ = ε^(1/4)` similarity-rescaling invariance matching the triple-cancellation-free evaluator (`p_hat[k] = δ^(12-3k) p[k]`, `D_hat[k] = δ^(24-6k) D[k]`, `N_hat[k] = δ^(45-6k) N[k]`).
- `OP26Law2g.sqrt3_real_enclosure`, `asymp_Q0_eq_three_halves`, `asymp_leading_N_rat_bounds`, `asymp_delta_rescaled_N_pos`, and `asymp_eps_le_1e30_Qval_pos`: exact leading-order asymptotic constants over `ℝ` and continuous positivity on `ε ∈ (0, 10^(-30)]` under the assumed remainder bound `|ρ_k| ≤ δ`.

## What is certified by outward-rounded interval arithmetic vs. what remains open

- Certified continuously by outward-rounded decimal interval arithmetic (with `rem.copy_negate()` fix in `iv_sinc`/`iv_cos`): `local_min_Q0_5.6e-7` (`256/256` overlapping sub-boxes PASS, `min Q0_lo = 0.1320228`, `min N_rel_margin = 0.0882356`), plus `global_min_Q0_0.5`, `near_0.3`, and `peak_Q0_0.1` (`4/5` critical boxes), unique vertex branch `φ* > 0` and continuous Hurwitz stability on `(0, 10^(-30)]`, and `357/357` discrete interior points across the 119 gaps.
- Still open:
  - Continuous `all N_k > 0` on `boundary_1e-30` (currently `0/1`; `N4, N5` pass continuously, `N0..N3` fail due to `O(δ^12)` Hessian cancellation).
  - Rigorous continuous remainder bound `|ρ_k| ≤ δ` on `(0, 10^(-30)]` (currently an assumed hypothesis in `asymp_eps_le_1e30_Qval_pos`, checked numerically at 3 discrete points).
  - Continuous full-`N_k > 0` cover across all 119 gaps of `[10^(-30), 0.5]`.
  - Instantiating `rat_poly5_pos_of_abs_remainder` with exported rational interval certificates in Lean.
