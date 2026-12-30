# Problem 203 (further result, not counted): Monograph OP-2.6 (Law 2g): Rescaled Hurwitz and Continuous Positivity

**Source:** Monograph open problem OP-2.6 (Law 2g): continuous positivity of the 7-variable Lyapunov/Riccati Hurwitz system `Q(ω) = N(ω^2) / (p_0 D(ω^2)) > 0` for all `ε ∈ (0, 0.5]`, using the singular-perturbation rescaling `δ = ε^(1/4)`.

**Status:** A further result on the project monograph's own question, not counted as a solved open problem (since v53.246). Part only (partial Lean formalization over `ℝ` and `ℚ` plus outward-rounded interval certificates on all `5/5` critical continuous boxes (`68/68` sub-boxes, including `boundary_1e-30` unsplit `1/1`); continuous `N_k > 0` across all 119 gaps and continuous `|ρ_k| ≤ δ` on `(0, 10^(-30)]` remain open).

## What Lean checks (`Main.lean`, upgraded in v53.73)

`Main.lean` (upgraded to `Main_r4.lean`, commit `4419c46db`, Lean 4.36 + Mathlib, exit 0, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms; 12/12 exported theorems strictly `[propext, Classical.choice, Quot.sound]`) proves over `ℝ` and `ℚ`:

- `OP26Law2g.poly5_pos_of_pos_coeffs`, `poly5_pos_of_abs_remainder`, `poly5_pos_of_rel_remainder`, and `rat_poly5_pos_of_abs_remainder`: degree-5 numerator positivity on `[0, ∞)` under positive coefficients or remainder bounds.
- `OP26Law2g.quartic_D_pos_of_hurwitz` and `Qval_pos_certificate`: exact quartic Hurwitz denominator positivity and full `Q(ω) > 0` certificate.
- `OP26Law2g.rescaled_denomD_eq`, `rescaled_poly5_eq`, `rescaled_Qval_invariance`, `rescaled_H1_eq`, `rescaled_H2_eq`, `hurwitz_iff_rescaled`, and `Qval_pos_of_delta_rescaled`: exact `δ = ε^(1/4)` similarity-rescaling invariance matching the triple-cancellation-free evaluator (`p_hat[k] = δ^(12-3k) p[k]`, `D_hat[k] = δ^(24-6k) D[k]`, `N_hat[k] = δ^(45-6k) N[k]`).
- `OP26Law2g.sqrt3_real_enclosure`, `asymp_Q0_eq_three_halves`, `asymp_leading_N_rat_bounds`, `asymp_delta_rescaled_N_pos`, and `asymp_eps_le_1e30_Qval_pos`: exact leading-order asymptotic constants over `ℝ` and continuous positivity on `ε ∈ (0, 10^(-30)]` under the assumed remainder bound `|ρ_k| ≤ δ`.
- Round-4 adjugate-nullspace cancellation identities (`adj_row0_annihilates_col12`, `adj_row2_annihilates_col01`, `factored_c0_comb_dot_B`, `factored_rv0_identity`, `factored_rv_dot_Khat_G2`) matching the factored interval evaluator `eval_qpoly_r4_factored`.

## What is certified by outward-rounded interval arithmetic vs. what remains open

- Certified continuously by outward-rounded decimal interval arithmetic (`results_r4.json`, commit `9db347f7e`, with `rem.copy_negate()` fix in `iv_sinc`/`iv_cos`/`iv_sin`): **`5/5` critical continuous boxes PASS (`68/68` sub-boxes total)**:
  - `global_min_Q0_0.5`: `1/1`, `min Q0_lo = 0.511369`, `min N_rel_margin = 0.996640`.
  - `near_0.3`: `1/1`, `min Q0_lo = 1.540788`, `min N_rel_margin = 0.994420`.
  - `peak_Q0_0.1`: `1/1`, `min Q0_lo = 2.815840`, `min N_rel_margin = 0.999986`.
  - `local_min_Q0_5.6e-7`: `64/64`, `min Q0_lo = 1.496252`, `min N_rel_margin = 0.9999996`.
  - `boundary_1e-30`: `1/1` unsplit box (`0.253s`), `min Q0_lo = 0.916250`, `min N_rel_margin = 0.610833`, independently reproduced at `prec = 420`.
  - Plus `118/119` branch/Hurwitz gaps (only `[0.3, 0.5]` hit `max_dep = 6`) and `357/357` discrete interior points across all 119 gaps (0 continuity breaks).
- Still open:
  - Rigorous continuous remainder bound `|ρ_k| ≤ δ` on `(0, 10^(-30)]` (still an assumed hypothesis in `asymp_eps_le_1e30_Qval_pos`, not yet enclosed by continuous interval arithmetic).
  - Continuous full-`N_k > 0` cover across all 119 gaps of `[10^(-30), 0.5]` (`0/119` in `results_r4.json`).
  - Instantiating `rat_poly5_pos_of_abs_remainder` with exported rational interval certificates in Lean.
  - Minor residual note: `L.ad_sinc` inside `law2g_asymp.py` still uses `IV(-rem, rem)` (not patched by the Round-3/4 wrapper).
