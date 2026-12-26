# Problem 202 (Part): Cespa and Vives (2012): Three-Period Inequalities and Equilibrium Counterexamples

**Paper:** Giovanni Cespa and Xavier Vives, *Dynamic Trading and Asset Prices: Keynes vs. Hayek*, *Review of Economic Studies* 79(2), 539-580 (2012), DOI `10.1093/restud/rdr040`.

**Status:** Part only (upgraded in v53.78 with companion `Main_ivt.lean`). Global `N = 3` existence remains open, and `rho_2 >= 1` is not refuted.

## What Lean checks (`Main.lean` + companion `Main_ivt.lean`)

### Companion `Main_ivt.lean` (added in v53.78)

`Main_ivt.lean` (commit `95c8dc48b`, 5,612 lines, 829,321 bytes, Lean 4.36 + Mathlib, zero `sorry`/`admit`/`native_decide`, 5/5 audited main theorems strictly `[propext, Classical.choice, Quot.sound]`) proves in namespace `CespaVives2012` using pure exact-rational interval arithmetic and Mathlib's `intermediate_value_Icc` over `R` at Footnote 23's exact simulation parameter vector `(tau_v, tau_u, tau^1, tau^2, tau^3, tau_delta, gamma, beta) = (1/10, 2, 1/10, 0, 0, 10, 3, 9/10)`:

- `refutes_restud2012_rho1_ge_rho2_fn23`: proves existence of an exact positive 3-period linear rational expectations equilibrium `(a_1, a_2, a_3)` with all SOCs strictly positive (`det S_2 > 0`, `h_{2,11} > 0`, `det Q_1 > 0`, `b_1^T Q_1^{-1} b_1 > 0`), `alpha_{P_n} > 0`, `lambda_1 > 0`, `lambda_2 > 0`, `lambda_3 < 0`, **`rho_1 < rho_2`** (refuting the printed numerical claim `rho_1 >= rho_2 > 1`), and **`alpha_{P1} < alpha_{E1}`** (refuting Table 1's `alpha_{P1} > alpha_{E1}`).
- `refutes_restud2012_uniqueness_fn23`: proves existence of a second distinct exact positive linear equilibrium `(a_1', a_2', a_3')` at the same parameters with `a_1' < a_1`, `a_2' < a_2`, all SOCs strictly positive, `lambda_1', lambda_2', lambda_3' > 0`, `alpha_{P1}' < alpha_{E1}'`, and `rho_1' > rho_2' > 1`.
- `fn23_multiplicity_and_refutation`: combined corollary establishing multiplicity and both inequality violations simultaneously inside Footnote 23's exact box.

### Original `Main.lean` (v53.72)

`Main.lean` (1,735 lines, Lean 4.36 + Mathlib, commit `5d56e65c3`, zero errors/warnings/`sorry`, standard axioms only) proves general pole-free algebraic lemmas in namespace `CespaVivesExists` and an exact-rational Poincare-Miranda edge-sign certificate in namespace `CespaVivesCert` at `(tau_v, tau_u, tau^1, tau^2, tau^3, tau_delta, gamma, beta) = (1000, 1/500, 1/3, 1/100, 250, 1/3, 250, 4/5)` certifying `a_1 < 0`, `alpha_{P1} < 0`, `rho_1 < 0 < 1 < rho_2`, and strict positivity of all 10 SOCs and denominators.

## What remains outside Lean or open

- Global `N = 3` existence of linear equilibria with heterogeneous information and `tau_delta^{-1} > 0` remains open.
- `rho_2 >= 1` is not refuted (`cv2012_report.md` and `STATEMENT_CHECK.md` confirm float64 `rho_2 < 1` hits refine to `rho_2 > 1` at 80 digits).
- `Upsilon_11` and `Upsilon_21` were not individually checked against the final Oxford Academic typeset PDF.
- The Round-1 `lambda_2 < 0` witness and the 5-equilibrium integer/half witness `(1, 2, 1, 0, 0, 10, 3, 1/2)` are verified to 80 digits in Python (`STATEMENT_CHECK.md`), not formalized in Lean.
