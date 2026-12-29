# Problem 257: Do fix-mix strategies outperform all competitors under endogenous concave dividends?

Status: Part-solved. Edition v53.189.

Source: R. Amir, I. V. Evstigneev, T. Hens, V. Potapova, and K. R. Schenk-Hoppe, "Evolution in pecunia", PNAS 118(26), e2016514118 (June 2021), PMC8255991, doi:10.1073/pnas.2016514118. In the section "Model and Results", the authors conjecture that in i.i.d. environments fix-mix strategies outperform all other strategies, noting that a proof is not available.

*The question.* In the long-lived Evstigneev-Hens-Schenk-Hoppe (EHS) asset market model with i.i.d. states, investment rate rho in [0, 1), and strictly positive, nondecreasing, concave endogenous dividend functions D_k(s, b_k) depending on market wealth share b_k, does the fixed-point fix-mix strategy lambda* (satisfying lambda*_k = E[d_rel_k(s, lambda*)]) survive and dominate other strategies?

*The answer (in part).* For every number of assets K >= 2, every state space S, and every strictly positive, nondecreasing, concave family D_k(s, .) on [0, 1] (differentiability and strict monotonicity are not required), the short-lived growth factor R_0(s, b) satisfies the pointwise inequality log R_0(s, b) >= 1 - z(s), where z(s) = sum_k d_rel_k(s, lambda*) (b_k / lambda*_k), strictly whenever b != lambda* and b_k > 0. Taking expectations gives E[log R_0(s, b)] > 0 for all b != lambda*. Analytically, this implies almost sure survival of lambda* against all adapted competitors when rho = 0, and almost sure survival and dominance against all constant fix-mix competitors when rho in [0, 1). The long-lived case (rho in (0, 1)) against arbitrary adapted competitors remains open.

*What Lean checks.* In this folder, [`EhsGlobal.lean`](EhsGlobal.lean) compiles via `wave216-open-problem/lean_slot.sh` with exit code 0, zero forbidden tokens (no sorry, admit, native_decide, axiom, unsafe, implemented_by, or extern), and depends strictly on the three standard axioms `[propext, Classical.choice, Quot.sound]` (see [`axioms.txt`](axioms.txt)). Lean verifies:
- Core inequality: `EhsGlobal.core_log_ineq` and `EhsGlobal.core_log_ineq_strict`.
- Endpoint bound: `EhsGlobal.endpoint_bound`, `EhsGlobal.endpoint_bound_strict_of_alpha_eq_one`, and `EhsGlobal.endpoint_bound_strict_of_alpha_ne_one`.
- Pointwise inequality: `EhsGlobal.pointwise_ineq` and `EhsGlobal.pointwise_ineq_strict`.
- Concave dividend corollary and finite-state positive expected drift (for finite S and b_k > 0): `EhsGlobal.concave_tRatio_bounds`, `EhsGlobal.R0_eq_ratio`, `EhsGlobal.concave_pointwise_strict`, and `EhsGlobal.concave_expected_log_drift_pos`.
- Concrete non-vacuous example (`K = 2`, `S = 2`, state-dependent dividends): `EhsGlobal.example_expected_log_drift_pos`.

*Analytic / paper-only.* The extension of the expectation step to general measurable state spaces S, the boundary case b_k = 0 (giving +infinity), the fix-mix reduction for rho in (0, 1) (`R_rho = 1 + gamma_t (R_0 - 1)` with `gamma_t in (0, 1]`), and the Doob martingale convergence argument for almost sure survival and dominance are analytic only and are not formalized in Lean. Proofs are in [`PROOF.md`](PROOF.md).

*What remains open and caveats.*
- The long-lived case (rho in (0, 1)) against arbitrary adapted competitors mu_t remains open because b_{t+1} depends on mu_{t+1} and does not collapse to the scalar convex combination used for fix-mix competitors.
- Full-text browser verification of Amir et al. (PNAS 2021, `e2016514118`) has not yet been done to confirm whether D_k is written strictly as a function of market wealth share b_{t,k} in [0, 1] or of absolute wealth invested w_{t,k}.
- Full-text browser verification of Evstigneev, Tokaeva, Vanaei, and Zhitlukhin (Annals of Operations Research 367, 461-481, 2026; online November 2023, `10.1007/s10479-023-05689-5`) has not yet been done to confirm it does not already prove this survival or dominance result for the same long-lived concave endogenous-dividend model.

*Verification.* Independent Gate review passed on 29 December 2026 with prior-work and modeling caveats noted above. No human expert has reviewed this result.
