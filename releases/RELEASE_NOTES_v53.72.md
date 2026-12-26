# Edition v53.72: Two new partial open-problem results (Problems 202 and 203)

Published 26 December 2026, 16:16:38 UTC (building on commit `2b33dbb`).

## New open problems solved in part in v53.72

Both additions cleared both independent publication gates (`STATEMENT_CHECK`: `PARTIAL | SCOPE: part`, `SECOND_SEARCH`: `YES`).

- **Problem 202 (Part):** *Three-period dynamic trading inequalities and equilibrium counterexamples in Cespa and Vives (2012)* (*Review of Economic Studies* 79(2), 539-580, `10.1093/restud/rdr040`).
  - **Lean vs. numerical/paper split:** `proofs/open-problems-solved/cespa-vives-2012-three-period-rho-inequalities/Main.lean` (1,735 lines, Lean 4.36 + Mathlib, commit `5d56e65c3`, exit 0, zero errors/warnings/`sorry`/`native_decide`, standard axioms only) proves general pole-free period-2 and boundary-sign lemmas plus a self-contained exact-rational interval arithmetic (`QI`) Poincare-Miranda edge-sign certificate for the interior tuple `(tau_v=1000, tau_u=1/500, tau^1=1/3, tau^2=1/100, tau^3=250, tau_delta=1/3, gamma=250, beta=4/5)`, certifying `a_1 < 0`, `alpha_P1 < 0`, `rho_1 < 0 < 1 < rho_2`, period-3 IVT existence with `df_3 > 0`, and strict positivity of all 10 SOCs and denominators. Both formula bugs caught in the first Round-3 audit (`detM` and `h1_11`) are patched and re-confirmed. The 2D Poincare-Miranda theorem itself, `a_3` continuity, the eq. (A.46) derivation, and global N=3 existence remain outside Lean; the Round-1 `lambda_2 < 0` witness (`lam2_lt_0_multi_eq2`, `lambda_2 approx -0.0009035`) is high-precision Python only.
  - **Page:** [Problem 202](https://sebthedoc.github.io/the-price-of-being-right/solved/cespa-vives-2012-three-period-rho-inequalities.html)

- **Problem 203 (Part):** *Continuous positivity of the 7-variable Lyapunov/Riccati Hurwitz system (Monograph OP-2.6, Law 2g)*.
  - **Lean vs. interval/open split:** `proofs/open-problems-solved/op26-law2g-asymp/Main.lean` (418 lines, Lean 4.36 + Mathlib, commit `de6df2549`, exit 0, zero errors/warnings/`sorry`/`native_decide`, standard axioms only) upgrades the proof to `R` and `Q`, proving exact `delta = epsilon^(1/4)` rescaling invariance and asymptotic positivity on `epsilon in (0, 10^(-30)]` under the assumed remainder bound `|rho_k| <= delta`. Outward-rounded overlapping decimal intervals (with the `rem.copy_negate()` fix in `iv_sinc`/`iv_cos`) certify `local_min_Q0_5.6e-7` (`256/256 PASS`, `min Q0_lo = 0.1320228`, `min N_rel_margin = 0.0882356`), along with `global_min_Q0_0.5`, `near_0.3`, and `peak_Q0_0.1` (`4/5` critical boxes). Continuous `all_N_pos` on `boundary_1e-30` (`0/1`; `N_4, N_5` pass continuously while `N_0..N_3` hit `O(delta^12)` Hessian cancellation), continuous `|rho_k| <= delta` on `(0, 10^(-30)]`, and continuous full-`N_k > 0` across all 119 gaps remain open.
  - **Page:** [Problem 203](https://sebthedoc.github.io/the-price-of-being-right/solved/op26-law2g-asymp.html)

## Open questions synced

Updated `T2-14` (Cespa and Vives 2012) in `OPEN_QUESTIONS.md` and `docs/open-questions.html`.

## Counts

- Published open problems solved: **190** (**145** in full, **45** in part), plus **2** answered earlier by others and excluded from the count (`192` entries in total).

All proofs were found, written, and checked by AI systems; no independent human referee has examined them.
