# Release Notes: Edition v53.57

**Date:** 2026-12-26 14:22:12 UTC
**Previous edition:** v53.56 (`6bd2cae`)

## Summary

Edition v53.57 publishes the Lean 4.36 core formalization of monograph Result 12 under `proofs/lean/core-results/` (bringing Lean coverage to 9 of 23 core results: 1 checked in full, 8 core checked), and adds two pre-registered, strictly out-of-sample public-data empirical tests (crypto cross-exchange basis gaps and Kalshi/Polymarket resolved binary markets) to `docs/empirical.html`, `docs/test-it.html`, and `EMPIRICAL_TESTS.md`.

## What changed

### 1. Lean 4.36 core formalization for Result 12

- **Result 12 (`proofs/lean/core-results/Result12.lean`)**: *More frequent trading can leave a price less right* (Theorem CC.3, `core:thm:III`, drawing on `thm:law3-affine` and `sec:law3-descent`).
  - 770 lines (36,455 bytes), SHA-256: `aafbd230f430ea822500dfc525a966399ce49010595c6dcedf8d53cde1464ab4`.
  - Compiled on Lean 4.36.0 / Mathlib with exit code 0, zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms; all 16 `#print axioms` checks depend only on `[propext, Classical.choice, Quot.sound]`.
  - Independent statement check: **PASS WITH NOTES**.
  - **Proved in Lean 4:** exact definitions and derivatives of `g_n(r)`, `Q_n(r)`, and `Theta(r,q)^2` (`g_strictMono_in_n`, `hasDerivAt_g`, `hasDerivAt_thetaSq`); unique stationary roots `r_n*(q)` in `(1/(n+1), 1)` for `n = 1` and all `n >= 2` (`exists_unique_root_g_one`, `exists_unique_root_g`); strict anti-monotonicity of roots (`root_strict_anti`); strict descent of aggregate and per-insider profit (`aggProfit_strict_anti`, `pi_strict_anti`); algebraic duopoly profit and MSE ceiling bounds (`duopoly_profit_ceiling`, `duopoly_mse_ceiling`); rationalization identity `theta_one_eq_rational` for `C_2`, IVT bracket `0.5303 < rbar_2 < 0.5304` (`exists_duopoly_limit_root`), and `1/(1 - rbar_2) < 2.130` (`duopoly_mse_const_bound`); arithmetic identity `first_order_mse_coeff` (`(1/3)(25/6 - 1/2) = 11/9`); and literal checks `table2_exact_values` and `worked_example_entry_reversal`.
  - **Unformalized bridges and notes:** outside Lean are the Bayesian filtering reduction, Bellman FOC/SOC, and uniqueness of symmetric affine Markov equilibrium (`thm:law3-affine`, `ua:lem:path`); the `O(D^2)` asymptotic Taylor expansions for `r_1*(q)`, `pi_1(Delta)`, and `f_1(q)`; the full entry-game equilibrium argument ruling out `n >= 3` via `pi_strict_anti`; and the eventual crowding-out statement for every `K < G_max`. Minor statement-check notes observe that `duopoly_profit_ceiling` and `duopoly_mse_ceiling` take `r_2 <= rbar` as a hypothesis, `duopoly_mse_const_bound` is not chained with `1 - exp(-nu*Delta) <= nu*Delta`, `visible_entry_unique_entrant` is a 2-line arithmetic lemma, and `table2_exact_values` / `worked_example_entry_reversal` check hardcoded literals via `norm_num` rather than instantiating `mseShare` or `perInsiderProfit`.
  - **Source HTML formula check:** The independent statement check flagged three missing-square-root typos in the plain-text source extraction `result-12-more-frequent-trading-less-right.txt` (`Theta(r,q)^2` denominator, derivative denominator `(1 - q*sqrt(r))^3`, and `C_2` factor `1 + sqrt(rbar_2)`). Inspection of the live page `docs/results/result-12-more-frequent-trading-less-right.html` confirmed that all three formulas are already rendered correctly in MathML (`(1 - q*sqrt(r))^2`, `(1 - q*sqrt(r))^3`, and `sqrt(rbar_2) * sqrt((1 + sqrt(rbar_2))/(1 - sqrt(rbar_2)))`), so no formula edit to the HTML was needed.

### 2. Two pre-registered public-data empirical tests

- Added a new section on `docs/empirical.html#prereg-2026` (plus summary paragraphs on `docs/test-it.html` and `EMPIRICAL_TESTS.md`) reporting two strictly out-of-sample tests frozen in `PRE_REG.md` (SHA-256 `2d742ac70186a32da4c312ac6ab585be5f05a85b9e3fe2d2b65652851bc72daa`, committed at `443004ea4`) and `PRE_REG_ADDENDUM.md` (API deprecation substitutions committed before Test 2 analysis). No raw datasets are committed to this public repository.
- **Test 1 (crypto cross-exchange visible gaps, 20 liquid pairs, 3 exchanges):**
  - Binance-Coinbase 4,320h (6 months; OOS = 2,160h, `n_out = 1,043`) and Coinbase-Kraken 719h (30 days; OOS = 360h, `n_out = 164`).
  - **T1-P1 (`fail`, post-hoc lag diagnostic):** raw 1h close `+65.25 sigma` (SE 4.46, BC) and `+55.51 sigma` (SE 5.16, CK). Post-hoc 1h-lagged execution yields `-10.97 bps` net (SE 0.59, 16.8% profitable, `-47.39 sigma`, SE 4.49); 82.45% of `> 20 bps` gaps vanish within 1h.
  - **T1-P2 (`fail`, replicates `V-00044`):** `beta_size = 0.926 +/- 0.073` (BC, 95% CI `[0.794, 1.085]`), `1.074 +/- 0.136` (CK, 95% CI `[0.794, 1.325]`), `1.002 +/- 0.068` (`h = 24h`), refuting `< 0.5`.
  - **T1-P3 (`pass`, shared with linear OU):** `beta_sigma = 1.020 +/- 0.043` (BC, `n = 20`) and `1.064 +/- 0.053` (CK, `n = 20`).
  - **T1-P4 (`fail` / inconclusive):** `dTheta = -0.060 +/- 0.028` (BC) and `+0.017 +/- 0.031` (CK).
- **Test 2 (prediction markets, 5,005 resolved binary contracts):**
  - Kalshi: 2,385 settled non-parlay contracts with executable trade tapes (2,088 with positive `k_eff`); Polymarket: 2,620 resolved contracts (2,419 with `p_24h`, 1,052 with `p_7d`).
  - **T2-P1:** higher Brier score in `Q4` vs `Q1` on every venue, horizon, and cost proxy (`p <= 0.003`). Primary Kalshi `p_mid` (`k_liq`): `dBS = +0.0395`, `dREL_bc = +0.0034` (**pass**); Kalshi `p_mid` (`k_eff`): `dBS = +0.1079` (12.5x), `dREL_bc = -0.0009` (**fail** on strict `REL_bc` clause); Polymarket `p_24h`: `dBS = +0.1762`, `dREL_bc = +0.1636` (**pass**, sampling skew noted); Polymarket `p_7d`: `dBS = +0.0709`, `dREL_bc = -0.0130` (**fail** on strict `REL_bc` clause). Murphy decomposition shows the 12.5x Kalshi Brier jump comes from lower Resolution (`0.247 -> 0.139`), not higher `REL_bc`.
  - **T2-P2 (`inconclusive`):** Kalshi `p_mid` (`n = 1,067`): `beta_k(REL) = 1.539 +/- 0.492`, `beta_k(BS) = 1.985 +/- 0.350`; Polymarket post-close spread constant (0.001).
  - **T2-P4:** Polymarket `p_24h` `t = +0.52` / `-1.27` (**pass**), `p_7d` `t = -1.07` / `-2.52` (**pass**); Kalshi raw trade-weighted `t = +7.13` / `+5.24` (**fail**), post-hoc 38-series equal-weighted mean net PnL `-0.0067` (SE `0.0361`, `t = -0.18`).

## Website updates

- Added `.rbadge-lean-core` badge and honest Lean/bridge callout block on `docs/results/result-12-more-frequent-trading-less-right.html`.
- Updated `docs/our-results.html` card `#card-12` and the verification summary bar (`Lean checked in full: 1`, `Lean core checked: 8`, `Ledger verified: 7`, `Paper proof: 6`, `Refuted on data: 1`; sum = 23).
- Updated `docs/empirical.html`, `docs/test-it.html`, `EMPIRICAL_TESTS.md`, `docs/history.html`, `docs/index.html`, and `README.md` to Edition `v53.57`.
