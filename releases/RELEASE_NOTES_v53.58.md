# Release Notes: Edition v53.58

**Date:** 2026-12-26 14:23:53 UTC
**Previous edition:** v53.57 (`5a1d913`)

## Summary

Edition v53.58 publishes Lean 4.36 core formalizations for monograph Results 8 and 11 under `proofs/lean/core-results/` (11 of 23 core results now have Lean-checked math: 1 checked in full, 9 core checked, and 1 core checked whose empirical prediction remains refuted on data). Result 8 keeps its prominent `Refuted on data` status badge and primary summary bucket (replicating Flynn 2005 `V-00044` with Test 1 crypto cross-exchange `T1-P2`), while displaying an additional `Lean 4 checked (core)` badge and honest bridge/audit notes.

## What changed

### 1. Lean 4.36 core formalization for Result 8 (empirical prediction remains refuted on data)

- **Result 8 (`proofs/lean/core-results/Result8.lean`)**: *More money against a mistake can make the gap take longer to halve* (Theorems 6.1 `vi:thm:scarce` and 7.1 `vi:thm:cap`).
  - 1,241 lines (60,043 bytes), SHA-256: `2c5f8d80ce1049f214e2ada8d70b9e2af9ac8577545e3cbf46ea8bc13a5b0a1e`.
  - Compiled on Lean 4.36.0 / Mathlib with exit code 0, zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms; all 18 `#print axioms` checks depend only on `[propext, Classical.choice, Quot.sound]`.
  - Independent statement check: **PASS WITH NOTES**.
  - **Proved in Lean 4:** deterministic scalar ODE theory for Equation `vi:eq:lead` (`dy/dT = max(1, (x - y)/a)` for `x > 1`, `y = x` for `x <= 1`): unique transition point `x_1(a) > 1` (`existsUnique_transition`), ample-wealth branch and invariance (`gapY_ample_invariant`, `relRate_ample_invariant`), short-wealth closed form `vi:eq:scarceshort` and its ODE and Riccati rate ODE (`hasDerivAt_yShort_T`, `hasDerivAt_rShort_riccati`, `strictMonoOn_rShort`), high-mistake limits (`tendsto_rShort_atTop`, `tendsto_yShort_div_x_atTop`), global `C^1` solution `gapY` (`hasDerivAt_gapY_lead_ode`), strict comparison theorems for rate, gap, half-life, and absolute threshold time (`relRate_lt_of_wealth_lt`, `gapY_lt_of_wealth_lt`, `halfLife_lt_of_wealth_lt`, `threshold_time_le_of_wealth_lt`), borrowing-cap formulas and sign-reversal theorems (`rCap_gt_one`, `yCap_lt_of_wealth_lt`, `rCap_gt_of_wealth_lt`), and four concrete witnesses (`witness_worked_threshold`, `witness_ample_exp2`, `witness_strict_comparison_exp`, `witness_borrowing_cap`).
  - **Empirical refutation retained prominently:** Flynn (2005) Table IV closed-end fund refutation (`V-00044`, elasticity `1.41 +/- 0.16` vs. cutoff `0.5`) and out-of-sample replication on 20 crypto spot pairs in `docs/empirical.html#prereg-2026` (`T1-P2`, elasticity `0.926 +/- 0.073` Binance-Coinbase, `1.074 +/- 0.136` Coinbase-Kraken). Result 8 remains in the `Refuted on data: 1` primary bucket on `docs/our-results.html`.
  - **Unformalized bridges and audit notes:** outside Lean is the stochastic/economic reduction to Equation `vi:eq:lead` (the limit `chi/nu -> 0` with `x` and `a` fixed), which the source explicitly notes is "worked out and not proved." Minor notes record that ODE uniqueness (Picard-Lindelof) is not separately proved, halving-time and threshold-time existence are assumed as hypotheses (`ht_1`, `ht_2`), `rate_jump_down_at_cap_border` omits the border equality condition and short-wealth side, concrete witnesses do not instantiate `halfLife_lt_of_wealth_lt`, `threshold_time_le_of_wealth_lt`, or the numerical table half-lives (8.32 to 15.53 months), and a stale header comment at lines 10 to 11 still mentions awaiting compilation on M4 despite the clean M4 compile.

### 2. Lean 4.36 core formalization for Result 11

- **Result 11 (`proofs/lean/core-results/Result11.lean`)**: *Nearly free trading does not make a price right, if the news jumps and one trader alone knows it* (Theorem 9.1 `st:thm:jumps`).
  - 612 lines (27,963 bytes), SHA-256: `25afddbc650371371e5a7b2ab1379627209ddc9dac70fccbad4407c02a389e77`.
  - Compiled on Lean 4.36.0 / Mathlib with exit code 0, zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms; all 23 `#print axioms` checks depend only on `[propext, Classical.choice, Quot.sound]`.
  - Independent statement check: **PASS WITH NOTES**.
  - **Proved in Lean 4:** OU block parameters and identities (`tauA_pos`, `tauA_le`, `inv_one_add_le_tauA_div_tau`, `sCSq_mul_tauA_eq`, `bridgeFactor_pos`, `bridgeFactor_le_one`), Step 1 deterministic closure (`sqrt_add_sq_le`, `step1_block_upper_bound`, `step1_zero_error_ceiling`), Step 3 charge-threshold guarantee (`kappa_mul_bound`, `step3_guaranteed_surplus`), Step 4 core deductions for Theorem 9.1(ii) and (iii) (`result11_variance_floor`, `result11_variance_floor_uniform`, `result11_horizon_upper_bound`, `result11_asymptotic_upper_bound`), rational separation bounds comparing `steadyBound` to `switchFloor = 0.386` (`steadyBound_vanishes`, `steadyBound_lt_switchFloor_at_0050`, `steadyBound_gt_switchFloor_at_0100`, `steadyBound_lt_switchFloor_at_0056`, `zero_charge_separation`, `switching_share_110_90_rms`), and the nonvacuous witness `pureJumpWitness` (`pureJumpWitness_floor_value`, `pureJumpWitness_nonvacuous_application`).
  - **Unformalized bridges and audit notes:** outside Lean (isolated as hypotheses in `JumpStepInputs` or definitions) are the global revenue budget (`st:lem:budget`), block Cauchy-Schwarz and Holder (4/3, 4) inequalities with `r_J(tau)/sqrt(tau) -> 0` (`st:lem:above`), Part (i) `F > sqrt(Sigma_c)` via Brownian-bridge waiting (`st:lem:wait`), Girsanov hiddenness and progressive price-cutoff truncation (`st:lem:guarantee`), the `lim inf_{H -> inf}` time-average formulation (abstracted to scalar `V`), general Levy-driven OU equilibrium existence, and external monograph constants `3.26` (Theorem 5.31, `cr:thm:cube`) and `0.386` (Theorem 6.11). Minor notes record slightly stronger `hsc_small` and unused `hSig_pos` in `JumpStepInputs`, optional `Sig_c <= Sig`, and relaxed `cutoffLoss <= gamma/4` without the unused upper bound `PiV <= F`.

## Website updates

- Added `.rbadge-lean-core` badge and honest Lean/bridge callout boxes on `docs/results/result-8-more-money-slower-halving.html` and `docs/results/result-11-nearly-free-trading-jumps.html`.
- Kept Result 8's `Refuted on data` badge and updated its top notice to cite both Flynn (2005) `V-00044` and `docs/empirical.html#prereg-2026` (`T1-P2`).
- Updated `docs/our-results.html` cards `#card-8` and `#card-11` and the verification summary bar (`Lean checked in full: 1`, `Lean core checked: 9`, `Ledger verified: 6`, `Paper proof: 6`, `Refuted on data: 1`; sum = 23; 1 full + 9 core + 1 Lean-core-checked-but-refuted = 11 theorems with Lean-checked math).
- Updated `docs/history.html`, `docs/index.html`, and `README.md` to Edition `v53.58`.
