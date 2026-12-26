# Release Notes: Edition v53.60

**Date:** 26 December 2026, 14:30:27 UTC
**Previous edition:** v53.59 (`813afa9`)

## Summary

Edition v53.60 publishes Lean 4.36 core formalizations for Results 5, 10, 13, 17, and 18 under `proofs/lean/core-results/` (3,222 lines, 144,163 bytes, 120 standard-axiom `#print axioms` checks, all independently audited as **PASS WITH NOTES** vs live MathML):

- 18 of 23 core monograph theorems now have Lean-checked math (1 full Lean check: Result 4; 16 core Lean checks: Results 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18; 1 empirically refuted with Lean-checked core math: Result 8).
- Primary bucket counts on `docs/our-results.html`: `1 + 16 + 2 + 3 + 1 = 23` (`Ledger verified`: Results 19 first half, 23; `Paper proof`: Results 20, 21, 22).

### 1. Lean 4.36 core formalization for Result 5

- **Result 5 (`proofs/lean/core-results/Result5.lean`)**: *Returns alone cannot certify a price* (Theorem 11.2 `cr:thm:tests`, `cr:prop:terminal`, `cr:prop:panel`).
  - 922 lines (46,574 bytes), SHA-256: `be437435a907f6c70f7106d470989164c5dc2eb49310115554482534a57b4551`.
  - Compiled on Lean 4.36.0 / Mathlib with exit code 0, zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms; all 15 `#print axioms` checks depend only on standard axioms (`[propext, Classical.choice, Quot.sound]`; `terminal_payout_eq` uses `[propext, Quot.sound]`).
  - Independent statement check: **PASS WITH NOTES**.
  - **Proved in Lean 4:** AR(1) difference variance and covariance identities (`ar1_diff_var`, `ar1_diff_cov`), Gershgorin equivalence and elementary eigenvalue bound (`gershgorin_cond_iff`, `gershgorin_bound_of_eigenvector`, `errCorrMatrix_row_abs_sum_le`, `eigenvalue_abs_le_half`), log inequalities (`log_ineq_lower`, `log_ineq_upper`), spectral KL and Frobenius bounds (`kl_spectral_eq`, `kl_spectral_le_half_sum_sq`, `trace_sq_eq_frobenius_sq`, `errCorrMatrix_half_frobenius_le_klBound`, `theorem5_kl_bound`), power-bound monotonicity wrapper (`theorem5_power_bound`), choice and existence (`theorem5_choice`, `theorem5_choice_exists`), abstract terminal payout backward induction (`terminal_payout_eq`), panel Jensen derivative and strict antitonicity (`panel_kl_deriv_neg`, `panel_kl_strictAnti`), and four concrete witnesses (`witness_threshold_16`, `witness_table1_theta099`, `witness_theorem5_choice`, `witness_panel_kl_deriv_neg`).
  - **Unformalized bridges and audit notes:** `theorem5_kl_bound` takes the eigenvalue vector `e` as hypothesis rather than invoking the spectral theorem on `errCorrMatrix`, and does not formalize Gaussian KL divergence `KL(P_1 || P_0)`; `theorem5_power_bound` takes Pinsker's inequality as `hPinsker`; `terminal_payout_eq` uses an abstract conditional-expectation interface with exact equality; `panel_kl_deriv_neg` and `panel_kl_strictAnti` cover only the Jensen step, leaving the Sherman-Morrison whitening reduction outside Lean.

### 2. Lean 4.36 core formalization for Result 10

- **Result 10 (`proofs/lean/core-results/Result10.lean`)**: *There is a ceiling on what knowledge can earn* (Theorem 3.2 `wi:thm:contract`).
  - 694 lines (29,375 bytes), SHA-256: `7391c8c930e5f6381f0fee49a9ea77d2c8e1700370012efa45791f5434b0065c`.
  - Compiled on Lean 4.36.0 / Mathlib with exit code 0, zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms; all 27 `#print axioms` checks depend only on `[propext, Classical.choice, Quot.sound]`.
  - Independent statement check: **PASS WITH NOTES**.
  - **Proved in Lean 4:** finite-space orthogonality and Pythagorean decomposition (`expected_profit_eq_price_change_cov`, `pythagorean_error_decomp`, `M1_le_M0`), weighted Cauchy-Schwarz and headline ceiling (`weighted_cauchy_schwarz_abs`, `theorem_wi_thm_contract_part1_abs`, `theorem_wi_thm_contract_part1`, `theorem_wi_thm_contract_part1_of_trading`), binary bound `G <= S / 2` (`binary_initial_miss_le_quarter`, `theorem_wi_thm_contract_part1_binary_le_half`), discrete bathtub principle (`bathtub_pointwise`, `bathtub_general_le`, `bathtub_expectation`), standard normal tail first moment and crossing `M_1 < 1/4 - 1/(2*pi)` (`hasDerivAt_neg_stdNormalPdf`, `stdNormal_tail_first_moment`, `cap_two_strictly_below_half`, `threshold_crossing_iff`), algebraic optimization for lasting news (`lasting_news_ceiling_from_quadratic`, `lasting_news_ceiling_tightness`), and three tight witnesses (`workedWitness_achieves_ceiling`, `lastingNewsWitness_tight`, `bathtubWitness_le`).
  - **Unformalized bridges and audit notes:** continuous-time stochastic calculus (filtration, martingale property of `N_t`, Ito isometry) is represented by the finite-space post-martingale hypotheses of `ContractModel` with deterministic `p_0` and `S = sqrt(E[N^2])`; `theorem_wi_thm_contract_part2_of_tail` assumes the Gaussian bathtub inequality and executes the tail-integral rewrite step (Levy's characterization, Brownian augmentation, and quantile relation are outside Lean); `bathtubWitness_le` tests `bathtub_general_le` with `t = 0` rather than `bathtub_expectation`.

### 3. Lean 4.36 core formalization for Result 13

- **Result 13 (`proofs/lean/core-results/Result13.lean`)**: *One condition says when a wrong price can stand still* (Theorems 3.1 `z:thm:cond`, 6.1 `z:thm:amount`, and 2.1 `wl:thm:cond`).
  - 628 lines (26,333 bytes), SHA-256: `0696e7b891585cbe5c390811c575262349b8d07dd41964bd2eecf289254d9d70`.
  - Compiled on Lean 4.36.0 / Mathlib with exit code 0, zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms; all 15 `#print axioms` checks depend only on `[propext, Classical.choice, Quot.sound]`.
  - Independent statement check: **PASS WITH NOTES**.
  - **Proved in Lean 4:** steady-state rest-point equivalence (`believer_rest_iff_g_eq`), error ceiling bounds (`steady_state_e_le_ec`, `steady_state_e_eq_ec_of_x_pos`), necessity and sufficiency of `G(e) >= a` on `(0, e_c]` (`positive_steady_state_necessity`, `positive_money_steady_state_necessity`, `positive_steady_state_sufficiency`, `positive_steady_state_iff`), `R_0 > 1` standing-error corollary (`standing_error_of_R0_gt_one`), smooth-branch algebraic/Lyapunov-derivative/rest-point ingredients of Section 5 (`fixed_unit_dx_identity`, `one_sub_Lx_pos`, `lyapunov_deriv_eq`, `rest_point_gt_iff_G_gt`), and four exact-rational witnesses (`witness_standing_error_exists`, `witness_standing_error_necessity_inst`, `witness_collapse_no_steady_state`, `witness_reinforcement`).
  - **Unformalized bridges and audit notes:** global ODE existence/uniqueness and full trajectory convergence in `z:thm:amount` (`e(t) -> 0` or `e(t) -> min(e_0, e_2)`) are outside Lean; `positive_steady_state_iff` keeps `s.e <= p.e_c` on the left-hand side to accommodate `w = 0` (while `positive_money_steady_state_necessity` derives it from `0 < s.w`); `SteadyState.dw_zero_of_x_pos` uses `p.L * w` (agreeing with `x` when `delta = 0` or `x = L * w`); `Params` omits boundedness of `b` while adding nonnegativity and continuity assumptions.

### 4. Lean 4.36 core formalization for Result 17

- **Result 17 (`proofs/lean/core-results/Result17.lean`)**: *A mistake can come back with no new cause* (Theorem 5.1 `en:thm:pause` and permanence boundary `en:thm:no`).
  - 568 lines (24,585 bytes), SHA-256: `44c60f3a75a1ddd182bac116d072b8b4ee507ba627ffe36cd8425c5b78237b06`.
  - Compiled cleanly on the first attempt on Lean 4.36.0 / Mathlib with exit code 0, zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms; all 27 `#print axioms` checks depend only on `[propext, Classical.choice, Quot.sound]`.
  - Independent statement check: **PASS WITH NOTES**.
  - **Proved in Lean 4:** zero-error ODE uniqueness and solution identities (`linear_decay_unique`, `pause_ode_unique`, `pause_ode_net_eq`, `pause_solution_satisfies_ode`), pause-time positivity and sign transitions (`T_pause_nonneg`, `T_pause_pos`, `exp_gap_mul_T_pause`, `pauseNet_at_T_pause`, `slow_lt_stock_before_T_pause`, `slow_gt_stock_after_T_pause`), headline return bound, sharpness, crossing time, and permanence boundary (`result17_no_end_lasts`, `result17_sharpness_no_quick`, `result17_crossing_time`, `end_lasts_iff`, `permanence_when_all_fast`, `result17_iff_slow_tail`), scaling and monotonicity (`T_pause_mul_ratio`, `T_pause_strictMono_a2`, `T_pause_strictMono_ratio`), static zero-error stake payoff (`zero_error_stake_negative_payoff`), and three nonvacuous witnesses (`witness1_return`, `witness2_sharpness`, `witness3_permanence`).
  - **Unformalized bridges and audit notes:** ODE uniqueness lemmas quantify globally over `t : R` rather than locally on `[0, T]` or `[0, inf)`, and `result17_no_end_lasts` is stated directly on closed-form `pauseDecay` (using the weaker hypothesis `F_2 <= V`); pre-pause cohort buildup is represented by starting at `t = 0` with `F_2 > 0`; `EndLasts` fixes `x = 0`; the computed recurrence statistic (126 of 220 random markets) is outside Lean scope.

### 5. Lean 4.36 core formalization for Result 18

- **Result 18 (`proofs/lean/core-results/Result18.lean`)**: *No bet pays while an error grows fast enough* (Theorem 7.8.1 `s:thm:grows`).
  - 410 lines (17,296 bytes), SHA-256: `d7fba95a4d5310bbf20ee15920c864c371735df16ee0704b8ec231e881c53e1c`.
  - Compiled on Lean 4.36.0 / Mathlib with exit code 0, zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms; all 36 `#print axioms` checks depend only on `[propext, Classical.choice, Quot.sound]`.
  - Independent statement check: **PASS WITH NOTES**.
  - **Proved in Lean 4:** error-share, price, payout-yield, log-price derivative, relative price growth, and crash fractional drop identities (`priceFromError_eq_iff`, `errorShare_priceFromError`, `payoutYield_eq`, `hasDerivAt_log_price`, `hasDerivAt_price_rel_growth`, `crash_fractional_drop`), short flow return equivalences (`short_pre_crash_excess`, `shortFlowReturn_eq_total`, `shortFlowReturn_ge_iff_le_profitArch`, `shortFlowReturn_lt_iff_profitArch_lt`), completion of the square, peak error share, and arch roots (`profitArch_complete_square`, `profitArch_le_threshold`, `profitArch_at_peak`, `peakErrorShare_mem_Ico`, `peakErrorShare_mem_Ioo`, `profitArch_root_left`, `profitArch_root_right`), headline theorem, converse, and attainability (`no_bet_pays_growing_error`, `no_bet_pays_growing_error_iff`, `short_pays_at_peak_of_le_threshold`), threshold corollaries and sensitivities (`thresholdGrowth_zero_hazard_zero_cost`, `thresholdGrowth_zero_hazard_le_quarter`, `thresholdGrowth_strictMono_hazard`, `partial_collapse_lowers_threshold`, `no_bet_pays_when_hurdle_high`, `stationary_break_even`), and eight exact-rational witnesses (`witness_simple`, `witness_worked_m0`, `witness_worked_m2`, `witness_worked_m5`, `witness_worked_m10`, `witness_worked_m175_pays`, `witness_worked_m25_pays`, `witness_sharp_m0`).
  - **Unformalized bridge:** the continuous-time Poisson jump-process interpretation identifying the instantaneous expected crash return with `m * x` remains a modeling assumption outside Mathlib; the fractional crash drop `(P - W) / P = x` itself is proved in `crash_fractional_drop`.

## Website updates

- Added `.rbadge-lean-core` badge and honest Lean/bridge callout boxes on `docs/results/result-5-returns-alone-cannot-certify.html` (retaining `Ledger verified`), `docs/results/result-10-ceiling-on-knowledge-earnings.html` (retaining `Ledger verified`), `docs/results/result-13-condition-wrong-price-stands-still.html` (retaining `Ledger verified`), `docs/results/result-17-mistake-returns-no-new-cause.html` (retaining `Paper proof`), and `docs/results/result-18-no-bet-pays-growing-error.html` (retaining `Paper proof`, updating status prose to reflect the new Lean 4 core formalization).
- Updated `docs/our-results.html` cards `#card-5`, `#card-10`, `#card-13`, `#card-17`, and `#card-18`, and updated the verification summary bar (`Lean checked in full: 1`, `Lean core checked: 16`, `Ledger verified: 2`, `Paper proof: 3`, `Refuted on data: 1`; sum = 23; 1 full + 16 core + 1 Lean-core-checked-but-refuted = 18 theorems with Lean-checked math).
- Updated `docs/history.html`, `docs/index.html`, and `README.md` to Edition `v53.60`.
