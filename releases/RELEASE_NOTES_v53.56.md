# Release Notes: Edition v53.56

**Date:** 2026-12-26 14:18:36 UTC
**Previous edition:** v53.55 (`ec19f46`)

## Summary

Edition v53.56 publishes one additional Lean 4.36 core formalization of a main monograph theorem (Result 7) under `proofs/lean/core-results/`, bringing Lean coverage to 8 of 23 core results (1 checked in full, 7 core checked). It also adds verified disagreement #5 (Moallemi, Robinson, and Zhu, 2026, Theorem 10 and Proof B.6) to `DISAGREEMENTS.md` and `docs/disagreements.html`, with its Lean 4.36 counterexample file under `proofs/disagreements/`.

## What changed

### 1. Lean 4.36 core formalization for Result 7

- **Result 7 (`proofs/lean/core-results/Result7.lean`)**: *The cost and risk of correcting, and not the size of the mistake, can set the error* (Theorem 7.2, `cr:thm:risk`; Assumption `cr:ass:risk`).
  - 952 lines (47.5 KB), SHA-256: `41f548f66e1e69912b112e5fcee59ea58ccab679b975e1a5444394bf8547e42d`.
  - Compiled on Lean 4.36.0 / Mathlib with exit code 0, zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms; all 25 `#print axioms` checks depend only on `[propext, Classical.choice, Quot.sound]`.
  - Independent statement check: **PASS WITH NOTES** (run prior to compilation; file header docstring still describes the file as an uncompiled draft).
  - **Proved in Lean 4:** mean-variance optimal demand and certainty equivalent (`mv_optimal_demand_unique`, `mv_total_risk_bearing_demand`); zero-net-supply market clearing and positive-supply shift (`clearing_iff`, `clearing_existsUnique`, `clearing_positive_supply`, `corrector_holding`, `absorbed_share_*`); finite discrete probability space `FinProb` with linearity, triangle/Jensen, and Cauchy-Schwarz; two-sided L1 bounds and L2 decomposition (`L2_decomp`, `L2_error`, `gap_two_sided_bound`); capacity requirement equivalence (`share_iff`, `capacity_requirement_of_gap_le`); free-entry equilibrium existence, uniqueness, closed form `R*`, MSE cap `min(V_1, 2*chi*g*omega^2)`, mistake-size independence, positive floor, population floor, RMS formula, and comparative statics (`result7_free_entry`, `result7_mistake_independence`, `result7_positive_floor`, `result7_population_floor`, `result7_rms_eq_min`); scalar CARA-normal threshold inequality (`cara_normal_gt_mv`); worked-table witnesses (rows 1-5), 4-state `uniformFin4` variance `17/2500` (`witness_four_state_ED2`), and direct active-entry instantiation `witness_result7_active_entry`.
  - **Unformalized bridges and notes:** general `MeasureTheory` / infinite probability spaces with integrability `E[f^2] < infinity`; explicit payoff shock `eta` deriving `mvUtility`; bridge lemma identifying `E[maxCertaintyEquiv]` with `expectedEntryPayoff`; full CARA-normal equilibrium derivation (Grossman and Miller, 1988, eq. 19). Minor statement-check notes: `clearing_existsUnique` places the price formula inside the `exists!` predicate (standalone equivalence is proved in `clearing_iff`), `result7_free_entry` takes `ED2` as a positive real parameter rather than directly from `FinProb`, and worked-table rows 1-4 check formulas directly while `witness_result7_active_entry` instantiates `result7_free_entry`.

### 2. New verified disagreement #5

- Added **Ciamac C. Moallemi, Dan Robinson, and Brian Zhu (2026)**, *Uniform-Loss Automated Market Making for Prediction Markets*, `arXiv:2607.17428v2` (23 July 2026; extended abstract at AFT 2026, LIPIcs Vol. 395, Paper No. 14, pp. 14:1-14:3, `doi:10.4230/LIPIcs.AFT.2026.14`), **Theorem 10**, p. 13 (and **Proof B.6**, pp. 31-32), to `DISAGREEMENTS.md` and `docs/disagreements.html` in the uniform `(a)-(e)` format.
- Published the Lean 4.36 counterexample file at `proofs/disagreements/moallemi-robinson-zhu-2026-uniform-loss/Main_thm10.lean` (SHA-256: `bc114db265093795e8b48adcb8f87fba540d587851fc19ef4470907f3aacd605`), proving `Thm10Counterexample.thm10_false` (strictly concave `V(p) = (p(1-p))^(1/4)` refuting Theorem 10 on the logistic/CPMM eigenpair `G(p) = p(1-p)`, `beta = 1/4`, `V_star(p) = 2*sqrt(p(1-p))`, with `sup <= 3/16 < 1/4`) and `Thm10Counterexample.proof_b6_boundary_term_ne_zero` (`[-V_star(p)*V_star'(p)]_eps^{1-eps} = 4*(1 - 2*eps)`). `#print axioms thm10_false` depends only on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, and zero `native_decide`.
- Independent statement check: `VERDICT: YES`. Prior-correction search: `VERDICT: YES`. No author has been contacted.

## Website updates

- Added `.rbadge-lean-core` badge and honest Lean/bridge callout block on `docs/results/result-7-cost-and-risk-set-error.html`.
- Updated `docs/our-results.html` card `#card-7` and the verification summary bar (`Lean checked in full: 1`, `Lean core checked: 7`, `Ledger verified: 8`, `Paper proof: 6`, `Refuted on data: 1`; sum = 23).
- Updated `docs/history.html`, `docs/index.html`, and `README.md` to Edition `v53.56`.
