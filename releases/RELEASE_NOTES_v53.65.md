# Release Notes: Edition v53.65

**Date:** 26 December 2026, 14:53:50 UTC
**Previous edition:** v53.64 (`ffb51d4`)

## Summary

Edition v53.65 publishes Wave 3 of our Lean 4.36 core theorem upgrades under [`proofs/lean/core-results/`](../proofs/lean/core-results/). All 22 newly formalized core proofs were upgraded and independently re-verified with zero errors, zero warnings, zero `sorry`, `admit`, `native_decide`, or custom axioms, bringing the project to 851 `#print axioms` checks strictly within `[propext, Classical.choice, Quot.sound]`. Together with Result 4 (already checked in full), all 23 main monograph results remain covered in Lean 4.36.

## Scientific Highlights

- **Six pure `PASS` core formalizations:**
  - **Result 6** (gap too slow to correct): explicit Riccati ODE solution and MVT strict bounds (35 axiom checks; unchanged from v53.64).
  - **Result 7** (cost and risk set error): 4-state orthogonality, `L2_decomp`, two-sided gap bound, and all five witness rows wired to `result7_free_entry` (30 axiom checks).
  - **Result 17** (mistake returns without a new cause): local ODE uniqueness on `[0, T]` and pre-pause cohort positivity (40 axiom checks).
  - **Result 18** (no bet pays a growing error): Poisson crash-return limit `1 - exp(-m*dt) -> m*x` and positive log-price equivalence (42 axiom checks).
  - **Result 21** (smaller mistake lasts longer): `loanOfLimit_limitOfLoan`, `c = 0` boundary cases, strict concavity of `fDelta`, and wired witness (47 axiom checks).
  - **Result 23** (orders move the price when nobody knows): cleaned `vRatio` and non-degenerate full-variance sharpness witnesses (33 axiom checks).
- **Sixteen strengthened `PASS WITH NOTES` formalizations (Results 1, 2, 3, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, and 22):** tightened uniqueness, boundary, ODE, Sherman-Morrison, tangency, critical-delay minimality, and continuous Gaussian Neyman-Pearson/bathtub bridges.
- **Empirical status unchanged:** Result 8's mathematical core is strengthened and re-verified, while its empirical prediction remains prominently flagged as **Refuted on data** (Flynn 2005 and Wave 1 Test 1).

## Key Links

- [Lean 4 core results directory](../proofs/lean/core-results/)
- [Results overview](https://sebthedoc.github.io/the-price-of-being-right/our-results.html)
- [Research changelog](https://sebthedoc.github.io/the-price-of-being-right/history.html#v53-65)
- [Result 8 page (Refuted on data)](https://sebthedoc.github.io/the-price-of-being-right/results/result-8-more-money-slower-halving.html)

No independent human referee has examined the results so far.
