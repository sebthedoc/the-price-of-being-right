# Release Notes: Edition v53.75

**Date:** 26 December 2026, 16:44:08 UTC  
**Parent:** `917b00c` (`v53.74`)

Edition `v53.75` ships three gate-cleared Lean 4.36 + Mathlib upgrades to already-live solved open problems. Total counts are unchanged: **196 entries = 194 solved (145 whole, 49 part) + 2 answered earlier**.

## Summary of upgrades

1. **Problem 198 (Whole): Oki and Sato (2026), Problem 6.2 with convex hull**
   - Added `proofs/open-problems-solved/oki-sato-frictions-potential/Main_r2.lean` (commit `808a3aca4`, 895 lines, 41,014 bytes, exit 0, 0 errors, 0 warnings, 0 `sorry`, standard axioms only).
   - Moves the complete continuous `R x R` disproof into Lean + Mathlib: `M^natural`-concavity, minimality of `p_under = (10, 10)` over all of `R^2`, exact continuous excess supply sets, single affine piece on the open triangle `W` and its closure via connectedness, and the two-edge Farkas contradiction via `convexHull_pair`.
   - Gate: `wave219-gates/oki-sato-upgrade/STATEMENT_CHECK.md` (`VERDICT: YES | SCOPE: whole`). Non-polyhedral convex potentials remain open.

2. **Problem 197 (Part): Lukkarinen and Pakkanen (2016), Open Question 2.14**
   - Added companion `proofs/open-problems-solved/lukkarinen-pakkanen-2016-no-short-arbitrage/Main_suff.lean` (commit `c472a4fa0`, 897 lines, 45,053 bytes, exit 0, 0 errors, 0 warnings, 0 `sorry`, 10/10 standard axioms) alongside `Main.lean`.
   - Proves deterministic Gronwall bounded-variation sufficiency (`no_arbitrage_of_bounded_variation`, taking `ContinuousOn (varFn S)`, `ContinuousOn V`, and uniform floor `m <= S t` directly as hypotheses) and a sharp sequence-level `c = 1` turnover phase transition (`phase_transition_iff`).
   - Gate: `wave219-gates/lp2016-upgrade/STATEMENT_CHECK.md` (`VERDICT: PARTIAL | SCOPE: part`). Full characterization for general non-deterministic processes remains open.

3. **Problem 207 (Part): So Sasaki (2026), pp. 58-59**
   - Upgraded `proofs/open-problems-solved/sasaki-2026-self-confirming-similarity-collusion/Main.lean` to Round-3 `Main_r3.lean` (commit `f1bb0214e`, 1,576 lines, 82,384 bytes, exit 0, 0 errors, 0 warnings, 0 `sorry`, 48/48 new theorems strictly standard axioms or subsets).
   - Adds `bilinear_alpha_gt_one_minus_ratio` and pure-integer `5x5` and `6x6` strictly dominated supermodular PD witnesses `U5` (gap `61/368 ~ 0.1658`), `U5big` (gap `~ 0.6272 > 1/2`), and `U6big` (gap `~ 0.6705 > 2/3`) over all of `Delta_5` and `Delta_6`, alongside an exact Python-verified `N = 10` bilinear witness (gap `106886683/136525585 ~ 0.782906`, normalized mean action `0.995880`).
   - Gate: `wave219-gates/sasaki-2026/STATEMENT_CHECK.md` Round-3 section (`VERDICT: PARTIAL | SCOPE: part`). Positive noise, finite-T overlap bounds, shared seeds, general `M >= 3` bounds, learning foundation, and history-dependent play remain open.

## Links

- [Problem 198](https://sebthedoc.github.io/the-price-of-being-right/solved/oki-sato-frictions-potential.html)
- [Problem 197](https://sebthedoc.github.io/the-price-of-being-right/solved/lukkarinen-pakkanen-2016-no-short-arbitrage.html)
- [Problem 207](https://sebthedoc.github.io/the-price-of-being-right/solved/sasaki-2026-self-confirming-similarity-collusion.html)
