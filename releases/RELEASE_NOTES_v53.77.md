# Release Notes: Edition v53.77

**Date:** 26 December 2026, 17:11:30 UTC  
**Previous edition:** `v53.76` (`4d7b5d4`)  
**Solved open problems total:** **201 entries = 199 solved (145 whole, 54 part) + 2 earlier**

## Summary

Adds **two** new partial solved open problems (#211, #212) and **two** companion Lean upgrades (#208, #206), all cleared by both independent gates in `wave219-gates/` with `SECOND_SEARCH = YES`:

- **Problem 211 (Part): Anthropelos and Kardaras (2017)**, *Finance and Stochastics* 21(3):815-865 (`10.1007/s00780-017-0323-9`, `arXiv:1412.4208v3`, Sec. 3.4 p. 27): disproof of Nash risk-sharing uniqueness at `n = 4, |Omega| = 3` (`n = 3, |Omega| >= 3` remains open).
  - `proofs/open-problems-solved/ak-4agent-disproof/Main.lean` (from `AKUniq.lean`, commit `bbbc37296`, 133 lines, 5,100 bytes, `STATEMENT_CHECK = PARTIAL | part`, `SECOND_SEARCH = YES`, 13/13 std axioms): exact rational `Z_2`-symmetric equilibrium and `det(J_r) ~ -14.730849398077888 < 0`, backed by 100-digit `mpmath` verification of three distinct strictly interior Nash equilibria with index sum `(-1) + (+1) + (+1) = +1`.
  - Page: [`docs/solved/ak-4agent-disproof.html`](https://sebthedoc.github.io/the-price-of-being-right/solved/ak-4agent-disproof.html).
- **Problem 212 (Part): Rafael Frongillo (2025)**, *Minimax Duality in Game-Theoretic Probability*, `arXiv:2512.21026v1` [math.PR], Sec. 6.2 (items 1 and 3).
  - `proofs/open-problems-solved/frongillo-gt-full/Main.lean` (from `FrongilloFull.lean`, commit `ab1c1f32e`, 699 lines, 32,426 bytes, `STATEMENT_CHECK = PARTIAL | part`, `SECOND_SEARCH = YES`, 34/34 std axioms): full-support 2-point atom laws on `[-1, 1]` and `R`, nonvacuous finite-horizon finite-alphabet kernel-pasting strengthening theorem, multi-step collapse of unbounded linear gambles on `R`, and algebraic core of Propositions B2, B3, and B4.
  - Page: [`docs/solved/frongillo-gt-full.html`](https://sebthedoc.github.io/the-price-of-being-right/solved/frongillo-gt-full.html) (syncs `T2-41`).

### Companion upgrades (totals unchanged)

- **Problem 208 (`disclosure-full-k1`):** added `SharpKL.lean` (commit `4faba7aeb`, 1,107 lines, 55,749 bytes, `STATEMENT_CHECK = YES | part`, 27/27 std axioms) proving unconditional `U(P, Q) <= 533/2646 < 3/14` for all finite partitions `P, Q` of `[0, 1]` (closing 30.84% of the gap to `29/168`), plus symmetric 2-cell and 3-cell halving theorems (syncs `T2-40`).
- **Problem 206 (`tang-wang-tight`):** added `LowerTW.lean` (commit `cb43f6f2d`, 540 lines, 25,949 bytes, `STATEMENT_CHECK = PARTIAL | part`, 20/20 std axioms) adding `phiN_ge_of_quad`, exact `n = 2, n = 3` closed forms, rational certificates for `n = 3, 4, 5, 10`, monotonicity/dominance of `rhoLow n > 2 - sqrt(2)`, and Poisson inequality (syncs `T2-49`).

### Duplicate check

- `wave219-m5-hunts/back-cocquemas-ekren-lioui-lognormal/Main.lean` (Back, Cocquemas, Ekren and Lioui 2021, `arXiv:2006.09518v3`, PDF p. 39) was **already published in full** as **Problem 152 (whole)** in Edition `v53.36` with a stronger full Brownian-motion Lean 4.36 + Mathlib formalization (`BCEL.chi_mean_top`, `BCEL.assumption41_fails`). It was intentionally **not** double-counted and its existing `Main.lean` was **not** overwritten.
