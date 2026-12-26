# Release Notes: Edition v53.73

**Date:** 26 December 2026, 16:33:17 UTC

## Summary

Edition v53.73 publishes **two new partial open-problem results** (Problems 204 and 205, both cleared by both independent gates in `wave219-gates/` with `SECOND_SEARCH = YES` and `STATEMENT_CHECK = PARTIAL | SCOPE: part`) and **upgrades three published partial results** (Problems 200, 201, and 203, all cleared by scoped upgrade re-checks).

Updated solved-problem totals: **194 entries = 192 solved (145 whole, 47 part) + 2 earlier**.

## New Partial Open Problems

- **Problem 204 (Part):** [Cvitanić, Prelec, Radas, and Šikić (2026)](https://sebthedoc.github.io/the-price-of-being-right/solved/cvitanic-gen-n.html) (`arXiv:2611.38434v1`, Section 7, p. 18). General-`N` (`m = 2`, all `n = N + 1 >= 3`) smooth truth serum with genuinely `N`-way strict matching bonus. Lean 4.36 + Mathlib (`Main.lean`, from `Draft.lean` commit `02eaa8195`, 25/25 theorems strictly standard axioms). Full `iff` characterization and `m >= 3` remain open.
- **Problem 205 (Part):** [Zachariadis and Yang (2026)](https://sebthedoc.github.io/the-price-of-being-right/solved/zy-gap-iii.html) (`arXiv:2608.06134v4`, OA.5.4, p. OA-20). Two-good bundle-recombining double auction: finite LP-relaxation parallelogram swap `lp_parallelogram_swap`, pointwise four-gap domination, and discrete `Fintype` Hellinger/TV/Le Cam inequalities (`Main.lean`, from `Draft.lean` commit `52973fe8e`, 21/21 theorems strictly standard axioms). Continuous measure theory, Step 3 constant `C_s`, and rough interior densities remain outside Lean or open.

## Upgraded Partial Open Problems

- **Problem 200 (Part):** [Karatzas and Kardaras (2007), Remark 3.17](https://sebthedoc.github.io/the-price-of-being-right/solved/karatzas-kardaras-2007-instant-arbitrage-jumps.html). Upgraded from Round-1 discrete file to `Main_r2.lean` (commit `3131305d3`, Lean 4.36 + Mathlib, 14/14 theorems strictly standard axioms): continuous-`R` jump survival cone, singular `L^1` Gronwall uniqueness, `s^(-1/2)` drift specialization, and 4 real witnesses.
- **Problem 201 (Part):** [Lakner, Reed, and Simatos (2017), Section 6](https://sebthedoc.github.io/the-price-of-being-right/solved/lakner-reed-simatos-2017-free-lob-brownian-limit.html). Upgraded to `Main_r2.lean` (commit `984a19509`, pure Lean 4.37.1, 1,516 lines): upper-side structural bounds for `lastPrice`/`reset0`, parametric unbounded-gap families, and 67,200 simulated paths (`N = 160k..200k`).
- **Problem 203 (Part):** [Monograph OP-2.6 (Law 2g)](https://sebthedoc.github.io/the-price-of-being-right/solved/op26-law2g-asymp.html). Upgraded to `Main_r4.lean` (commit `4419c46db`, 12/12 theorems strictly standard axioms) and `results_r4.json` (commit `9db347f7e`): 5 adjugate-nullspace cancellation identities and `5/5` continuously certified critical boxes (`68/68` sub-boxes incl. `boundary_1e-30` `1/1` unsplit reproduced at `prec = 420`).

## Verification Note

All new and upgraded Lean files compile with zero errors, zero warnings, zero `sorry`, and standard axioms `[propext, Classical.choice, Quot.sound]` only. Site sync verified via `agent-guides/check_site_sync.py`. No independent human referee has examined the results.
