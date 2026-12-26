# Release Notes: Edition v53.74

**Date:** 26 December 2026, 16:40:58 UTC

## Summary

Edition v53.74 publishes **two new partial open-problem results** (Problems 206 and 207, both cleared by both independent gates in `wave219-gates/` with `SECOND_SEARCH = YES` and `STATEMENT_CHECK = PARTIAL | SCOPE: part`).

Updated solved-problem totals: **196 entries = 194 solved (145 whole, 49 part) + 2 earlier**.

## New Partial Open Problems

- **Problem 206 (Part):** [Tang and Wang (2026)](https://sebthedoc.github.io/the-price-of-being-right/solved/tang-wang-tight.html) (`arXiv:2602.20429v3`, Section 6). Tightened asymptotic 2-level recurrence certificate `vCert = 3292309/2000000 = 1.6461545` yielding a conditional/candidate upper bound `rho* <= 2000000/3292309` (`~0.607476394 < 10000/16461 < 1000/1646`), verified for all integers `m >= 2` and all real `t >= 0` in Lean 4.36 + Mathlib (`Main.lean`, from `Draft.lean` commit `43c50dff9`, 242 lines, 9/9 theorems strictly standard axioms). This closes 99.25% of the gap to the exact 2-level recurrence supremum `v_2* ~ 1.646154911812`. The analytic global adversary reduction from general `n` to the `(m, r = m, k)` adversary family is not yet proved on paper or formalized in Lean (checked numerically only for `n = 3..6`).
- **Problem 207 (Part):** [So Sasaki (2026)](https://sebthedoc.github.io/the-price-of-being-right/solved/sasaki-2026-self-confirming-similarity-collusion.html) (`arXiv:2612.38196v1 [cs.GT]`, pp. 58-59). Gate-verified Round-2 formalization (`Main.lean`, from `Main_r2.lean` commit `881ead806`, 555 lines, 24,767 bytes, Lean 4.36.0 + Mathlib, 39/39 theorems strictly standard axioms or subsets): exact zero-noise (`tau = 0`), private-seed (`a_0 = b_0 = c_0 = 0`), pure-group self-confirming similarity equilibrium witnesses in `3x3` (`U3`, `det(B) = -1 < 0`) and pure-integer `4x4` (`U4`) strictly dominated supermodular Prisoner's Dilemmas with continuous simplex strict global-maximiser certificates over all of `Delta_3` and `Delta_4`, plus the `4x4` stepping-stone witness beating the 2-action PD threshold (`w_3 = max_g c_g = 2/5 < 25/56 = alpha_{03}`, gap `13/280`, normalized average action `0.7625 > 25/56`), the `2x2` integer characterization, an indefinite `3x3` saddle, and a `3`-price Bertrand monoculture threshold (`c >= 5/6`). Positive noise (`tau > 0`), finite-`T` overlap bounds, shared seeds, general `M >= 3` bounds, learning foundation, and history-dependent play remain open.

## Verification Note

Both new Lean files compile cleanly on Lean 4.36 + Mathlib with zero errors, zero warnings, zero `sorry`, and standard axioms `[propext, Classical.choice, Quot.sound]` only. Site sync verified via `agent-guides/check_site_sync.py`. No independent human referee has examined the results.
