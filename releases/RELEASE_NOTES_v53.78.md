# Release Notes: Edition v53.78

**Date:** 26 December 2026, 17:15:03 UTC  
**Previous edition:** `v53.77` (`73fe24e`)

## Summary

Edition v53.78 publishes three newly gate-cleared open-problem results (two partial, one whole) and one major companion Lean upgrade, bringing the solved-problem totals to **202 solved (146 whole, 56 part) + 2 earlier = 204 entries**.

- **Problem 213 (Part):** [`babaioff-uncommitted-npt`](../proofs/open-problems-solved/babaioff-uncommitted-npt/README.md) ([page](https://sebthedoc.github.io/the-price-of-being-right/solved/babaioff-uncommitted-npt.html)) solves the exact peeling optimum on Babaioff, Kleinberg and Paes Leme (EC 2012, Open Problem 5.1 / Example 5.3, `T2-52`): `R* = -5/2 - (3/2) W_{-1}(-(9/5) e^{-17/9}) ~ 0.4826981285`, with exact rational height-6 witness (`47/100 > 7/15`) and complete convex dual certificate `L_full` / `L_peel` (`Main.lean`, commit `95c8dc48b`, 32/32 std axioms). General Open Problem 5.1 and decidability remain open.
- **Problem 214 (Part):** [`op25-p6-copositivity`](../proofs/open-problems-solved/op25-p6-copositivity/README.md) ([page](https://sebthedoc.github.io/the-price-of-being-right/solved/op25-p6-copositivity.html)) unconditionally closes the entire strict interior `tau > 0` copositivity core across all 8 sign patterns of `(d1, d2, d3)` for Monograph `OP-2.5` (`P6`, `M = 3`, rank-2 and rank-3) in `Main.lean` (from `Main_r5.lean`, commit `01cf1047b`, 45/45 std axioms). The `tau < 0` regime remains open.
- **Problem 215 (Whole):** [`quint-weretka-2022-learning-cycle`](../proofs/open-problems-solved/quint-weretka-2022-learning-cycle/README.md) ([page](https://sebthedoc.github.io/the-price-of-being-right/solved/quint-weretka-2022-learning-cycle.html)) refutes Conjecture 1 (Idea 1) of Quint and Weretka (January 31, 2022 draft, Sec. 3.2, p. 10, `T2-10`) via an explicit 3-trader counterexample with a strictly attracting 2-period price-impact learning cycle (`Main.lean`, commit `95c8dc48b`, standard axioms only). Scope caveats (non-DARA piecewise-quadratic utility, heterogeneous traders, open neighborhood around the cycle, draft wording) are recorded on the problem page.
- **Problem 202 upgrade (Part):** [`cespa-vives-2012-three-period-rho-inequalities`](../proofs/open-problems-solved/cespa-vives-2012-three-period-rho-inequalities/README.md) ([page](https://sebthedoc.github.io/the-price-of-being-right/solved/cespa-vives-2012-three-period-rho-inequalities.html)) adds companion `Main_ivt.lean` (commit `95c8dc48b`, 5,612 lines, 5/5 std axioms) proving via exact-rational nested `intermediate_value_Icc` brackets over `R` two distinct positive linear equilibria inside Footnote 23's exact simulation box, with `rho_1 < rho_2` and `alpha_{P1} < alpha_{E1}`. Global `N = 3` existence remains open and `rho_2 >= 1` is not refuted.

No independent human referee has examined these results.
