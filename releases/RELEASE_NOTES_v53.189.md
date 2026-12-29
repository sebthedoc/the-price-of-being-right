# Release Notes: Edition v53.189

Date: 29 December 2026, 16:23 UTC

## Summary

New problem 257 (part-solved; Amir, Evstigneev, Hens, Potapova, and Schenk-Hoppe 2021, EHS endogenous concave dividends): for every number of assets K >= 2, every state space S, and every strictly positive, nondecreasing, concave share-dependent dividend family D_k(s, b_k) on [0, 1], the short-lived growth factor satisfies log R_0(s, b) >= 1 - z(s) pointwise, strictly for b != lambda* with b_k > 0, giving E[log R_0(s, b)] > 0. `EhsGlobal.lean` verifies the pointwise inequality, concave dividend corollary, finite-state positive expected drift for b_k > 0, and a concrete K = 2, S = 2 example with exit code 0 and strictly `[propext, Classical.choice, Quot.sound]`. General measurable S, the boundary case b_k = 0, the rho in (0, 1) fix-mix reduction, and Doob martingale convergence are analytic/paper-only. The long-lived case (rho in (0, 1)) against arbitrary adapted competitors remains open. Full-text browser checks of PNAS 2021 (e2016514118, share vs absolute wealth) and AOR 2026 (s10479-023-05689-5) have not yet been done. Counts: 243 solved, 189 in full and 54 in part.

- [Problem 257](../proofs/open-problems-solved/ehs-endogenous-dividends-fixmix/README.md)
