# Release Notes: Edition v53.185

**Date:** 29 December 2026, 09:10 UTC

## Summary

New problem 254 (Cardaliaguet and Delarue, two-state criterion): for two-state potential games with a positive, nonincreasing C^1 cost difference g and cost split beta = 0 or beta >= 1/2 (or 0 < beta < 1/2 with C^3 g and beta outside an explicit set E_g), finite value differences converge to the planner's value derivative z in L^1 if and only if z has no jump. Sixteen core Lean 4 modules verify the failure chain for beta = 0 or beta > 1/2 and the g(y) = exp(-4y) counterexample end-to-end on M4; L12B.lean and LIMF.lean are excluded from publication as unverified on M4. Counts: 240 solved, 187 in full and 53 in part.

- [Problem 254](../proofs/open-problems-solved/cardaliaguet-delarue-2022-two-state-criterion/README.md)
