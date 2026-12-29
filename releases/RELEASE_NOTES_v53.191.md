# Release Notes: Edition v53.191

Date: 29 December 2026, 16:44 UTC

## Summary

New problem 259 (part-solved; Thirumulanathan D 2026, arXiv:2608.22371v1, J. Math. Econ. 127): analytic/paper proof (no Lean 4 formalization yet) of the three-item reduction conjecture under finite optimal 2D menus (`|M*_12| < infinity`) and an exclusion region `R_0` containing `(c_1, c_2)` that does not intersect the upper faces `{z_1 = c_1 + b_1}` or `{z_2 = c_2 + b_2}`. Case 2a (`P_12(R_0) >= 1/3`) gives the sharp threshold `c_3 >= 1 / (P_12(R_0) g_3(0))`, recovering Theorem 8 (`c_3 >= 3`) on `Unif[0,1]^2 x Unif[c_3, c_3+1]`. Case 2b gives a finite non-sharp threshold for any `P_12(R_0) > 0`. An exact closed-form counterexample shows that `c_1 = 0, c_2 >= 2` in the uniform setting fails for every `c_3 >= 0`. Counts: 245 solved, 189 in full and 56 in part.

- [Problem 259](../proofs/open-problems-solved/thirumulanathan-three-item-reduction/README.md)
