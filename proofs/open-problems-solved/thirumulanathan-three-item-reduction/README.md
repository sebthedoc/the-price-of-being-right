# Three-item reduction theorem for distributions with nondecreasing density

Source: Thirumulanathan D, "On Deterministic Optimal Mechanisms in a Two-Item Setting for Distributions with Nondecreasing Density", arXiv:2608.22371v1 [cs.GT] (August 2026), published in Journal of Mathematical Economics, Vol. 127 (2026), Abstract p. 1, Introduction p. 3, Section 4 p. 22, Conclusion p. 23.

Status: part-solved (Edition v53.191; Lean 4 addendum v53.197). Self-contained algebraic and threshold inequalities for the necessity counterexample polynomial and Case 2a sharp threshold are formalized in [Thirumulanathan.lean](Thirumulanathan.lean) ([axioms.txt](axioms.txt)); DDT Theorem 1, measure-theoretic integration, convexity arguments, and Case 2b remain analytic.

## The question

When three heterogeneous items are sold to a single buyer with independent additive valuations z_i = c_i + X_i on [c_i, c_i + b_i] drawn from strictly positive, nondecreasing, continuously differentiable densities g_i(z_i - c_i), and when c_1 and c_2 are low while c_3 is high, is it optimal for the seller to sell item 3 at its minimum valuation c_3 and items 1 and 2 via the optimal two-item mechanism M*_12?

## The answer (in part)

Yes whenever M*_12 has a finite menu |M*_12| < infinity and its exclusion region R_0 containing (c_1, c_2) has q*_12 = (0, 0), positive probability P_12(R_0) > 0, and does not intersect the upper boundary faces {z_1 = c_1 + b_1} or {z_2 = c_2 + b_2}. Specifically:
- Every non-origin region R_k satisfies the 3D DDT optimality condition for all c_3 >= 0 (including randomized allocations).
- Case 2a (sharp branch): if P_12(R_0) >= 1/3, the product mechanism is optimal for all c_3 >= 1 / (P_12(R_0) g_3(0)). On Unif[0, 1]^2 x Unif[c_3, c_3 + 1], where P_12(Z_12) = 1/3 and g_3(0) = 1, this recovers Theorem 8 (c_3 >= 3).
- Case 2b (general branch): for any P_12(R_0) > 0, the product mechanism is optimal for all c_3 > (1 / g_3(0)) * max(16 / (m delta^2), 1024 / (81 m^3 delta^6)), where m = g_1(0) g_2(0) > 0 and [c_1, c_1 + delta] x [c_2, c_2 + delta] is contained in R_0.
- Necessity counterexample: on Unif[0, 1] x Unif[c_2, c_2 + 1] x Unif[c_3, c_3 + 1] with c_1 = 0 and c_2 >= 2 (where M*_12 sells item 2 at c_2, so q*_12(c_1, c_2) = (0, 1)), selling item 3 at c_3 is strictly suboptimal for every c_3 >= 0, proved by an exact closed-form polynomial revenue comparison with a small bundle markup eps in (0, 1/2).

## Scope limits and caveats

- Lean 4 ([Thirumulanathan.lean](Thirumulanathan.lean), [axioms.txt](axioms.txt)) formalizes the self-contained algebraic and threshold inequalities only: the necessity counterexample polynomial identity (`revGain_eq_branches`), exact evaluation `39899/960000` at `c_2 = 3, c_3 = 10, eps = 1/20` (`revGain_instance_3_10_exact`, `revGain_instance_3_10_pos`), strict positivity for all `c_2 >= 2, c_3 >= 0` (`revGain_ge_quarter_eps`, `exists_eps_revGain_pos`, `revGain_eventually_pos`), and the Case 2a sharp threshold `1 / (P g)` recovering `c_3 >= 3` (`threshold_iff`, `case2a_threshold_ineq`, `case2a_threshold_sharp`, `unif_threshold_eq_three`, `case2a_unif_three_suffices`). All 11 `#print axioms` checks are strictly `[propext, Classical.choice, Quot.sound]`.
- DDT Theorem 1, measure-theoretic integration, convexity arguments, and Case 2b (`0 < P_12(R_0) < 1/3`) remain analytic and are not formalized in Lean 4.
- Assumes a finite optimal 2D menu (|M*_12| < infinity) to invoke DDT / Theorem 1 of arXiv:2608.22371.
- Assumes the exclusion region R_0 does not touch the upper faces z_1 = c_1 + b_1 or z_2 = c_2 + b_2.
- The constant in Case 2b is finite and rigorous but not sharp (1973.18 vs sharp 3 on Unif[0, 1]^2).
- Prior-work search (August-December 2026) found no follow-up proof or counterexample beyond the primary paper arXiv:2608.22371.

See [PROOF.md](PROOF.md) for the complete derivation and numerical checks, and [Thirumulanathan.lean](Thirumulanathan.lean) ([axioms.txt](axioms.txt)) for the Lean 4 formalization of the algebraic and threshold inequalities.
No human expert has reviewed this result.
