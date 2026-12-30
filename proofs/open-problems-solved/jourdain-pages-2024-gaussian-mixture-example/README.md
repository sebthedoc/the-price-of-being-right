> Priority note (30 December 2026). Answered earlier by others: An anonymous preprint, "Projection tests fail for three centred Gaussian components", https://zenodo.org/records/23284191 (10 October 2026), gives a centred planar Gaussian and a mixture of three, also with positive definite covariances, that satisfy (1.7) but are not ordered in convex order, so (1.5) and (1.6) both fail (we read the paper and did not check it). Our result (29 December 2026) came later. The Lean file here formalises a different example.

# Problem 255: Does the necessary convex-order condition imply the Gaussian coupling or shifted convex order?

Status: Solved. Edition v53.186.

Source: Benjamin Jourdain and Gilles Pagès, Convex comparison of Gaussian mixtures, arXiv:2410.07958v1 (Theorem 1.1, p. 3; remarks on pp. 2 and 8). The comparison is against arXiv:2410.07958v1; the published journal PDF, J. Multivariate Anal. 209 (2025) 105448, has not yet been read.

*The question.* For n >= 2 Gaussian components N(x_i, Sigma_i) with weights p_i in (0, 1) summing to 1 and target covariance Sigma in dimension d, Theorem 1.1 of Jourdain and Pagès shows that the Gaussian coupling condition (1.5) implies the shifted convex order condition (1.6), which implies the directional square-root condition (1.7). The authors remark that they believe (1.5) is stronger than (1.7) when n >= 3, but had not been able to exhibit an example where (1.7) holds and (1.5) fails.

*The answer.* No: (1.7) implies neither (1.5) nor (1.6), even when all covariance matrices are strictly positive definite. Take d = 2, n = 3, p_i = 1/3, unit vectors u_1, u_2, u_3 at angles 0, 120, and 240 degrees, component covariances Sigma_i = u_i u_i* + epsilon I, and target Sigma = (1/3 + epsilon) I for epsilon >= 0. Then: (1) condition (1.7) holds for every epsilon >= 0; (2) condition (1.5) holds if and only if epsilon >= 1/24 (in particular it fails for 0 <= epsilon < 1/24); and (3) condition (1.6) fails for 0 <= epsilon <= 1/3600. For 0 < epsilon <= 1/3600, all four matrices Sigma, Sigma_1, Sigma_2, Sigma_3 are positive definite.

*What Lean checks.* [`MIXEX.lean`](MIXEX.lean) (Lean 4 v4.36.0, Mathlib v4.36.0, `import Mathlib` only, sha256 `ac9d9589253d95ff15ea264b52dd73b13cd8fd2276742d45a1b3e68ec69e9350`) compiles on M4 with exit code 0, zero forbidden tokens (no sorry, admit, native_decide, unsafe, implemented_by, extern, or added axiom), and depends only on the three standard axioms `[propext, Classical.choice, Quot.sound]` (see [`axioms.txt`](axioms.txt)). The 11 checked theorems in namespace `MIXEX` are `cond17`, `cond17_zero`, `trace_bound`, `trace_bound_zero`, `cond15_iff`, `cond15_target_iff`, `not_cond15`, `not_cov_ge`, `not_cond16`, `not_cond16_zero`, and `nondegenerate`. Six non-fatal linter warnings remain on lines 273, 274, 282, 310, and 743 (unused simp arguments, unused try, unnecessarySeqFocus).

*Paper-only.* Section 6 of [`PROOF.md`](PROOF.md) (the unshifted convex order N(0, Sigma) <=_cx (1/3) sum_i N(0, Sigma_i) for every epsilon >= 0) is proved on paper only and is not formalized in `MIXEX.lean`.

*What it does not say.* This note does not decide whether (1.7) implies the unshifted convex order for three or more components, whether (1.6) holds for 1/3600 < epsilon < 1/24 (for epsilon >= 1/24 it holds by (1.5) and Theorem 1.1), or whether (1.6) implies (1.5). The comparison covers only arXiv:2410.07958v1; the published JMVA 209 (2025) 105448 PDF has not yet been read and may differ or contain related remarks.

*What was known before.* Jourdain and Pagès prove equivalence of (1.5), (1.6), and (1.7) in several cases including dimension one and commuting matrices (Theorem 1.1). Guéant, Convex order beyond dimension one (arXiv:2610.07404v1), proves equivalence for two components and notes that three or more components remain open (p. 27). The triangle gauge used in section 5 is a known test function (Guéant, Theorem 1, revisiting Pinelis, Amer. Math. Monthly 133, 2026; not read for this note). No example with (1.7) and without (1.5) or (1.6) was found in arXiv:2410.07958v1, arXiv:2610.07404v1, or the web searches made. The work was done and checked by AI agents and a proof assistant. No human expert has reviewed it.

## Files

- [`PROOF.md`](PROOF.md)
- [`MIXEX.lean`](MIXEX.lean)
- [`axioms.txt`](axioms.txt)
