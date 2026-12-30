> Priority note (30 December 2026). Answered earlier by others: the-omega-institute/trureturing, https://github.com/the-omega-institute/trureturing/issues/11592 and pull request 11779 (merged 1 October 2026, with Lean), prove both inequalities (ln det and trace) for every positive even order on (0, 1) and real positive semidefinite matrices. The entry here also states the Loewner matrix form; their preregistration says their route gives it, while their stated claim is the two scalar inequalities. Our result is dated 29 December 2026.

# Problem 265: Hao Li's Split CIF arbitrary even-order convexity conjecture

Source: Hao Li, "Conjecture About Arbitrary Even-Order Convexity of w-Optimization of the Split CIF", arXiv:2606.27260v1 [math.OC] (25 June 2026), Section 2.2, Eqs. (7a) and (7b).

Status: solved in full (Edition v53.200). Both Eqs. (7a) and (7b) are proved for every integer k >= 1 and all real symmetric positive semidefinite matrices P1d, P1i, P2d, P2i with P1d + P1i > 0 and P2d + P2i > 0, along with the stronger Loewner matrix convexity d^{2k}/dw^{2k} P(w) >= 0 (and strict inequalities when all four matrices are strictly positive definite).

## Contents

- `PROOF.md`: complete self-contained analytic and matrix-theory proof via symmetric linearization, Sylvester's law of inertia, Schur-complement eigenvalue interlacing, an explicit positive-semidefinite partial fraction decomposition of P(w), and a Cauchy-integral continuity extension to the PSD boundary.

## Verification

- Independently audited line by line and numerically verified in `swarm6/gate/li-split-cif/GATE.md` (verdict: PASS, 29 December 2026).
- 60-digit `mpmath` verification across 17 positive definite cases (including 5 repeated-eigenvalue cases) for orders 2k = 2, 4, 6, 8, 10: max relative error <= 4.127e-59 for ln det P(w) and <= 1.202e-58 for tr{P(w)}.
- 70-digit `mpmath` Cauchy-contour verification across 9 PSD and rank-deficient cases (n = 2, 3, ranks 1 and 2) for orders 2k = 2, 4, 6, 8, 10: all passed (min values >= -2.261e-52).
- No Lean 4 formalisation exists yet. The proof uses elementary matrix theory and is a clean candidate for future Lean 4 formalisation in the PD case.
- Prior-work searches on 29 December 2026 covering arXiv, Google Scholar, and Zenodo found no earlier proof or counterexample beyond arXiv:2606.27260v1.
- The proof and gate review were performed by AI agents. No human expert has reviewed this result.
