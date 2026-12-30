# Release notes: v53.200

> Priority note added in v53.242 (Problem 265). Answered earlier by others: the-omega-institute/trureturing, https://github.com/the-omega-institute/trureturing/issues/11592 and pull request 11779 (merged 1 October 2026, with Lean), prove both inequalities (ln det and trace) for every positive even order on (0, 1) and real positive semidefinite matrices. The entry here also states the Loewner matrix form; their preregistration says their route gives it, while their stated claim is the two scalar inequalities. Our result is dated 29 December 2026.

Date: 29 December 2026

New open problem 265 (solved in full): Hao Li (2026), arXiv:2606.27260v1 [math.OC], Section 2.2, Eqs. (7a) and (7b).

- Proves both Eqs. (7a) and (7b) in full for every integer k >= 1 and all real symmetric positive semidefinite matrices P1d, P1i, P2d, P2i with P1d + P1i > 0 and P2d + P2i > 0, plus the stronger Loewner matrix convexity d^{2k}/dw^{2k} P(w) >= 0 (and strict inequalities when all four matrices are strictly positive definite).
- Proof method: symmetric linearization of the quadratic matrix polynomial M(w), Sylvester's law of inertia, Schur-complement eigenvalue interlacing, an explicit positive-semidefinite partial fraction decomposition of P(w), and a Cauchy-integral continuity extension to the PSD boundary.
- Verification: analytic and matrix-theory proof independently audited line by line and verified to 60-70 digit mpmath precision in `swarm6/gate/li-split-cif/GATE.md` (verdict PASS, 29 December 2026). Recorded in `verification/ledger/` as `V-11311`. No Lean 4 formalisation yet.
- Counts: 251 solved open problems (191 in full, 60 in part).

Links:
- [Problem 265 page](https://sebthedoc.github.io/the-price-of-being-right/solved/li-split-cif-even-order-convexity.html)
- [PROOF.md](../proofs/open-problems-solved/li-split-cif-even-order-convexity/PROOF.md)
- [README.md](../proofs/open-problems-solved/li-split-cif-even-order-convexity/README.md)
