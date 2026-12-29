# Release notes: v53.202

Date: 29 December 2026

New open problem 267 (solved in part): Oliver Biggar, Christos Papadimitriou, and Georgios Piliouras (2026), arXiv:2602.16016v2 [cs.GT], Section 5 Conjecture 5.1 (printed p. 9, PDF p. 10) and Section 6 Conjecture 6.1 (printed p. 13, PDF p. 14).

- Theorem A (Robust Lyapunov Impossibility Theorem): proves `PPAD = CLS` via a polynomial-time reduction from `epsilon`-Nash to ITER on a rounded simplex grid, given polynomial-time computable `f_G: X_G -> X_G` and `L_G: X_G -> [0, 1]` with quantitative descent off `epsilon`-Nash and `l_inf`-Lipschitzness. Removes the Nash-stationarity, continuity, exact Nash convergence, finite-step stopping, and finite-precision grid-preservation hypotheses of arXiv:2602.16016v2 Theorem 4.4.
- Corollary A1 (continuous-time flow version): extends Theorem A to Lipschitz vector fields `v_G` with flow `phi_G(x, t)` and `C^1` Lyapunov functions `L_G` (both explicitly approximable in polynomial time to any inverse-exponential additive accuracy), using a tightened flow error bound and exact polynomial-time Euclidean simplex projection `Pi_{X_G}`.
- Verified gaps and repairs in arXiv:2602.16016v2: documents the gaps in Theorem 4.4 (printed pp. 8-9), the triangle-inequality slip on printed p. 12 of Theorem 5.3 (with both valid fixes, `gamma = 2^{-3|G|}` and compactness with `delta = gamma^4`), the exact simplification of `Phi` inside non-overlapping balls `B_q` (noting the paper's sign typo), and the Conley-theorem upgrade to type (B) in the non-overlapping regime (overlapping balls remain unproved in the source paper).
- Still open: Conjecture 5.1 (and Conjecture 6.1) itself, whether a locally tractable Nash-convergent dynamic without a locally tractable Lyapunov function implies `PPAD = P`.
- Verification: independently audited line by line in `swarm6/gate/bpp-nash/GATE.md` (verdict PASS, 29 December 2026) and recorded in `verification/ledger/` as `V-11313`. No Lean 4 formalisation yet.
- Counts: 253 solved open problems (191 in full, 62 in part).

Links:
- [Problem 267 page](https://sebthedoc.github.io/the-price-of-being-right/solved/biggar-papadimitriou-piliouras-nash-dynamics.html)
- [PROOF.md](../proofs/open-problems-solved/biggar-papadimitriou-piliouras-nash-dynamics/PROOF.md)
- [README.md](../proofs/open-problems-solved/biggar-papadimitriou-piliouras-nash-dynamics/README.md)
