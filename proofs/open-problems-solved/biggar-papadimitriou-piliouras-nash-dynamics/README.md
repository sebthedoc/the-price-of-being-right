# Biggar, Papadimitriou, and Piliouras: Complexity of Learning Nash Equilibria (Partial Result)

Problem 267 in *The Price of Being Right* (Edition v53.202, status: `part`).

Source: Oliver Biggar, Christos Papadimitriou, and Georgios Piliouras, "On the Complexity of Learning Nash Equilibria", arXiv:2602.16016v2 [cs.GT] (v1 submitted 17 February 2026, v2 revised 15 April 2026), Section 5 Conjecture 5.1 (printed p. 9, PDF p. 10) and Section 6 Conjecture 6.1 (printed p. 13, PDF p. 14).

## Summary

We prove a robust Lyapunov impossibility theorem and a continuous-time flow corollary, and record verified proof gaps and repairs in arXiv:2602.16016v2, while Conjecture 5.1 itself remains open:

- Theorem A (Robust Lyapunov Impossibility Theorem): Given polynomial-time computable `f_G: X_G -> X_G` and `L_G: X_G -> [0, 1]` (approximable to any inverse-exponential additive accuracy) with quantitative descent `L_G(f_G(x)) <= L_G(x) - 2^{-p(m)}` whenever `reg_G(x) > epsilon = 1/r(m)` and `2^{q(m)}`-Lipschitzness of `L_G` in `l_inf`, a polynomial-time reduction from `epsilon`-Nash to ITER on a rounded simplex grid yields `PPAD = CLS`. This does not require Nash stationarity, continuity of `f_G`, exact Nash convergence, finite-step stopping, or finite-precision grid preservation.
- Corollary A1 (Continuous-time flow version): Extends Theorem A to Lipschitz vector fields `v_G` with flow `phi_G(x, t)` and `C^1` Lyapunov functions `L_G` (both explicitly approximable in polynomial time to any inverse-exponential additive accuracy), using a tightened flow error bound and exact polynomial-time Euclidean projection onto `X_G = Delta_{|S_1|} x Delta_{|S_2|}`, yielding `PPAD = CLS`.
- Verified gaps and repairs in arXiv:2602.16016v2: Documents the unstated Nash-stationarity and strong discreteness hypotheses plus minor typos in Theorem 4.4 (printed pp. 8-9), the triangle-inequality slip on printed p. 12 in Theorem 5.3 (with both valid fixes, `gamma = 2^{-3|G|}` and compactness with `delta = gamma^4`), the exact simplification `Phi(x) = epsilon_i T + (1 - epsilon_i) phi(q)` for non-overlapping balls `B_q` (noting the paper's sign typo), and the remark that Conley's theorem upgrades Alice's winning dynamic to type (B) in the non-overlapping regime (while overlapping balls remain unproved in the source paper).

## Files

- [`PROOF.md`](PROOF.md): complete technical report with verbatim statements from arXiv:2602.16016v2, verified errata and repairs, Theorem A, Corollary A1, Remark 4.3, and scope notes.

## Verification Status

Independently audited line by line in `swarm6/gate/bpp-nash/GATE.md` (verdict PASS, 29 December 2026) and recorded in `verification/ledger/` as `V-11313`. No Lean 4 formalisation yet. Conjecture 5.1 (and Conjecture 6.1) itself, whether a locally tractable Nash-convergent dynamic without a locally tractable Lyapunov function implies `PPAD = P`, remains open. The report and independent gate check were performed by AI agents; no human expert has reviewed this result.
