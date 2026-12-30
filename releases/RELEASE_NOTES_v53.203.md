# Release notes: v53.203

> Priority note added in v53.242 (Problem 268). Earlier work: the general question is not open. Conitzer (13 June 2026, https://www.cs.cmu.edu/~conitzer/amd_sbb_dsic_ir_vince.pdf) proves that finding the optimal mechanism is NP-hard already with two agents, and a second note posted beside it (https://www.cs.cmu.edu/~conitzer/amd_sbb_dsic_ir_ryan_plus_chatgpt.pdf) does too, so there is no polynomial algorithm unless P = NP. What is kept here is only the polynomial algorithm for two agents and two outcomes; we found no earlier statement of it, and the hardness proofs use many outcomes.

Date: 29 December 2026

New open problem 268 (solved in part): Vincent Conitzer (2026), arXiv:2610.08795v1 [cs.GT], Section 1, p. 1.

- Lemma 1 (component-level payment constancy): for any `k = 2` deterministic ex-post IR, DSIC, SBB mechanism `(f, p)` and any outcome `o in O`, `p(i, j)` is constant on every row-and-column connected component of `f^{-1}(o)`.
- Theorem 1 (unique price per outcome for `k = 2, |O| = 2`): for arbitrary rational utilities, `p(i, j)` depends only on the chosen outcome `f(i, j)`.
- Sharpness counterexample (`k = 2, |O| = 3`, zero outside option, 2x2 uniform prior): unique price per outcome fails strictly already at `|O| = 3` even with a zero outside option; general total welfare `12` vs unique best single-price-per-outcome total welfare `11` over all `81` allocations (expected welfare gap `1/4`).
- Corollary 1 (discrete Hagerty-Rogerson theorem): for `k = 2, |O| = 2` with a zero outside option, an optimal mechanism is either trivial or a single fixed posted price, computable in `O((m + n) m n)` time.
- Theorem 2 (exact 6-pattern dominance and algorithm): for `k = 2, |O| = 2` with arbitrary rational utilities and arbitrary nonnegative joint priors, six canonical monotone patterns pointwise dominate all DSIC allocations (including all tie-breaking cases), yielding an exact `O((m + n) m n)` polynomial-time algorithm verified with exact `fractions.Fraction` arithmetic.
- Retraction note: the draft's Theorem 1(b) and 4-value binary CSP reduction were caught and retracted by independent Gate review before publication.
- Still open: general `k >= 2, |O| >= 3`.
- Verification: independently audited in `swarm6/gate/conitzer-sbb/GATE.md` (verdict PASS, 29 December 2026) and recorded in `verification/ledger/` as `V-11314`. No Lean 4 formalisation yet.
- Counts: 254 solved open problems (191 in full, 63 in part).

Links:
- [Problem 268 page](https://sebthedoc.github.io/the-price-of-being-right/solved/conitzer-optimal-deterministic-sbb.html)
- [PROOF.md](../proofs/open-problems-solved/conitzer-optimal-deterministic-sbb/PROOF.md)
- [README.md](../proofs/open-problems-solved/conitzer-optimal-deterministic-sbb/README.md)
