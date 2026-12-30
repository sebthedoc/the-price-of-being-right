> Priority note (30 December 2026). The question listed here (a polynomial algorithm for a constant number of agents) was answered earlier by others: Conitzer (13 June 2026, https://www.cs.cmu.edu/~conitzer/amd_sbb_dsic_ir_vince.pdf) proves that finding the optimal mechanism is NP-hard already with two agents, and a second note posted beside it (https://www.cs.cmu.edu/~conitzer/amd_sbb_dsic_ir_ryan_plus_chatgpt.pdf) does too, so there is no polynomial algorithm unless P = NP. Further result kept here: a polynomial algorithm for two agents and two outcomes, O((m+n)mn) (paper proof; no Lean). We found no earlier statement of it; the hardness proofs use many outcomes.

# Conitzer: Optimal Deterministic Strongly Budget-Balanced Mechanisms (Partial Result)

Problem 268 in *The Price of Being Right* (Edition v53.203, status: `part`).

Source: Vincent Conitzer, "Open problem: Computing the optimal deterministic budget-balanced mechanism", arXiv:2610.08795v1 [cs.GT] (submitted 1 June 2026; originally prepared for the Fall 2015 Simons Institute program), Section 1, p. 1.

## Summary

We obtain a complete structural characterization and an exact polynomial-time algorithm for the two-agent binary-outcome case (`k = 2, |O| = 2`, arbitrary rational utilities, arbitrary nonnegative joint prior), and prove that the unique-price-per-outcome property fails already at `|O| = 3` even with a zero outside option, while the general problem (`k >= 2, |O| >= 3`) remains open:

- Lemma 1 (Component-level payment constancy): For any `k = 2` deterministic ex-post IR, DSIC, SBB mechanism `(f, p)` and any outcome `o in O`, `p(i, j)` is constant on every connected component of `f^{-1}(o)` in the row-and-column adjacency graph of `Theta_1 x Theta_2`.
- Theorem 1 (Unique price per outcome for `k = 2, |O| = 2`): For arbitrary rational utilities, the payment `p(i, j)` depends only on the chosen outcome `f(i, j)`.
- Sharpness counterexample (`k = 2, |O| = 3`, zero outside option, 2x2 uniform prior): Unique price per outcome fails strictly already at `|O| = 3` even with a zero outside option. The general mechanism achieves total welfare `12` (expected welfare `3`), while the unique best single-price-per-outcome mechanism over all `3^4 = 81` allocations achieves total welfare `11` (expected welfare `11/4`), an exact expected welfare gap of `1/4`.
- Corollary 1 (Discrete Hagerty-Rogerson theorem): For `k = 2, |O| = 2` with a zero outside option, an optimal mechanism is either trivial or a single fixed posted price, computable in `O((m + n) m n)` time.
- Theorem 2 (Exact 6-pattern dominance and algorithm): For `k = 2, |O| = 2` with arbitrary rational utilities and arbitrary nonnegative joint priors, six canonical monotone patterns pointwise dominate all DSIC allocations (including all tie-breaking cases) in welfare and IR slack, yielding an exact `O((m + n) m n)` polynomial-time algorithm verified with exact `fractions.Fraction` arithmetic.
- Retraction note: An earlier draft's Theorem 1(b) (claiming unique price per outcome at `k = 2, |O| = 3` with a zero outside option) and its resulting 4-value binary CSP reduction were caught and retracted during independent Gate review before publication.

## Files

- [`PROOF.md`](PROOF.md): complete technical report with verbatim problem statement from arXiv:2610.08795v1, proofs of Lemma 1, Theorem 1, Corollary 1, and Theorem 2, exact sharpness counterexamples, retraction notes, and exact `fractions.Fraction` verification summary.

## Verification Status

Independently audited in `swarm6/gate/conitzer-sbb/GATE.md` (verdict PASS, 29 December 2026) and recorded in `verification/ledger/` as `V-11314`. No Lean 4 formalisation yet. The full open problem (general `k >= 2, |O| >= 3`) remains open. The report and independent gate check were performed by AI agents; no human expert has reviewed this result.
