# Krieg: Randomized Optimization Lower Bound via Bernstein Widths (Partial Result)

Problem 274 in *The Price of Being Right* (Edition v53.210, status: `part`, `math.OC`, Sig 5/5).

Source: David Krieg, "Randomized versus deterministic optimization for convex and symmetric input classes", arXiv:2611.37642v1 (`math.OC`, cross-listed `cs.CC`, `math.NA`; submitted 27 Nov 2026), Section 1, Conjecture 1.4, p. 3.

## Summary

Conjecture 1.4 asks whether there exist absolute constants `c > 0` and `C in N` such that for every nonempty, convex and symmetric class `F subset B(D)` and all `n in N`, `e_n^{ran}(S, F) >= (c / sqrt(n)) b_{Cn}(F)`.

While Conjecture 1.4 remains open in full generality, Theorem 1 and Corollary 2 establish the sharp `n^{-1/2}` lower bound under arbitrary linear measurements `Lambda^{all}` for `l_p` balls by replacing Krieg's uniform-times-scale prior (which stalls at `1/n`) with an isotropic Gaussian two-point prior:

- Theorem 1(a): uniform bound `e_n^{ran}(||.||_p, B_p^d, Lambda^{all}) >= c / sqrt(n)` for all `1 <= p <= 2`, `n >= n_0`, and `d >= 4n`; explicit constant `1 / (600 sqrt(n))` for `p = 2`, `n >= 20`, and `d >= 2n`.
- Theorem 1(b): `e_n^{ran}(||.||_p, B_p^d, Lambda^{all}) >= c_p / sqrt(n)` for every fixed `p in (2, inf)`, `n >= n_0(p)`, and `d >= 4n`.
- Corollary 2: matching `n^{-1/2}` scaling via Lemma 2.5 for any convex symmetric class `F` containing a `lambda`-scaled `8n`-dimensional `l_p`-ball (or `4n`-dimensional Euclidean ball for `p = 2`, `n >= 10`, giving `lambda / (1200 sqrt(2n))`).
- Still open: general Conjecture 1.4 for arbitrary convex symmetric classes via Bernstein widths (and uniform constants as `p -> inf`).

Classical linear sketching and statistical testing lower bounds already give `Omega(n^{-1/2})` error for norm estimation in `l_2` and `l_p`; this result frames the `l_p` case as a verified specialization contrasting the Gaussian pair against Krieg's uniform-times-scale prior.

## Files

- [`PROOF.md`](PROOF.md): complete self-contained proof incorporating all four minor notation/algebra fixes from `GATE.md`, obstruction analysis for `B_inf^d`, and literature context.

## Verification Status

Independently audited in `swarm6/gate/krieg-bernstein/GATE.md` (verdict `PARTIAL`, 29 December 2026: Theorem 1 and Corollary 2 are mathematically sound and numerically verified; Conjecture 1.4 remains open) and recorded in `verification/ledger/` as `V-11321`. No Lean 4 formalisation yet. The proof and independent gate check were performed by AI agents; no human expert has reviewed this result.
