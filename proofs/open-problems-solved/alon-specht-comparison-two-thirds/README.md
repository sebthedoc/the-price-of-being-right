> Priority note (30 December 2026). Earlier work: https://github.com/zxc676767/specht-interchange-comparison (commit of 29 December 2026, under two hours before ours) proves the conjecture for all weighted graphs on n = 4, as in Theorem A here, and for unweighted stars for all shapes. For weighted stars (Theorem B) we found no earlier answer.

# Alon: Spectral Comparison Constant Two-Thirds on Specht Modules (Partial Result)

Problem 269 in *The Price of Being Right* (Edition v53.204, status: `part`, `math.PR`, Sig 5/5).

Source: Gil Alon, "Spectral comparison on Specht modules and mixing of the interchange process", arXiv:2610.22151v1 [math.PR], 15 Oct 2026 (27 pp.), Conjecture 1.5, p. 2 (restated Section 4, p. 10). Conjecture 1.5 implies Oliveira's conjecture (Conjecture 1.6) that `t_mix(G) <= A (log n) / gamma` for every connected weighted graph `G` on `n >= 2` vertices.

## Summary

Conjecture 1.5 asks whether for all partitions `tau, sigma` of `n` with `[n] != sigma >=_dom tau`, the spectral comparison constant satisfies `C(tau, sigma) >= 2/3`. We prove two exact, self-contained partial theorems not covered by arXiv:2610.22151v1, while full Conjecture 1.5 for general weighted graphs on `n >= 5` remains open:

- Common preliminary identity: For any weighted graph `G` on `[n]` with total edge weight `W(G) = sum_{i<j} w_{ij}`, `lambda_min(G, [2, 1^{n-2}]) = 2 W(G) - lambda_max(G)`, where `lambda_max(G)` is the largest eigenvalue of the ordinary weighted graph Laplacian `L(G)`.
- Theorem A (all weighted graphs on `n = 4`): Conjecture 1.5 holds for every weighted graph `G` on `n = 4` vertices with nonnegative edge weights and all `[4] != sigma >=_dom tau`. Moreover, for the unique pair `([2, 1, 1], [2, 2])` not covered by Caputo-Liggett-Richthammer or the sign representation, exact equality `lambda_min(G, [2, 1, 1]) = (2/3) lambda_min(G, [2, 2]) > 0` holds if and only if `G` is a positive scalar multiple of the unweighted star `S_4`.
- Theorem B (all arbitrarily weighted stars, `tau = [2, 1^{n-2}]`, all `n >= 4`): For every `n >= 4`, every weighted star `S(w)` on `[n]` with arbitrary nonnegative leaf weights `w_1, ..., w_{n-1} >= 0`, and every partition `[n] != sigma >=_dom [2, 1^{n-2}]`, `lambda_min(S(w), [2, 1^{n-2}]) >= (2/3) lambda_min(S(w), sigma)`. Proved via Schur-complement upper bound on `lambda_max(S(w))` and `S_{n-2}` density-matrix averaging over Young's orthogonal form.
- Empirical verification: Numerical checks across `n = 4..8` (random weighted graphs, Nelder-Mead optimization, and independent verification of Theorems A and B) found no ratio below `2/3`.

## Files

- [`PROOF.md`](PROOF.md): complete technical report with verbatim Conjecture 1.5 from arXiv:2610.22151v1, self-contained proofs of the preliminary identity, Theorem A, and Theorem B, numerical verification summary across `n = 4..8`, and open follow-up directions.

## Verification Status

Independently audited in `swarm6/gate/alon-specht/GATE.md` (verdict `PARTIAL`, 29 December 2026: both Theorem A and Theorem B passed full independent line-by-line and Python verification with zero errors, while full Conjecture 1.5 remains open) and recorded in `verification/ledger/` as `V-11315`. No Lean 4 formalisation yet. Literature searches as of 29 December 2026 found no follow-up proving Theorem A or Theorem B. The report and independent gate check were performed by AI agents; no human expert has reviewed this result.
