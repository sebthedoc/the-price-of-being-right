# Release notes: v53.204

> Priority note added in v53.242 (Problem 269). Earlier work: https://github.com/zxc676767/specht-interchange-comparison (commit of 29 December 2026, under two hours before ours) proves the conjecture for all weighted graphs on n = 4, as in Theorem A here, and for unweighted stars for all shapes. For weighted stars (Theorem B) we found no earlier answer.

Date: 29 December 2026

New open problem 269 (solved in part; `math.PR`, Sig 5/5): Gil Alon (2026), arXiv:2610.22151v1 [math.PR], Conjecture 1.5, p. 2 (implies Oliveira's conjecture on mixing time of the interchange process).

- Common preliminary identity: for any weighted graph `G` on `[n]` with total edge weight `W(G)`, `lambda_min(G, [2, 1^{n-2}]) = 2 W(G) - lambda_max(G)`.
- Theorem A (all weighted graphs on `n = 4`): proves Conjecture 1.5 for every weighted graph `G` on `n = 4` vertices with nonnegative edge weights and all `[4] != sigma >=_dom tau`. For `([2, 1, 1], [2, 2])`, exact equality `lambda_min(G, [2, 1, 1]) = (2/3) lambda_min(G, [2, 2]) > 0` holds iff `G` is a positive scalar multiple of the unweighted star `S_4`.
- Theorem B (all arbitrarily weighted stars, `tau = [2, 1^{n-2}]`, all `n >= 4`): proves `lambda_min(S(w), [2, 1^{n-2}]) >= (2/3) lambda_min(S(w), sigma)` for every weighted star `S(w)` on `[n]` with arbitrary nonnegative leaf weights and every `[n] != sigma >=_dom [2, 1^{n-2}]`, via Schur-complement lower bound and `S_{n-2}` density-matrix averaging in Young's orthogonal form.
- Empirical verification: random weighted graph sampling and Nelder-Mead optimization across `n = 4..8` found no ratio below `2/3`; Theorems A and B independently checked numerically (including `S_{n-2}` averaging up to `n = 12`).
- Still open: full Conjecture 1.5 for general weighted graphs on `n >= 5`.
- Verification: independently audited in `swarm6/gate/alon-specht/GATE.md` (verdict `PARTIAL`, 29 December 2026: both partial theorems passed with zero errors, full conjecture remains open) and recorded in `verification/ledger/` as `V-11315`. No Lean 4 formalisation yet.
- Counts: 255 solved open problems (191 in full, 64 in part).

Links:
- [Problem 269 page](https://sebthedoc.github.io/the-price-of-being-right/solved/alon-specht-comparison-two-thirds.html)
- [PROOF.md](../proofs/open-problems-solved/alon-specht-comparison-two-thirds/PROOF.md)
- [README.md](../proofs/open-problems-solved/alon-specht-comparison-two-thirds/README.md)
