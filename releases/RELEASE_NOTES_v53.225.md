# Release notes: v53.225

> Priority note added in v53.242 (Problem 289). Answered earlier by others: Runheng Li, "Graphs and loopless digraphs with prescribed degrees: A proof of Mehrdad's conjecture", https://zenodo.org/records/24337545 (18 November 2026), states a proof of the full conjecture for every graphical degree sequence, with constant 1 (we read the record, not the proof). Our result (29 December 2026) covers only a dense regime with n >= 50,318,499.

Date: 29 December 2026, 19:56 UTC

Problem 289 (`part`, `math.CO`/`math.PR`, Sig 5/5): `mehrdad-graphs-vs-loopless-digraphs`.
Source: Behzad Mehrdad, "Graphs versus loopless digraphs with a given degree sequence, and convergence of uniformly random graphs at every density", `arXiv:2611.02191v1` (`math.CO`/`math.PR`, 1 November 2026), Conjecture 1.1 (p. 2).

- Theorem A: for every `n >= n_0` (`n_0 = 50,318,499`) and every graphical degree sequence `d` whose maximum-entropy beta-model edge probabilities `w*` satisfy `p_0 := min_{i != j} 2 w_{ij}*(1 - w_{ij}*) >= 200 (log n) / sqrt(n)`, `G(d) >= sqrt(D(d)) exp(-8 n log n) >= sqrt(D(d)) exp(-16 n log(2 + M/n))`.
- What is new relative to `arXiv:2611.02191v1`: removes both the extra `log n` factor of Theorem 1.2 and the `1/delta` dependence of Theorem 1.3 (Theorem 9.7), closing a new intermediate regime down to `M` of order `n^{3/2} log n` (outside both Theorem 1.3 and McKay's sparse Theorem 7.1). The two key proof changes are a 2-neighborhood expansion check (`K = 4`) and a tightened low-degree bound `k = ceil(100 p_0^{-1} log n)`.
- Minor cosmetic note: in the original internal report (`swarm6/mehrdad-digraphs/REPORT.md`), a parenthetical remark from PDF extraction wrote `prod_v (1 + d_v)` in the numerator for Theorem 9.7, whereas the LaTeX source (`degree_sequence_conjecture.tex`, line 552) puts it in the denominator. Theorem A itself correctly uses `(prod_v (1 + d_v))^{-1}` in the denominator, and `PROOF.md` reflects this accurately.
- What remains open: Conjecture 1.1 when `p_0 < 200 (log n) / sqrt(n)` and outside `d_max = o(M^{1/4})`.
- Verification: independently audited in `swarm6/gate/mehrdad-digraphs/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11336`. No Lean 4 formalisation yet.
- Counts: 278 entries = 275 solved open problems (194 in full, 81 in part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

Links:
- [Problem 289 page](https://sebthedoc.github.io/the-price-of-being-right/solved/mehrdad-graphs-vs-loopless-digraphs.html)
- [PROOF.md](../proofs/open-problems-solved/mehrdad-graphs-vs-loopless-digraphs/PROOF.md)
- [README.md](../proofs/open-problems-solved/mehrdad-graphs-vs-loopless-digraphs/README.md)
