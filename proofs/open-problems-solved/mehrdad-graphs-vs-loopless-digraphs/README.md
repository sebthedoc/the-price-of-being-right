> Priority note (30 December 2026). Answered earlier by others: Runheng Li, "Graphs and loopless digraphs with prescribed degrees: A proof of Mehrdad's conjecture", https://zenodo.org/records/24337545 (18 November 2026), states a proof of the full conjecture for every graphical degree sequence, with constant 1 (we read the record, not the proof). Our result (29 December 2026) covers only a dense regime with n >= 50,318,499.

# Problem 289: Graphs versus loopless digraphs (intermediate regime)

- Status: solved in part (`part`, `math.CO`/`math.PR`, Sig 5/5)
- Source: Behzad Mehrdad, "Graphs versus loopless digraphs with a given degree sequence, and convergence of uniformly random graphs at every density", `arXiv:2611.02191v1` (1 November 2026), Conjecture 1.1 (p. 2)
- Edition: `v53.225`
- Verification: independently audited in `swarm6/gate/mehrdad-digraphs/GATE.md` (verdict `PASS`, 29 December 2026; ledger `V-11336`). No Lean 4 formalisation yet.

## Files

- `PROOF.md`: complete proof of Theorem A, numerical probes via Theorem 6.2, and verbatim statements from `arXiv:2611.02191v1`.

## Summary

Theorem A proves Conjecture 1.1 with explicit absolute constants (`C = 8` in `n log n`, `C = 16` in `n log(2 + M/n)`) for every graphical degree sequence on `n >= n_0` vertices (`n_0 = 50,318,499`) whose maximum-entropy edge probabilities satisfy `p_0 := min_{i != j} 2 w_{ij}*(1 - w_{ij}*) >= 200 (log n) / sqrt(n)`. This removes both the extra `log n` factor of Theorem 1.2 and the `1/delta` dependence of Theorem 1.3 (Theorem 9.7), closing a new intermediate regime down to `M` of order `n^{3/2} log n` (outside both Theorem 1.3 and McKay's sparse Theorem 7.1).

Minor note: in the original internal report (`swarm6/mehrdad-digraphs/REPORT.md`), a parenthetical remark from PDF extraction wrote `prod_v (1 + d_v)` in the numerator for Theorem 9.7, whereas the LaTeX source (`degree_sequence_conjecture.tex`, line 552) puts it in the denominator. Theorem A itself correctly uses `(prod_v (1 + d_v))^{-1}` in the denominator; `PROOF.md` reflects this accurately.

Conjecture 1.1 remains open when `p_0 < 200 (log n) / sqrt(n)` and outside `d_max = o(M^{1/4})`.
