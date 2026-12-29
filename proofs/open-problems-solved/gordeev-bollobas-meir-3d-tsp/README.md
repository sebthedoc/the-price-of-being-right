# Gordeev: 3D Bollobas-Meir TSP Constant (Partial Result)

Problem 270 in *The Price of Being Right* (Edition v53.205, status: `part`, `math.MG` / `math.OC`, Sig 4/5).

Source: Alexey Gordeev, in "Open problems from the Length Optimization event at MDS 2026" (collected by Yana Teplitskaya et al.), arXiv:2611.03403 (November 2026, `math.MG` / `math.OC`), Section 4, Question 4.1, p. 6. Prior best bound: `36 sqrt(6) approx 88.1816` in Alexey Gordeev, "Bollobas-Meir TSP Conjecture Holds Asymptotically", arXiv:2603.22010 (March 2026), Theorem 1.9(a) with `t = 1`.

## Summary

Question 4.1 asks for the minimal `C` such that any `n` points `X subset [0, 1]^3` admit a Hamiltonian tour with sum of cubed Euclidean edge lengths at most `C`, and asks whether `C = 2^{7/2} approx 11.3137`. We prove a new elementary upper bound while leaving Question 4.1 open:

- Theorem 1 (fully proved, elementary analytic proof): `S_3^{HC} <= 144 sqrt(2) / pi approx 64.8228`, a 26.5% reduction from Gordeev's `36 sqrt(6) approx 88.1816` (arXiv:2603.22010, Theorem 1.9(a), `t = 1`). Obtained by taking the same 3-fold packing of full open balls `B_{|e|/sqrt(8)}(m_e)` around the edge midpoints of an `S_2`-minimal Hamiltonian cycle (Gordeev Lemma 4.1 and Proposition 4.3 at `t = 1`) and intersecting them directly with `[0, 1]^3` rather than enclosing half-balls in `B_{sqrt(3)/2}(0)`.
- Minor rounding erratum fixed in `PROOF.md`: Theorem 1.9(b) at `k = 3` equals `2e(3+1) * 3^{3/2} = 112.996854... approx 112.997` (corrected from `113.004` in the original working report).
- Numerical optimization (not yet formally proved): intersecting the same 3-fold ball packing with the enlarged cube `[-c, 1+c]^3` gives `S_3^{HC} <= 56.4233` at `c = 0.12` numerically, pending a formal proof that Case 1 volume is minimized at `(d_1, d_2) = (0, 0)` on the compact disk `d_1^2 + d_2^2 <= 1`.
- Computational lower-bound search: exact Held-Karp checks over subsets of the 8 cube vertices and continuous hill climbing for `n = 3..9` found no point set exceeding `2^{7/2}`.

## Files

- [`PROOF.md`](PROOF.md): complete technical report with verbatim Question 4.1 from arXiv:2611.03403, self-contained proof of Theorem 1, enlarged-cube numerical table, and computational lower-bound search summary (with the minor rounding erratum `113.004 -> 112.997` fixed).

## Verification Status

Independently audited in `swarm6/gate/gordeev-tsp/GATE.md` (verdict `PARTIAL`, 29 December 2026: Theorem 1 passed full independent line-by-line and Gauss-Legendre numerical audit with zero errors, while the enlarged-cube bound `56.4233` remains numerical and Question 4.1 remains open) and recorded in `verification/ledger/` as `V-11316`. No Lean 4 formalisation yet. Literature searches as of 29 December 2026 found no paper containing the `144 sqrt(2) / pi` bound or resolving Question 4.1. The report and independent gate check were performed by AI agents; no human expert has reviewed this result.
