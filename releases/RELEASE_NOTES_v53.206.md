# Release notes: v53.206

Date: 29 December 2026

Problem 264 upgrade (solved in part): Johan Wästlund (2026), arXiv:2602.07563, Section 4.2, Conjecture 11 (`C:zeroFree`).

- Extends the exact proof from k = 4, 5, 6, and 7 (v53.198, v53.199) to k = 8: for each k in {4, 5, 6, 7, 8} and all integers m, n >= k, the bipartite matching moment generating function F_{k,m,n}(t) has no complex zeros in the closed disk |t| <= mn/k (strictly stronger than the open disk |t| < mn/k). Wästlund proves Conjecture 11 only for k <= 3 (Proposition `P:zeroFree3`).
- Independently re-verified without floating point in `swarm6/gate/wastlund-k4/GATE-k8.md` (verdict PASS for k = 8, 29 December 2026) using only Python 3 standard library integer arithmetic and `fractions.Fraction` (zero floating point anywhere, including Sturm bound selection):
  - k = 4 (v53.198, `GATE.md`): 256 / 256 Schur-Cohn pairs.
  - k = 5 (v53.199, `GATE-k567.md`): 163 terms in Z[m, n, t], 4 Sturm bounds (d_lead = 4), M_0 = 20 (0.998202), 996 / 996 Schur-Cohn pairs (0.39 s).
  - k = 6 (v53.199, `GATE-k567.md`): 685 terms in Z[m, n, t], 9 Sturm bounds (d_lead = 6), M_0 = 38 (0.936049), 4,827 / 4,827 Schur-Cohn pairs (7.97 s).
  - k = 7 (v53.199, `GATE-k567.md`): 2,140 terms in Z[m, n, t], 25 Sturm bounds (d_lead = 10), M_0 = 50 (0.891330), 5,857 / 5,857 Schur-Cohn pairs (70.74 s).
  - k = 8 (v53.206, `GATE-k8.md`): 5,516 terms in Z[m, n, t], 2,926 terms in (sigma, tau, s), deg P = 28, 49 Sturm bounds (d_lead = 14), M_0 = 73 (exact ratio 0.955227), 10,499 / 10,499 Schur-Cohn pairs = 293,972 / 293,972 strict inequalities (219.70 s total on M4, max 4 workers).
- Recorded in `verification/ledger/` as `wastlund-bipartite-matching-mgf-zeros-k8` (pass, v53.206). No Lean 4 formalisation yet.
- Scope: cases k >= 9 remain open (`part`).
- Counts: 256 solved open problems (191 in full, 65 in part; unchanged).

Links:
- [Problem 264 page](https://sebthedoc.github.io/the-price-of-being-right/solved/wastlund-bipartite-matching-mgf-zeros.html)
- [PROOF.md](../proofs/open-problems-solved/wastlund-bipartite-matching-mgf-zeros/PROOF.md)
- [README.md](../proofs/open-problems-solved/wastlund-bipartite-matching-mgf-zeros/README.md)
