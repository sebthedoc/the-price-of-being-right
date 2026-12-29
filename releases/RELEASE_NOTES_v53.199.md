# Release notes: v53.199

Date: 29 December 2026

Problem 264 upgrade (solved in part): Johan Wästlund (2026), arXiv:2602.07563, Section 4.2, Conjecture 11 (`C:zeroFree`).

- Extends the exact proof from k = 4 (v53.198) to k = 5, 6, and 7: for each k in {4, 5, 6, 7} and all integers m, n >= k, the bipartite matching moment generating function F_{k,m,n}(t) has no complex zeros in the closed disk |t| <= mn/k (strictly stronger than the open disk |t| < mn/k). Wästlund proves Conjecture 11 only for k <= 3 (Proposition `P:zeroFree3`).
- Proof method for k = 5, 6, 7: exact symbolic difference D_k(t) = P_{k,m,n}(t) - P_{J,k,m,n}(t) in Z[m, n, t], exact integer Chebyshev-Sturm ratio bounds on leading monomials, monotone exact `Fraction` rectangular/diagonal and fixed-m Rouche tail bounds, and exact integer Schur-Cohn certification for every remaining integer pair.
- Independently re-verified without floating point in `swarm6/gate/wastlund-k4/GATE-k567.md` (verdict PASS for k = 5, 6, and 7, 29 December 2026):
  - k = 4 (v53.198, `GATE.md`): 256 / 256 Schur-Cohn pairs.
  - k = 5: 163 terms in Z[m, n, t], 4 Sturm bounds (d_lead = 4), M_0 = 20 (0.998202), 996 / 996 Schur-Cohn pairs (0.39 s).
  - k = 6: 685 terms in Z[m, n, t], 9 Sturm bounds (d_lead = 6), M_0 = 38 (0.936049), 4,827 / 4,827 Schur-Cohn pairs (7.97 s).
  - k = 7: 2,140 terms in Z[m, n, t], 25 Sturm bounds (d_lead = 10), M_0 = 50 (0.891330), 5,857 / 5,857 Schur-Cohn pairs (70.74 s).
- Recorded in `verification/ledger/` as `wastlund-bipartite-matching-mgf-zeros-k567` (pass, v53.199). No Lean 4 formalisation yet.
- Scope: cases k >= 8 remain open (`part`).
- Counts: 250 solved open problems (190 in full, 60 in part; unchanged).

Links:
- [Problem 264 page](https://sebthedoc.github.io/the-price-of-being-right/solved/wastlund-bipartite-matching-mgf-zeros.html)
- [PROOF.md](../proofs/open-problems-solved/wastlund-bipartite-matching-mgf-zeros/PROOF.md)
- [README.md](../proofs/open-problems-solved/wastlund-bipartite-matching-mgf-zeros/README.md)
