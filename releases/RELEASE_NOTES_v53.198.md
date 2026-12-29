# Release notes: v53.198

Date: 29 December 2026

New open problem 264 (solved in part): Johan Wästlund (2026), arXiv:2602.07563, Section 4.2, Conjecture 11 (`C:zeroFree`).

- Proves Conjecture 11 completely for k = 4 and all integers m, n >= 4: the bipartite matching moment generating function F_{4,m,n}(t) has no complex zeros in the closed disk |t| <= mn/4 (strictly stronger than the open disk |t| < mn/4). Wästlund proves Conjecture 11 only for k <= 3 (Proposition `P:zeroFree3`).
- Proof method: exact symbolic difference D_4(t) = P_{4,m,n}(t) - P_{J,4,m,n}(t) in Z[m, n, t], exact rational Rouche tail bounds across 10 regions covering all real m, n >= 4 outside 256 integer pairs (up to symmetry), and exact integer Schur-Cohn certification for all 256/256 remaining pairs.
- Verification: independently re-verified from scratch without floating point in `swarm6/gate/wastlund-k4/GATE.md` (verdict PASS, 29 December 2026). Recorded in `verification/ledger/` as `V-11309`. No Lean 4 formalisation yet.
- Scope: cases k >= 5 remain open (`part`).
- Counts: 250 solved open problems (190 in full, 60 in part).

Links:
- [Problem 264 page](https://sebthedoc.github.io/the-price-of-being-right/solved/wastlund-bipartite-matching-mgf-zeros.html)
- [PROOF.md](../proofs/open-problems-solved/wastlund-bipartite-matching-mgf-zeros/PROOF.md)
- [README.md](../proofs/open-problems-solved/wastlund-bipartite-matching-mgf-zeros/README.md)
