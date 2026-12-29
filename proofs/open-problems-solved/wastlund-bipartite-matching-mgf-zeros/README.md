# Zero-free disk for the bipartite matching moment generating function for k = 4, 5, 6, 7, and 8

Source: Johan Wästlund, "Moment generating functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 [math.PR, cs.DM] (7 February 2026), Section 4.2, Conjecture 11 (`C:zeroFree`).

Status: solved in part (Edition v53.206; k = 4 in v53.198, k = 5, 6, 7 in v53.199). Exact symbolic and exact rational/integer proofs independently re-verified without floating point in the gate reviews (no Lean 4 formalisation yet).

## The question

Let F_{k,m,n}(t) be the moment generating function of the minimum-weight k-matching in a complete bipartite graph K_{m,n} with i.i.d. Exp(1) edge weights. Conjecture 11 (`C:zeroFree`) asks whether F_{k,m,n}(t) has no complex zeros in the open disk |t| < mn/k for all integers 1 <= k <= m, n.

## The answer (in part)

Yes for k = 4, 5, 6, 7, and 8 and all integers m, n >= k, in fact on the closed disk |t| <= mn/k (strictly stronger than the open disk |t| < mn/k). Wästlund proves Conjecture 11 only for k <= 3 (Proposition `P:zeroFree3`). All cases k >= 9 remain open.

## Proof outline

1. Compute the exact symbolic polynomial difference D_k(t) = P_{k,m,n}(t) - P_{J,k,m,n}(t) in Z[m, n, t] against Janson's approximating function J_{k,m,n}(t) = Q_{k-1,m,n}(t) / Q_{k,m,n}(t), confirming no (m - r) or (n - r) denominators remain and converting symmetrically to D_k(s; sigma, tau) under t = (mn/k) s.
2. Bound the tail regions in exact rational arithmetic:
   - k = 4: exact rational term-by-term Rouche bounds on 10 tail regions covering all real m, n >= 4 outside 256 integer pairs (up to symmetry).
   - k = 5, 6, 7, 8: exact integer Chebyshev-Sturm ratio bounds on leading monomials sigma^a tau^b (a + 2b <= d_lead) and fixed-m leading v^p terms, combined with monotone exact `Fraction` distortion and lower bounds to prove rectangular/diagonal thresholds M_0 = 20 (k = 5), M_0 = 38 (k = 6), M_0 = 50 (k = 7), and M_0 = 73 (k = 8) plus fixed-m tails for k <= m < M_0.
3. Certify every remaining integer pair k <= m <= n via exact integer Schur-Cohn reduction, showing zero roots in the closed unit disk |s| <= 1:
   - k = 4: 256 / 256 pairs
   - k = 5: 996 / 996 pairs (tightened from 1,275 in the source report)
   - k = 6: 4,827 / 4,827 pairs (tightened from 6,187 in the source report)
   - k = 7: 5,857 / 5,857 pairs
   - k = 8: 10,499 / 10,499 pairs (293,972 / 293,972 strict inequalities; tightened from 10,508 in the source report)

## Scope notes and verification

- Independently re-verified from scratch without floating point: `swarm6/gate/wastlund-k4/GATE.md` (k = 4, verdict PASS), `swarm6/gate/wastlund-k4/GATE-k567.md` (k = 5, 6, 7, verdict PASS), and `swarm6/gate/wastlund-k4/GATE-k8.md` (k = 8, verdict PASS), all 29 December 2026.
- Minor source-paper typo noted: in the proof of Proposition `P:zeroFree3` in `Moments1.tex`, the t^3 term of P_J(t) is printed as +2t^3 rather than -2t^3; this does not affect the proofs.
- No Lean 4 formalisation yet.
- Cases k >= 9 remain open (status: `part`).
- Prior-work searches covering February to December 2026 found no follow-up paper or Zenodo entry proving Conjecture 11 for k >= 4.
- Conjecture 10 cumulant checks in the source report were not gated and are not claimed here.

See [PROOF.md](PROOF.md) for the complete proofs.
No human expert has reviewed this result.
