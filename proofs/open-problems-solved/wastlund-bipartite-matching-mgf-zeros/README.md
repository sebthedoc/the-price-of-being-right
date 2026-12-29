# Zero-free disk for the bipartite matching moment generating function at k = 4

Source: Johan Wästlund, "Moment generating functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 [math.PR, cs.DM] (7 February 2026), Section 4.2, Conjecture 11 (`C:zeroFree`).

Status: solved in part (Edition v53.198). Exact symbolic and exact rational/integer proof independently re-verified without floating point in the gate review (no Lean 4 formalisation yet).

## The question

Let F_{k,m,n}(t) be the moment generating function of the minimum-weight k-matching in a complete bipartite graph K_{m,n} with i.i.d. Exp(1) edge weights. Conjecture 11 (`C:zeroFree`) asks whether F_{k,m,n}(t) has no complex zeros in the open disk |t| < mn/k for all integers 1 <= k <= m, n.

## The answer (in part)

Yes for k = 4 and all integers m, n >= 4, in fact on the closed disk |t| <= mn/4 (strictly stronger than the open disk |t| < mn/4). Wästlund proves Conjecture 11 only for k <= 3 (Proposition `P:zeroFree3`). All cases k >= 5 remain open.

## Proof outline

1. Compute the exact symbolic polynomial difference D_4(t) = P_{4,m,n}(t) - P_{J,4,m,n}(t) in Z[m, n, t] against Janson's approximating function J_{4,m,n}(t) = Q_{3,m,n}(t) / Q_{4,m,n}(t), yielding D_4(t) = t^2 (c_2 + c_3 t + c_4 t^2 + c_5 t^3).
2. Rescale t = (mn/4) s and apply exact rational term-by-term Rouche bounds on |s| = 1 across 10 tail regions covering all real (m, n) with m, n >= 4 except 256 integer pairs (up to symmetry in m and n).
3. Certify all 256 remaining integer pairs 4 <= m <= n via exact integer Schur-Cohn reduction, showing zero roots in the closed unit disk |s| <= 1 for every pair.

## Scope notes and verification

- Independently re-verified from scratch without floating point in `swarm6/gate/wastlund-k4/GATE.md` (verdict PASS, 29 December 2026).
- Minor source-paper typo noted: in the proof of Proposition `P:zeroFree3` in `Moments1.tex`, the t^3 term of P_J(t) is printed as +2t^3 rather than -2t^3; this does not affect the k = 4 proof.
- No Lean 4 formalisation yet.
- Cases k >= 5 remain open (status: `part`).
- Prior-work searches covering February to December 2026 found no follow-up paper or Zenodo entry proving Conjecture 11 for k = 4.
- Numerical exploration for k = 5..8 in the source report was not gated and is not claimed here.

See [PROOF.md](PROOF.md) for the complete proof.
No human expert has reviewed this result.
