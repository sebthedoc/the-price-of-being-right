# Problem 263: Continuous Triangulation Density for Piecewise Linear Approximation of xy

Status: part-solved (`part`). Edition v53.196 (29 December 2026).

Source: Robert Burlacu, Lukas Hager, and Robert Hildebrand, "Optimal triangulations for piecewise linear approximations of non-convex variable products", arXiv:2604.04026v1 (5 April 2026), Section 6.2, Conjecture 6.1, p. 32.

Question: For any locally finite triangulation T of R^2 and any continuous piecewise linear epsilon-approximation f of F(x, y) = xy with respect to T, does the triangle density satisfy delta(T) >= sqrt(3)/(8*epsilon)?

Answer (in part): General Conjecture 6.1 with arbitrary varying vertex deviations remains open. We prove and partially formalize three new results in Lean 4:
1. Proposition 1 (proof of Remark 6.1, p. 32): no locally finite triangulation can consist exclusively of optimal general triangles of area 32*sqrt(3)*epsilon/9. (Sign forcing for epsilon = 1 and cyclic quadrant forcing are in Lean; the final topological step and symmetric HLL case are in prose.)
2. Proposition 2 (sharp linear-in-deviation bound): every ++- triangle satisfies Area(T) <= (8*epsilon - 2*d_1 + d_2 + d_3)/sqrt(3), with equality if and only if d_1 = d_2 = d_3 = epsilon/3, k_1 = k_2 = 8*epsilon/3, and k_3 = -16*epsilon/3 (and symmetrically for --+). Fully Lean-verified.
3. Corollary 1 (constant-deviation bound for arbitrary locally finite triangulations): extending Theorem 1.3 beyond parallelogram tilings, if d(v) = Delta in [-epsilon, epsilon] is constant across all vertices, every triangle satisfies Area(T) <= 8*epsilon/sqrt(3), so delta(T) >= sqrt(3)/(8*epsilon). The pointwise bound is Lean-verified; the density limit step is in prose.

Files in this directory:
- [`BhhXy.lean`](BhhXy.lean): Lean 4 formalization (`det2_sq_eq_areaSq4`, `case1_exact_identity`, `case2_exact_identity`, `prop2_plus_plus_minus`, `prop2_minus_minus_plus`, `prop2_plus_plus_minus_eq_iff`, `prop2_equality_witness`, `corollary1_const_dev`, `lhh_sign_forced`, `lhh_same_quadrant`, `lhh_all_neighbors_same_quadrant`). Compiles with exit code 0 using strictly `[propext, Classical.choice, Quot.sound]`; see [`axioms.txt`](axioms.txt).
- [`PROOF.md`](PROOF.md): self-contained proof summary, scope limits, and literature check.
- [`axioms.txt`](axioms.txt): `#print axioms` output for all 11 checked declarations in `BhhXy.lean`.

Citation note: the source preprint's Remark 6.1 refers to "Theorem 5.14"; the actual heading on p. 25 of arXiv:2604.04026v1 is Corollary 5.14, which is used here.

What is not yet in Lean 4 or remains open: the final topological step of Proposition 1, the density limit step of Corollary 1, Corollary 2 (balanced sign patterns with varying deviations), the coordinate-ray counting identity, and full Conjecture 6.1 for arbitrary locally finite triangulations with varying vertex deviations.

Literature check (29 December 2026): searches found only arXiv:2604.04026v1 and its companion GitHub repository, with no April to December 2026 follow-up proof or counterexample. The work and independent gate check were performed by AI agents and a proof assistant. No human expert has reviewed this result.
