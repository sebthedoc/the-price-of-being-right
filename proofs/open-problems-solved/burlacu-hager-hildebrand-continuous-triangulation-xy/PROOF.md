# Proof Summary: Burlacu, Hager, and Hildebrand Conjecture 6.1 (Partial Results)

Target slug: `burlacu-hager-hildebrand-continuous-triangulation-xy`
Source: Robert Burlacu, Lukas Hager, and Robert Hildebrand, "Optimal triangulations for piecewise linear approximations of non-convex variable products", arXiv:2604.04026v1 (5 April 2026), category `math.OC`, 36 pp.
Status: part-solved (`part`). Edition v53.196, 29 December 2026.

## 1. Exact statement

Verbatim quote from Section 6.2 ("Continuous approximations"), p. 32 of arXiv:2604.04026v1:

> Conjecture 6.1 (Optimality extends to all continuous triangulations). Let T be any locally finite triangulation of R^2 and let f be a continuous pwl. epsilon-approximation of F(x, y) = xy with respect to T. Then the triangle density satisfies delta(T) >= sqrt(3)/(8*epsilon).

The companion code repository cited in the paper (p. 19) is `https://github.com/RobertHildebrand/OptimalTriangulationsForQuadratics`.

Status: Conjecture 6.1 remains open as a full theorem for arbitrary locally finite triangulations with varying vertex deviations. The partial results below are rigorously proved and verified.

## 2. Notation

Notation follows arXiv:2604.04026v1 (Lemmas 4.2, 5.4, 5.5). For a vertex v_i with position (x_i, y_i) and deviation d_i = f(v_i) - x_i y_i in [-epsilon, epsilon], define slacks

a_i = sqrt(epsilon - d_i),   b_i = sqrt(epsilon + d_i),   a_i^2 + b_i^2 = 2*epsilon.

For an edge e_ij between v_i and v_j with edge product k_ij = (x_j - x_i)(y_j - y_i), the L_infinity error bound |f(x, y) - xy| <= epsilon along e_ij is equivalent (Lemma 5.4, pp. 20-21) to:
- k_ij <= (a_i + a_j)^2 if k_ij > 0,
- -k_ij <= (b_i + b_j)^2 if k_ij < 0,
- no constraint if k_ij = 0.

Writing k_1 = k_12, k_2 = k_13, k_3 = k_23, the triangle area satisfies (Lemma 5.5(i), p. 21):

4 * Area(T)^2 = (k_1 + k_2 - k_3)^2 - 4*k_1*k_2.

## 3. Partial results proved

### Proposition 1 (proof of Remark 6.1, p. 32)

There is no locally finite triangulation T of R^2 and continuous pwl. epsilon-approximation f of F(x, y) = xy such that every triangle T in T has area A_gen* = 32*sqrt(3)*epsilon/9.

Proof sketch. Without loss of generality set epsilon = 1. By Theorem 1.1 (p. 5) and Corollary 5.14 (p. 25) in arXiv:2604.04026v1, every triangle attaining area A_gen* = 32*sqrt(3)/9 must have vertex deviations either (-1, 7/9, 7/9) (type LHH) or (1, -7/9, -7/9) (type HLL).

For an LHH triangle with d_1 = -1 and d_2 = d_3 = 7/9, the box bounds are k_1, k_2 in [-16/9, 32/9] and k_3 in [-64/9, 8/9]. Checking all box corners outside the region (k_1 > 0, k_2 > 0, k_3 < 0) gives maximum area 16/3 = 5.3333... (strictly below A_gen* = 32*sqrt(3)/9 = 6.1584...). By separate convexity of 4*Area(T)^2 in (k_1, k_2, k_3), every LHH triangle of area A_gen* satisfies k_12 > 0, k_13 > 0, and k_23 < 0.

Pick any vertex u with d(u) = -1 (or symmetrically d(u) = 1 if every triangle is HLL). Every triangle incident to u is LHH with u as the -1 vertex. Translating u = (0, 0), every neighbor h satisfies x_h y_h = k(u, h) > 0, so h lies strictly in Q_1 = {x > 0, y > 0} or strictly in Q_3 = {x < 0, y < 0}. For any two consecutive neighbors h, h' around u, k(h, h') = (x_{h'} - x_h)(y_{h'} - y_h) < 0, which prevents jumping between Q_1 and Q_3 (where both differences share the same sign, giving k(h, h') > 0). Hence all neighbors of u lie in a single open quadrant (Q_1 or Q_3), contradicting that u is an interior point of the union of its incident triangles.

In `BhhXy.lean`, `lhh_sign_forced` proves the sign forcing for epsilon = 1, and `lhh_same_quadrant` and `lhh_all_neighbors_same_quadrant` prove the cyclic quadrant forcing. The final topological step (an interior vertex of a locally finite triangulation of R^2 cannot have all neighbors strictly inside a single open quadrant Q_1 or Q_3, plus the symmetric HLL case) is argued in prose.

### Proposition 2 (sharp linear-in-deviation bound for ++- and --+ triangles)

Let T = (v_1, v_2, v_3) be a triangle admitting a linear epsilon-approximation of F(x, y) = xy with vertex deviations d_1, d_2, d_3 in [-epsilon, epsilon]. If k_1 = k_12 >= 0, k_2 = k_13 >= 0, and k_3 = k_23 <= 0 (type ++- with v_1 as +-apex), then

Area(T) <= (8*epsilon - 2*d_1 + d_2 + d_3) / sqrt(3),

with equality if and only if d_1 = d_2 = d_3 = epsilon/3, k_1 = k_2 = 8*epsilon/3, and k_3 = -16*epsilon/3. By symmetry (y -> -y, d -> -d, k -> -k), if k_1, k_2 <= 0 and k_3 >= 0 (type --+ with v_1 as --apex), then

Area(T) <= (8*epsilon + 2*d_1 - d_2 - d_3) / sqrt(3).

Proof idea. Write w = -k_3 >= 0 and relax the positive-edge bounds via AM-GM to Phat_12 = 2(2*epsilon - d_1 - d_2), Phat_13 = 2(2*epsilon - d_1 - d_3), keeping Q = (b_2 + b_3)^2. By separate convexity of 4*Area(T)^2 in each edge product, it suffices to check the 8 corners of the box [0, Phat_12] x [0, Phat_13] x [0, Q]. At (Phat_12, Phat_13, Q), the difference c^2 R^2 - 4*Area(T)^2 (with c = 2/sqrt(3), R = 8*epsilon - 2*d_1 + d_2 + d_3, u = epsilon - d_1 - d_2 - d_3, Delta_Q = (b_2 - b_3)^2) equals the exact square (4/3)*(2*u + (3/2)*Delta_Q)^2 >= 0. At (Phat_12, 0, Q), completing the square in b_2 yields a nonnegative sum. The remaining corners are dominated. Equality analysis forces a_1 = a_2 = a_3 and u = 0, so d_1 = d_2 = d_3 = epsilon/3.

Fully Lean-verified in `BhhXy.lean`: `case1_exact_identity`, `case2_exact_identity`, `prop2_plus_plus_minus`, `prop2_minus_minus_plus`, `prop2_plus_plus_minus_eq_iff`, and `prop2_equality_witness`.

### Corollary 1 (constant-deviation bound for arbitrary locally finite triangulations)

Let T be any locally finite triangulation of R^2 and f a continuous pwl. epsilon-approximation of F(x, y) = xy with constant vertex deviation d(v) = Delta in [-epsilon, epsilon]. Then every triangle T in T satisfies Area(T) <= 8*epsilon/sqrt(3), so delta(T) >= sqrt(3)/(8*epsilon).

This extends Theorem 1.3 (pp. 6, 30-31) of arXiv:2604.04026v1 from parallelogram tilings to arbitrary locally finite triangulations with constant deviation. For ++- and --+ triangles it follows immediately from Proposition 2 (since -2*Delta + Delta + Delta = 0). For +++ and --- triangles, Area(T) <= 2*(epsilon -/+ Delta) <= 4*epsilon < 8*epsilon/sqrt(3). If at least one edge has k_ij = 0, then Area(T) <= 4*epsilon < 8*epsilon/sqrt(3).

The pointwise bound over all edge-sign patterns is Lean-verified in `BhhXy.lean` as `corollary1_const_dev`. The density limit step delta(T) >= sqrt(3)/(8*epsilon) follows directly from the uniform pointwise upper bound.

### Additional analytic results (prose, not in Lean)

- Corollary 2 (balanced sign patterns with varying deviations): for any triangulation whose triangles are all of type ++- or --+ and satisfy b_+(v) - 2*n_+(v) = b_-(v) - 2*n_-(v) at every vertex v, delta(T) >= sqrt(3)/(8*epsilon) holds even for arbitrary varying vertex deviations d_v in [-epsilon, epsilon].
- Coordinate-ray counting identity: around every interior vertex v, the four rays (+x, +y, -x, -y) contribute total ray count 4; every ++- or --+ triangle contributes (0, 1, 1) at (apex, base, base) and every +++ or --- triangle contributes (0, 2, 0), matching Euler's formula 2|F| = 4|V|.
- Periodic-triangulation numerical search (epsilon = 1, A* = 8/sqrt(3) = 4.6188021535): 160 random periodic Delaunay triangulations (V = 3, 4, 5, 6) and 9 structured lattices found zero counterexamples.

## 4. What remains open

General Conjecture 6.1 with arbitrary varying vertex deviations remains open. A vertex with low deviation d_v < epsilon/3 can have a surplus of +-apex corners (n_+(v) > b_+(v)/2), creating positive vertex weight d_v * (b_+(v) - 2*n_+(v)) > 0. Closing the full conjecture requires quantifying the global area deficit of axis-hugging bridge triangles connecting Q_1 and Q_3 fans around such low-deviation vertices.

## 5. Lean 4 verification and novelty check

`BhhXy.lean` (sha256 `5ca0e050dc06010687672532791ebe2a7738fcbaafc831a08fb2755eaeff6d9d`) compiles with exit code 0 via `wave216-open-problem/lean_slot.sh`, with zero forbidden tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`). All 11 `#print axioms` checks depend strictly on `[propext, Classical.choice, Quot.sound]`; see [`axioms.txt`](axioms.txt).

Web searches on 29 December 2026 found no April to December 2026 follow-up proof or counterexample to Conjecture 6.1 beyond arXiv:2604.04026v1. The work and independent gate check were performed by AI agents and a proof assistant. No human expert has reviewed this result.
