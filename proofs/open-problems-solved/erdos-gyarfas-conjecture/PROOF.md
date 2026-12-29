# Erdos-Gyarfas Conjecture: Literature Check, Analytic Improvement, and Structured Search

## 1. Summary

We reviewed the requested late-2026 literature on the Erdos-Gyarfas conjecture (minimum degree at least 3 implies a cycle of length 2^k for some integer k >= 2), tightened the explicit girth constant in Theorem 1.4(ii) of Fuhong Ma (arXiv:2612.42014v1, 25 Dec 2026) from 5000 log log n to 720 log log n (nearly a 7x improvement under the same degree-deficit hypothesis Z(G) <= n/200), and ran an exact C power-of-two cycle checker over structured and random cubic and cubic bipartite graphs at n = 24..100.

## 2. Literature Check (through 30 Dec 2026)

1. Fuhong Ma, "The Erdos-Gyarfas Conjecture for Graphs of Large Girth", arXiv:2612.42014v1 (25 Dec 2026). Proves that there exist absolute integers g_0 and n_0 such that for a graph G of order n and girth at least g with degree deficit Z(G) = sum_v (3 - d_G(v))_+:
   - (i) if g >= g_0 and Z(G) <= n/(100 h(n)) with h(x) = 1 + log log(ex), then [t^9, t^10] intersect 2Z is contained in L(G) for some t in [3g/10, log n];
   - (ii) if n >= n_0, g >= 5000 log log n, and Z(G) <= n/200, then the same conclusion holds.
   Setting Z(G) = 0 gives the conjecture for all graphs of minimum degree at least 3 and girth at least g_0.

2. Daniel Garcia, "Small graphs without power-of-two cycles: a lower bound of 24, a correction to a construction of Exoo, and explicit bounds for f(k)", arXiv:2609.04686v1 (4 Sep 2026). Proves via DRAT-certified SAT search that every graph of minimum degree at least 3 on at most 23 vertices contains a 4-cycle or an 8-cycle (so any counterexample has n >= 24). Repairs Exoo's 450-vertex graph for f(5) <= 450 and proves f(k) <= 15 n_3(2^{k-2} + 1), giving f(6) <= 32640. Notes that orientations of AGL(1, p) girth-14 Cayley graphs for p = 29, 31 (orders 812, 930) remain undecided for improving f(6). Later December 2026 Zenodo and Hexagon Math deposits tighten these bounds: M. Devine (10.5281/zenodo.25637305, 25 Dec 2026, updating 10.5281/zenodo.25376671 of 18 Dec 2026) gives a computer-assisted verification through order n <= 71 for all simple graphs with delta(G) >= 3; A. Voskresenskii (10.5281/zenodo.25640356, 25 Dec 2026) gives explicit cubic witness graphs for f(5) <= 378 and f(6) <= 8980; and C. Kwok (10.5281/zenodo.25749060, 29 Dec 2026) gives a Lean 4 formalization and certificates for modular cubic Cayley graphs.

3. Julius Tranquilli, "A 60-Vertex Lower Bound for Cubic Bipartite Counterexamples to the Erdos-Gyarfas Conjecture", arXiv:2608.02675v1 (2 Aug 2026, DOI:10.5281/zenodo.21695513). Proves by certified exhaustive configuration search that every simple cubic bipartite graph on at most 58 vertices contains a cycle of length 4, 8, or 16, so any cubic bipartite counterexample has at least 60 vertices.

4. Hexagon Math / Zenodo / Palomar web check through 30 Dec 2026: identified two distinct papers by RA fangtang plus Janis Klaise's formal proof of the cubic planar case (10.5281/zenodo.25327729, 19 Dec 2026). First, hexagon:2612.04340v1 (19 Dec 2026, Zenodo 10.5281/zenodo.25418997), "Sharp Power-of-Two Cycle Bounds for the Erdos-Gyarfas Conjecture at Treewidth at Most Four, Abelian Lifts, and Triangle-Replaced Expanders", proves sharp bounds 16 for tw(G) <= 3 and 32 for tw(G) <= 4 and contains no girth-deficit theorem. Second, hexagon:2612.07229v1 (24 Dec 2026, Zenodo 10.5281/zenodo.25596411), "Power-of-Two Cycles and Even-Cycle Intervals in Graphs of Minimum Degree Three and Large Girth", establishes large girth / minimal core girth >= 487 under the sublinear defect bound b(W) <= |W| / (100 log_2(2|W|)) with a 12-module, 11,652-line zero-sorry Lean 4 + Mathlib formalization.

Regime distinction: for delta(G) >= 3 (Z(G) = 0) or under sublinear defect (b(W) <= |W| / (100 log_2(2|W|)) in hexagon:2612.07229v1 Theorem 1.2, or Z(G) <= n / (100(1 + log log(en))) in Ma's Theorem 1.4(i)), both hexagon:2612.07229v1 and Ma's Theorem 1.4(i) yield a constant girth g_0 independent of n (strictly smaller than 720 log log n once n > exp(exp(g_0 / 720))). Neither applies in the linear degree-deficit regime Z(G) <= n / 200 (the 200-round peeling budget in Lemma 2.1(d) of hexagon:2612.07229v1 multiplies initial defect by 2^201). Accordingly, the 720 log log n bound in Section 3 is strictly a linear-deficit theorem (Z(G) <= n / 200), yielding the corresponding edge-transversal corollary (tightening Ma's Corollary 6.1) that in any n-vertex counterexample with delta(G) >= 3 and n >= n_0, every edge set meeting all cycles of length < 720 log log n has size > n / 400.

All downloaded PDFs were deleted after text extraction under $RCT_SWARM_TMP/erdos-gyarfas.

## 3. Analytic Improvement Past arXiv:2612.42014v1

Following the proof structure of Fuhong Ma (arXiv:2612.42014v1), we improve Theorem 1.4(ii) without weakening the degree-deficit bound Z(G) <= n/200.

Theorem (tightened explicit logarithmic girth threshold). There exists an absolute integer n_0 such that for every finite simple graph G of order n >= n_0, girth at least g, and Z(G) <= n/200, setting t = log |V(H)| for a minimum-order nonempty induced subgraph H with Z(H) <= |V(H)| f(|V(H)|), where f(m) = 0.005 + 0.001 / log(em), we have 3g/10 <= t <= log n and:
- (a) if g >= 720 log log n, then G contains a simple cycle of length 2^j for some integer j with 200 w^2 <= 2^j < 400 w^2, where w = ceil(1.2 * 10^5 t^3) + 2;
- (b) if g >= 1010 log log n, then [t^7, t^8] intersect 2Z is contained in L(G);
- (c) if g >= 1300 log log n, then [t^9, t^10] intersect 2Z is contained in L(G).

### Proof Verification of (a)

The argument modifies only the constants and parameters in Sections 2 to 4 of arXiv:2612.42014v1:

1. Minimal subgraph and expansion (replacing Lemma 2.1).
   Put f(m) = 0.005 + 0.001 / log(em). Then 0.005 <= f(m) <= 0.006 for all m >= 1, so G is eligible. Choose a nonempty induced subgraph H of minimum order N = |V(H)| satisfying Z(H) <= N f(N), and put t = log N. The average degree of H is at least 3 - f(N) >= 2.994, so the irregular Moore bound gives t >= floor((g - 1)/2) log(1.994) >= 3g/10 for large g (since log(1.994)/2 = 0.345071 > 0.3).
   For 3N/4 <= m <= N, -f'(m) = 0.001 / (m (log(em))^2) >= 0.001 / (N (1 + t)^2), so by the mean value theorem f(3N/4) - f(N) >= 2.5 * 10^-4 / (1 + t)^2. Thus Lemma 2.1 gives |N_H(X)| >= alpha |X| for every nonempty X subset V(H) of size at most N/2, where alpha = 4 * 10^-5 / (1 + t)^2 (since 2.5 * 10^-4 / 6 = 4.1667 * 10^-5 > 4 * 10^-5).
   For the edge-incidence bound, write h_0(m) = m / log(em). Its derivative is h_0'(m) = log m / (log(em))^2, which has global maximum 1/4 for m >= 1 (attained at m = e). Hence for every proper nonempty X subset V(H) of size x,
   3x - 2 I_H(X) <= Z(H) - Z(H - X) < N f(N) - (N - x) f(N - x) <= (0.005 + 0.00025) x = 0.00525 x,
   so I_H(X) > 1.497375 x > 1.497 x.

2. Parameters and connecting paths (replacing (2.5) and Lemma 2.3).
   With alpha = 4 * 10^-5 / (1 + t)^2, for large t we have log N / log(1 + alpha/2) <= 5.5 * 10^4 t^3. Thus two balls of radius t^2 plus O(t^3) intersect, yielding a connecting path of length at most C_1 t^3 where C_1 = 1.2 * 10^5. Set w = ceil(C_1 t^3) + 2.
   In Lemma 2.4, choose P = 2^j to be the least power of 2 at least 200 w^2, so 200 w^2 <= P < 400 w^2. Then L = P/2 - 10w gives m_i >= L/(2w) = P/(4w) - 5 >= 50w - 5 > 20w, so each chain contains at least floor(m_i/2) >= 10w >= (P - q)/2 independent length-2 adjustments.
   For large t, w <= 1.3 * 10^5 t^3, so 3P < 3 * 400 * (1.3 * 10^5)^2 t^6 = 2.028 * 10^13 t^6 < C_p t^6 with C_p = 2.1 * 10^13.
   The forbidden set F of all prior connecting paths and three initial vertices satisfies |F| <= (3P + 4)(C_1 t^3 + 1) + 3 <= C_F t^9 with C_F = 3 * 10^18 (since C_p C_1 = 2.52 * 10^18 < 3 * 10^18).
   Set p = ceil(C_p t^6), b = ceil(C_b t^9) with C_b = 5 * 10^21, and M = ceil(C_M t^17) with C_M = 5 * 10^41. Then:
   - |F| / b <= C_F / C_b = 0.0006 <= 0.001;
   - |T| <= |F| + p t^2 + 4 p b <= 5 p b for large t, while alpha M / 2 has leading coefficient 2 * 10^-5 C_M = 10^37 > 5 C_p C_b = 5.25 * 10^35 (ratio 19.05x), so alpha q - |T| >= alpha q / 2 holds for all q >= M.

3. Tightened attachment lemma (replacing Lemma 3.1, unmarked case c = 0).
   Set delta = 0.0245 and beta = 0.212. Under g >= 720 log log n >= 720 log t, every set X of size at most 4M satisfies e_H(X) <= (1 + delta) |X|. Indeed, otherwise H[X] has average degree greater than 2(1 + delta) = 2.049, so the irregular Moore bound gives log |X| >= (g/2 - 2) log(1.049) = (360 log t - 2)(0.0478373294...) = 17.2214 log t - O(1) > 17 log t + log(4 C_M) for large t, a contradiction.
   In Lemma 3.1, prune nonempty sets of size at most M with |N_K(X)| < beta |X|. Setting A = V(C) union U union T with u = |U| and |T| <= beta u, for 0 < u <= 2M we have |A| <= s + (1 + beta) u <= 4M, and
   1.497 u < I_H(U) <= e_H(A) - s <= (1 + delta)(s + (1 + beta) u) - s = 0.0245 s + 1.241694 u.
   Hence 0.255306 u < 0.0245 s, giving u < 0.095963 s < 0.096 s. By the same bootstrap as in Ma's Lemma 3.1 (the first step exceeding 0.096 s gives u <= 0.096 s + M <= 2M), this bound holds throughout pruning.
   Every vertex of C has degree at least 3 in H, so each bad position on C is incident with at least one edge of H[V(C) union U] outside E(C). The number of bad positions is at most
   2((1 + delta)(s + u) - s) <= 2(0.0245 + 1.0245 * 0.096) s = 0.245704 s < 0.25 s.
   (The unrounded ratio u/s < 0.0245 / 0.255306 = 0.095963275... gives 0.245629 s, also < 0.25 s.)
   Thus strictly more than 0.5 s indices i have both i and i + floor((s - 1)/2) good, so two consecutive such indices exist. For any r with 4r + 6 < g, one pair satisfies dist_K(x, y) > 2r.

4. Disjoint regions and buffers (replacing Lemma 4.1 and the proof of Theorem 1.4(ii)).
   Set r_1 = ceil(47 log t), r_2 = ceil(42 log t), r = r_1 + r_2 <= ceil(89 log t) + 1 < 89 log t + 2, and R_0 = ceil(179 log t).
   Then R_0 = ceil(179 log t) >= 179 log t > 178 log t + 6 > 2(r + 1) for all log t > 6, and 4(R_0 + 12) + 2 = 716 log t + O(1) < 720 log t <= g for large t (and likewise 4r + 6 < g).
   In Lemma 4.1, |A| <= p t^2 = O(t^8), so |A|^2 = O(t^16) = o(N). The backward recurrence yields |B_{R_0 + 1}| <= (2^-11 + (1 - 2^-11) * 0.006 + o(1)) N < 0.007 N. Deleting B_{R_0} and all vertices of degree at most 2 (at most 0.006 N vertices, incident with at most 0.012 N edges) leaves at least (1.497 - 0.007 - 0.012) N = 1.478 N edges, hence average degree greater than 2.8, guaranteeing a cycle of length at most t^2.
   For each cycle, take the BFS prefix D_z of order b in K at z in {x, y}. Since 47 log(1.212) = 9.0368 > 9, we have (1 + beta)^{r_1} > b for large t, so each buffer has radius at most r_1 and the buffers are disjoint.
   Growing from D_z in K - F for at most r_2 steps stays within distance r_1 + r_2 <= r of z in K (hence inside S = B_H(V(C), r + 1) and disjoint from D_{z'}, since r_1 + r_2 + 1 + r_1 < 2r). For b <= q < M, each step adds at least beta q - |F| >= (0.212 - 0.001) q = 0.211 q vertices. Since 42 log(1.211) = 8.0408 > 8, we have b (1.211)^{r_2} > M for large t, establishing (2.6). Applying Lemma 2.4 yields a cycle of length P = 2^j.

Parts (b) and (c) follow identically by keeping the full interval exponents (exp_p, exp_b, exp_M) = (8, 13, 24) and (10, 16, 31) with the same (delta, beta) = (0.0245, 0.212) and f(m) = 0.005 + 0.001 / log(em), using fractional coefficients inside the ceiling radii to avoid integer-rounding overshoot:
- For (b) (1010 log log n, [t^7, t^8]): set r_1 = ceil(67.7 log t), r_2 = ceil(57.5 log t), and R_0 = ceil(251 log t), valid uniformly for all log t >= 30. This gives 67.7 log(1.212) = 13.0168 > 13, 57.5 log(1.211) = 11.0082 > 11, 2(r + 1) < 250.4 log t + 6 < 251 log t, and 4(R_0 + 12) + 2 < 1004 log t + 54 < 1010 log t. Note that part (b) relies essentially on Step 2's w = ceil(1.2 * 10^5 t^3) + 2 = Theta(t^3) rather than Ma's w = t^4 + 2, because at P = t^7 the ratio P / (4w) must exceed 10w.
- For (c) (1300 log log n, [t^9, t^10]): set r_1 = ceil(83.3 log t), r_2 = ceil(78.4 log t), and R_0 = ceil(324 log t), valid uniformly for all log t >= 18. This gives 83.3 log(1.212) = 16.0162 > 16, 78.4 log(1.211) = 15.0094 > 15, 2(r + 1) < 323.4 log t + 6 < 324 log t, and 4(R_0 + 12) + 2 < 1296 log t + 54 < 1300 log t.

All numerical inequalities were checked in Python (verify_theorem.py).

## 4. Exact C Search Over Structured and Random Graphs

We wrote and compiled (clang -O3) an exact rooted bitmask DFS checker with BFS distance pruning (eg_search.c) testing all power-of-two cycle lengths 2^k <= n (4, 8, 16, 32, 64). Every tested graph contained a power-of-two cycle (zero candidates, so no independent Python DFS verification of a candidate counterexample was triggered):

| Family | Order range | Tested | C4-free | C4,C8-free | Candidates | Max first 2^k |
| --- | --- | --- | --- | --- | --- | --- |
| Generalized Petersen GP(m, k) | 24..100 | 575 | - | - | 0 | 8 |
| 3-regular circulants C_n({a, n/2}) | 24..80 | 725 | - | - | 0 | 4 |
| 4-regular circulants C_n({a, b}) | 24..50 | 3994 | - | - | 0 | 4 |
| Dihedral cubic bipartite Cay(D_m, {s, sr^a, sr^b}) | 24..80 | 9715 | - | - | 0 | 16 |
| Random cubic (2000 per order) | 24..40 | 17978 | 1883 | 0 | 0 | 8 |
| Random cubic bipartite (1000 per order) | 60, 64, 68, 72 | 3688 | 30 | 0 | 0 | 8 |

Total graphs tested: 36675. Every single graph contained a cycle of length 4, 8, or 16.
