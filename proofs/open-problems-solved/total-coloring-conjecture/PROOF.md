> Priority note (30 December 2026). No claim of novelty is made for this bound: discharging results for sparse graphs are old and the journal literature has not been searched. The nearest earlier result we found is one degree lower: according to its abstract, Chang, Jing, Wang and Wu (Acta Math. Appl. Sin. Engl. Ser. 37 (2021), 738-746, [doi 10.1007/s10255-021-1039-3](https://doi.org/10.1007/s10255-021-1039-3); article not opened) prove that every graph G with maximum degree 6 and mad(G) < 23/5 admits an 8-total-colouring.

# Total Coloring Conjecture: Status at Degree 7 and a Discharging Bound

## 1. Literature Status Through 29 December 2026

The Total Coloring Conjecture (Behzad 1965, Vizing 1968) asserts that every finite simple graph G satisfies chi''(G) <= Delta(G) + 2.

Summary of verified results as of 29 December 2026:

- Delta <= 3: Rosenfeld (1971) and Vijayaditya (1971).
- Delta = 4 and Delta = 5: Kostochka (1977, 1996).
- Delta <= 6: Wu and Peng (Hexagon preprint 2612.00547v2, computer-assisted) and Zhu, Su, and Liu (arXiv:2612.22113v2, 28 December 2026, computer-free).
- Large Delta (Delta >= Delta_0 for an absolute constant Delta_0): Chen, Folz, and Shan (arXiv:2612.22204, 18 December 2026), proved even for loopless multigraphs of maximum edge multiplicity at most 2.
- Planar graphs: all cases are now settled (Sanders and Zhao 1999 for Delta >= 7; Kostochka / Rosenfeld / Vijayaditya for Delta <= 5; Wu and Peng, Hexagon 2612.00547v2, and Zhu, arXiv:2610.32717v2, for Delta = 6).
- General simple graphs with Delta = 7: no proof was found on arXiv, Hexagon, Zenodo, or Palomar through 29 December 2026. The degree-7 case remains open.

Related recent entries checked:

- arXiv:2612.00306 (Su and Zhu, 30 November 2026): total chromatic numbers of line graphs of complete and complete bipartite graphs.
- Zenodo DOI 10.5281/zenodo.23272098 (Chen and Shan, v0.2.0, October 2026): Lean 4 formalization and certificate checking for total coloring and auxiliary rainbow edge-coloring reductions.
- Palomar Registry (December 2026): entries on total coloring bounds and extensions (Uyar 2026).

The downloaded PDF for arXiv:2612.22113v2 was extracted to text for reading under $RCT_SWARM_TMP/total-color and deleted immediately afterward.

## 2. Analysis of arXiv:2612.22113v2 for Delta = 7

Zhu, Su, and Liu prove Theorem 1.3 (chi''(G) <= 8 for Delta(G) <= 6) by combining:

1. A weighted independent transversal criterion (Lemma 2.1) allowing per-part weight less than 1 provided the total deficit is strictly less than 1.
2. A maximal admissible packing theorem (Theorem 1.1): every r-regular graph with r >= 6 and clique number at most s >= 2 admits an optimal maximal packing of p = 1 + floor((r + 1) / (3 - 1/s)) matchings.
3. A refined packing theorem for 6-regular graphs (Theorem 1.2): every 6-regular graph admits an optimal maximal packing of 4 matchings, regardless of clique number. The only component type failing the general weight bound is a wheel (w = 1, l = 4, e = 0, weight 4/5); alternating-path exchanges between M_1 and M_4 make its center available as a fifth candidate.
4. A clique extension lemma (Lemma 6.1): for any graph G of maximum degree D >= 3 containing a clique C of order D, every proper (D + 2)-total-coloring of G - C extends to G. Thus every vertex-minimal counterexample to the conjecture satisfies omega(G) <= Delta(G) - 1.
5. A minimum deletion set X for G - W with clique-exchange reservations (Lemma 6.3), followed by a transfer-scheduling and leaf-cycle closing argument (Sections 5 and 6).

For r = 7, the packing results yield:

- Theorem 1.1 gives p = 3 matchings for general 7-regular graphs (s -> infinity), and p = 4 matchings for K_4-free (and triangle-free) 7-regular graphs (s = 3 gives 1 + floor(8 / (8/3)) = 4).
- Proposition 3.3 applies directly with k = 3 and r = 3k - 2 = 7 (q = 2k - 1 = 5): every 7-regular graph containing no 6 vertex-disjoint copies of K_5 admits an optimal maximal packing of 4 matchings.
- By Corollary 6.2, any vertex-minimal counterexample with Delta = 7 is K_7-free.

Obstructions to a direct extension of Sections 4 to 6 to Delta = 7:

1. Packing obstruction at p = 4: in Proposition 3.3 for r = 7, the sole component with positive deficit is a reachable component C of J - S inducing K_5 with w = 0, e = 0, and t(x) = 0 for all x in C. Its total weight is 5/6 (deficit 1/6). Unlike a wheel in the 6-regular case, C contains no vertex of W, so no alternating-path exchange can promote a sixth vertex of C into the candidate set. Meanwhile, assigning uniform weight 1/5 to K_5-vertices violates the explosion condition on a cubic subgraph of the conflict graph (6 * (1/5) > 1).
2. Packing obstruction at p = 5: achieving the same remaining degree profile as the 6-regular proof (d_H(w) = 3 for w in W, d_H(v) = 2 for v not in W, and q = 4 ordinary colors) requires p = 5 maximal matchings, which gives q = 4 = k, well below the threshold q >= 3k/2 of Theorem 1.1 and below the q = 4k/3 threshold of Theorem 1.2.
3. Coloring residual graph at p = 4: given 4 maximal matchings in a 7-regular graph, q = 5 ordinary colors remain, and H = G - M has d_H(w) = 4 for w in W (already assigned a special color) and d_H(a) = 3 for a in A = V(G) \ W. Extending a fixed proper 5-vertex-coloring phi of H[A] to a proper 5-edge-coloring of H avoiding phi(a) at each a in A is not directly solved by Vizing fans because Kempe chains can terminate at vertices of A whose label equals one of the two chain colors.

Computational check of the residual 5-edge-coloring question: we ran a backtracking solver (scripts in $RCT_SWARM_TMP/total-color/test_h.py, test_h2.py, and test_break.py) over 500 random cubic graphs with random proper 5-vertex-colorings, 240 random (3, 4)-graphs with proper 5-colorings on degree-3 vertices, 1,750 random graphs with d(a) <= 3 and d(w) <= 4, all 120 proper 5-colorings of K_4, 500 colorings of the Petersen graph, 600 greedily colored cubic graphs, and several near-overfull graphs derived from K_5 - e and C_7^2. Zero failures were found. A proof of this single fixed-vertex-coloring edge-coloring lemma would immediately imply chi''(G) <= 9 for every 5-colorable K_5-free graph with Delta(G) <= 7 (via doubling to a 7-regular K_5-free 5-colorable graph and applying Proposition 3.3).

## 3. Main Proved Result: A Self-Contained Discharging Bound for 7 <= Delta <= 12

We prove an elementary, computer-free total coloring bound for general (non-planar, possibly triangle- and K_5-containing) graphs of maximum degree 7 <= D <= 12 with bounded maximum average degree mad(G) = max { 2|E(H)| / |V(H)| : H subseteq G, |V(H)| >= 1 }.

Theorem. Let D be an integer with 7 <= D <= 12, and let G be a finite simple graph with Delta(G) <= D. If

    mad(G) < min(5, (6D - 6) / (D + 1)),

then chi''(G) <= D + 2. In particular, for D = 7, every finite simple graph with Delta(G) <= 7 and mad(G) < 9/2 satisfies chi''(G) <= 9.

Note on scope: the discharging proof below applies to every integer D >= 7, but the bound goes beyond the cited results only for the six finite degrees 7 <= D <= 12, and in particular at D = 7 where the threshold is mad(G) < 9/2 = 4.5 (compared to sqrt(14) = 3.7417). For D = 8, 9, 10, 11, 12, the threshold is 14/3, 24/5, 54/11, 5, and 5, respectively (versus sqrt(2D) = 4.0000, 4.2426, 4.4721, 4.6904, and 4.8990). For all D >= 13, the bound is strictly superseded by Borodin, Kostochka, and Woodall (J. Combin. Theory Ser. B 71 (1997), 184-204) and Woodall (Discrete Math. 310 (2010), 1167-1171), who prove that every loopless multigraph with Delta(G) <= D (D >= 3, D != 5) and mad(G) <= sqrt(2D) satisfies the stronger list-total bound chi''(G) <= ch''(G) <= D + 1 < D + 2 (and sqrt(2D) >= sqrt(26) = 5.0990 > 5 for D >= 13). Moreover, mad(G) < 5 implies 4-degeneracy, and Isobe, Zhou, and Nishizeki (Combinatorica 27 (2007), 167-182) prove chi''(G) = Delta(G) + 1 for 4-degenerate graphs whenever Delta(G) >= 19. For D = 7, the class {G : Delta(G) <= 7, mad(G) < 9/2} strictly contains {G : Delta(G) <= 7, mad(G) < 4} and is incomparable with the class of 3-degenerate graphs of maximum degree at most 7 (since 3-degenerate graphs with Delta(G) <= 7 can have mad(G) > 9/2). It contains graphs of arbitrary genus, arbitrarily many triangles and K_4 subgraphs, and copies of K_5 (since mad(K_5) = 4 < 9/2).

### Proof

Set m = min(5, (6D - 6) / (D + 1)). Note that 9/2 <= m <= 5 for all D >= 7. Suppose for contradiction that the theorem fails, and choose a counterexample G minimizing |V(G)| + |E(G)|. Deleting a vertex or an edge does not increase Delta or mad, so every proper subgraph of G admits a proper (D + 2)-total-coloring from a fixed palette C of size D + 2. For each vertex v, let n_3(v) and n_4(v) denote the numbers of neighbors of v of degree 3 and 4, respectively.

Lemma A (Edge-and-vertex reducibility). G contains no isolated vertex, and no edge uv with d(u) <= floor((D + 1) / 2) and d(u) + d(v) <= D + 2.

Proof of Lemma A. An isolated vertex can be deleted, colored arbitrarily, and restored. Suppose uv in E(G) satisfies the degree bounds. By minimality, G - uv has a proper (D + 2)-total-coloring c. Uncolor vertex u. The edge uv must avoid the colors on the d(u) - 1 other edges at u, the colors on the d(v) - 1 other edges at v, and the color c(v), for a total of at most d(u) + d(v) - 1 <= D + 1 < D + 2 forbidden colors. Assign uv an available color. Next, vertex u must avoid the colors of its d(u) incident edges and its d(u) neighbors, at most 2d(u) <= 2 floor((D + 1) / 2) <= D + 1 < D + 2 forbidden colors. Assign u an available color, contradicting the choice of G.

Since D >= 7, we have floor((D + 1) / 2) >= 4. Lemma A implies:
- Every vertex of G has degree at least 3.
- Every 3-vertex has all 3 neighbors of degree D.
- Every 4-vertex has all 4 neighbors of degree D - 1 or D.
- Every vertex of degree d with 5 <= d <= D - 2 has no neighbor of degree 3 or 4.

Lemma B (Light-neighborhood reducibility). In G:
1. Every (D - 1)-vertex v satisfies n_4(v) <= D - 2.
2. Every D-vertex v with n_3(v) >= 1 satisfies n_3(v) + n_4(v) <= D - 2.

Proof of Lemma B.
(1) Suppose d(v) = D - 1 and n_4(v) = D - 1. Write N_G(v) = {u_1, ..., u_{D-1}} with d(u_i) = 4 for each i. By minimality, G - vu_1 has a proper (D + 2)-total-coloring c. Uncolor v, all u_i, and all edges vu_i (1 <= i <= D - 1). For each i, the only colors forbidden for vu_i are the 3 colors on the other edges incident with u_i, so vu_i has at least (D + 2) - 3 = D - 1 available colors. Color vu_1, ..., vu_{D-1} greedily with pairwise distinct colors: when coloring vu_i, at most i - 1 <= D - 2 colors are used on earlier edges, leaving at least 1 color. Next, color v: it avoids only its D - 1 incident edge colors (since all u_i are uncolored), leaving at least 3 colors. Finally, color u_1, ..., u_{D-1} one by one: each u_i avoids its 4 incident edge colors and the colors of its at most 4 currently colored neighbors, leaving at least (D + 2) - 8 >= 1 color (since D >= 7). This gives a proper (D + 2)-total-coloring of G, a contradiction.

(2) Suppose d(v) = D, n_3(v) >= 1, and k = n_3(v) + n_4(v) >= D - 1. Let S = {u_1, ..., u_k} be the set of all 3- and 4-neighbors of v, ordered so that all n_4(v) vertices of degree 4 precede all n_3(v) vertices of degree 3. Thus d(u_k) = 3. By minimality, G - vu_k has a proper (D + 2)-total-coloring c. Uncolor v, all u_i in S, and all edges vu_i (u_i in S). Let F be the set of colors on the D - k edges joining v to N_G(v) \ S, so |F| <= D - k.

For each i in {1, ..., k}, the colors forbidden for edge vu_i are those in F together with the d(u_i) - 1 colors on the other edges incident with u_i (which kept their colors from c). Hence the list L(vu_i) of available colors satisfies:
- if d(u_i) = 4 (so 1 <= i <= n_4(v)): |L(vu_i)| >= (D + 2) - (D - k) - 3 = k - 1;
- if d(u_i) = 3 (so n_4(v) + 1 <= i <= k): |L(vu_i)| >= (D + 2) - (D - k) - 2 = k.

Color vu_1, ..., vu_k greedily in order with pairwise distinct colors:
- for 1 <= i <= n_4(v), since n_3(v) >= 1 we have i <= n_4(v) <= k - 1, so at most i - 1 <= k - 2 colors are used on earlier edges in S, leaving at least (k - 1) - (i - 1) = k - i >= 1 color;
- for n_4(v) + 1 <= i <= k, at most i - 1 <= k - 1 colors are used on earlier edges in S, leaving at least k - (i - 1) >= 1 color.

Next, color vertex v: it must avoid its D incident edge colors and the colors of its D - k neighbors in N_G(v) \ S (all vertices of S are currently uncolored). Since k >= D - 1, the number of forbidden colors at v is at most D + (D - k) = 2D - k <= D + 1 < D + 2, so at least 1 color is available for v.

Finally, color u_1, ..., u_k one by one. Regardless of adjacencies within S, each u_i has degree d(u_i) <= 4 and all its incident edges are colored, so it avoids at most 2d(u_i) <= 8 < 9 <= D + 2 colors. Thus each u_i receives an available color. This gives a proper (D + 2)-total-coloring of G, a contradiction.

Discharging. Assign each vertex v initial charge ch(v) = d(v). Apply two rules:
- R1: Every D-vertex sends t_3 = (m - 3) / 3 to each of its 3-neighbors.
- R2: Every (D - 1)-vertex and every D-vertex sends t_4 = (m - 4) / 4 to each of its 4-neighbors.

Since 9/2 <= m <= 5, we have t_3 > 0, t_4 > 0, and t_3 - t_4 = m / 12 > 0, so t_3 > t_4. Check the final charge ch*(v) of every vertex v:
- d(v) = 3: by Lemma A all 3 neighbors have degree D, so ch*(v) = 3 + 3 t_3 = m.
- d(v) = 4: by Lemma A all 4 neighbors have degree D - 1 or D, so ch*(v) = 4 + 4 t_4 = m.
- 5 <= d(v) <= D - 2: v sends and receives nothing, so ch*(v) = d(v) >= 5 >= m.
- d(v) = D - 1: v has no 3-neighbors and at most D - 2 neighbors of degree 4 by Lemma B(1), so ch*(v) >= (D - 1) - (D - 2)(m - 4) / 4 >= m, which is equivalent to m <= (8D - 12) / (D + 2). For D = 7 this is 44/9 > 9/2 = m; for D >= 8 this is at least 52/10 > 5 >= m.
- d(v) = D with n_3(v) = 0: v sends at most D t_4, so ch*(v) >= D - D(m - 4) / 4 >= m, which is equivalent to m <= 8D / (D + 4). For D >= 7, 8D / (D + 4) >= 56/11 > 5 >= m.
- d(v) = D with n_3(v) >= 1: by Lemma B(2), n_3(v) + n_4(v) <= D - 2. Using t_3 > t_4,
  ch*(v) = D - n_3(v) t_3 - n_4(v) t_4 >= D - (D - 2) t_3 = D - (D - 2)(m - 3) / 3 >= m,
  which is equivalent to m <= (6D - 6) / (D + 1), true by definition of m.

Every vertex ends with charge at least m, so 2|E(G)| = sum ch(v) = sum ch*(v) >= m |V(G)|, contradicting mad(G) < m. This completes the proof.

### Sharpness of the Discharging Step and Verification

For D = 7 (m = 9/2, t_3 = 1/2, t_4 = 1/8), the sole tight vertex type is a 7-vertex with n_3(v) = 5 and n_4(v) = 0 (final charge exactly 9/2). A graph formed by taking disjoint cycles of 7-vertices, attaching 5 degree-3 vertices to each 7-vertex, and grouping those degree-3 vertices so each has 3 neighbors among the 7-vertices achieves average degree 12N / ((8/3)N) = 9/2 exactly. Thus pushing D = 7 past mad(G) < 9/2 requires an additional reducibility lemma forbidding n_3(v) = 5 at a 7-vertex (or controlling how such 7-vertices can be adjacent).

Exact rational verification of all discharging inequalities for D = 7..25 and randomized adversarial checks of Lemma B(1) and B(2) (500/500 passed each) were executed via $RCT_SWARM_TMP/total-color/verify_theorem.py.

## 4. Open Next Steps

1. Prove or disprove the fixed-vertex-coloring extension lemma for H with d_H(a) <= 3 (a in A, proper 5-coloring phi on H[A]) and d_H(w) <= 4 (w in W): does H always admit a proper 5-edge-coloring avoiding phi(a) at each a in A? A positive answer immediately yields chi''(G) <= 9 for every 5-colorable K_5-free graph with Delta(G) <= 7.
2. Eliminate the K_5 component (w = 0, e = 0, weight 5/6) in Proposition 3.3 of arXiv:2612.22113v2 for r = 7, which would extend the 4-matching optimal maximal packing theorem to all 7-regular graphs.
3. For the discharging bound at D = 7, forbid a 7-vertex with 5 neighbors of degree 3 (in a minimal counterexample, we already observed that in every 9-total-coloring of G - vu_1, all 5 degree-3 neighbors u_i have their two other edges colored strictly by {c(w_1), c(w_2)}, where w_1, w_2 are the two remaining neighbors of v), which would push the mad threshold above 9/2 toward 44/9.
