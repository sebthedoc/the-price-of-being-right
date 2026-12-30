> Priority note (30 December 2026). Answered earlier by others: I-Wei Tseng, https://zenodo.org/records/25090395 (11 December 2026), proves Conjecture 1.1 when one side has maximum degree at most 2, and when it has maximum degree 3 and theta >= 9, which is the range proved here (we read the paper and did not check it). Our result (29 December 2026) came later. The extremal family here, a blow-up of C_8, is not in that paper.

# Adnan and Wang Conjecture 1.1: Proof for `min(Delta_A, Delta_B) <= 3`, `theta >= 9`

Source: Eshal Adnan and Runze Wang, "Strong edge coloring of bipartite graphs with restricted Ore-degree", `arXiv:2612.15484v1` (`math.CO`, 9 December 2026), Section 1, Conjecture 1.1, p. 2.

External dependency: Mingfang Huang, Gexin Yu, and Xiangqian Zhou, "The strong chromatic index of `(3, Delta)`-bipartite graphs", *Discrete Math.* 340(5):1143-1149, 2017 (`arXiv:1806.07017`), Theorem 1.5 (p. 2; cited as [15] in `arXiv:2612.15484v1`).

## 1. Exact statement

All graphs are finite and simple. Two distinct edges in `G` conflict if they are incident or if they are not incident but are joined by a third edge. In a strong edge coloring of `G`, two edges receive distinct colors whenever they conflict (equivalently, each color class is an induced matching). The strong chromatic index is denoted `chi'_s(G)`.

The Ore-degree is `theta(G) = max_{uv in E(G)} (d_G(u) + d_G(v))`, with `theta(G) = 0` when `G` is edgeless.

Conjecture 1.1 (`arXiv:2612.15484v1`, p. 2):
Every bipartite graph `G` satisfies `chi'_s(G) <= floor(theta(G)^2 / 4)`.

Prior bounds:
- `theta(G) <= 4`: Lemma 3.1 of `arXiv:2612.15484v1` (p. 7).
- `theta(G) = 5` (bound 6): Wu and Lin (2008).
- `theta(G) = 6` (bound 9): Nakprasit and Nakprasit (2015).
- `min(Delta_A, Delta_B) <= 2` (all `theta >= 0`) and `min(Delta_A, Delta_B) <= 3` for `theta in {7, 8}` (and all `theta` outside `{5, 9, 10, 11}`): Lucas Daniel Flowers, Palomar Registry `PALOMAR-2026-12-19-000048`, self-contained Lean 4 / Mathlib formalization without external graph-coloring assumptions.
- Fractional bound: `chi'_{s,f}(G) <= min(W_A(G), W_B(G)) <= floor(theta(G)^2 / 4)`, and asymptotic bound `chi'_s(G) <= min(W_A(G), W_B(G)) + 6 * theta^{7/4} * sqrt(log theta)` for sufficiently large `theta` (Theorem 1.2, p. 3).
- `S_{1,1,3}`-free bipartite graphs (including fork-free bipartite graphs): Theorem 1.3 (p. 3) and Lemma 3.2 (p. 7).

## 2. Partial theorem: `min(Delta_A, Delta_B) <= 3` for all `theta >= 9`

Proposition. Let `G` be a finite simple bipartite graph with bipartition `(A, B)`, Ore-degree `theta = theta(G)`, and `min(Delta_A(G), Delta_B(G)) <= 3`. If `theta >= 9`, then `chi'_s(G) <= floor(theta^2 / 4)`.

Combined with Lemma 3.1 (`theta <= 4`), Wu and Lin 2008 (`theta = 5`), Nakprasit and Nakprasit 2015 (`theta = 6`), and Flowers' `PALOMAR-2026-12-19-000048` (`theta in {7, 8}`), this completes Conjecture 1.1 for all finite simple bipartite graphs with `min(Delta_A, Delta_B) <= 3` across every Ore-degree `theta >= 0`.

Note on dependency: unlike Flowers' assumption-free Lean 4 proof for `theta in {7, 8}`, this argument invokes Huang, Yu, and Zhou (2017) Theorem 1.5, which states that every `(3, Delta)`-bipartite graph (where `3` and `Delta` are positive integers, `Delta_A(H) <= 3`, and `Delta_B(H) <= Delta`, with no minimum-degree, girth, connectivity, or exceptional-graph hypotheses) satisfies `chi'_s(H) <= 3 * Delta`.

Proof.
1. By symmetry, assume `Delta_A(G) <= 3`. Removing isolated vertices preserves bipartition, `Delta_A(G) <= 3`, `theta(G)` (since `theta >= 9` implies `E(G)` is nonempty), and `chi'_s(G)`.
2. Let `k = floor(theta^2 / 4)` and `t = floor(k / 3)`. Since `theta >= 9`, we have `k >= 20` and `t >= 6` (a positive integer). Define `B_big = {v in B : d_G(v) >= t + 1}` and let `H = G - B_big` be the induced subgraph on `V(G) \ B_big`.
3. Because `H` is an induced subgraph of `G`, any bridging edge in `G` between two edges of `H` has all endpoints in `V(H)` and therefore lies in `E(H)`. Thus two edges of `H` conflict in `G` if and only if they conflict in `H`. Any strong edge coloring of `H` is therefore a valid partial strong edge coloring of `G`.
4. Every `u in A` has `d_H(u) <= d_G(u) <= 3`, and every `v in B \ B_big` has `d_H(v) = d_G(v) <= t`. If `E(H)` is empty, `chi'_s(H) = 0 <= 3t <= k` trivially; otherwise Theorem 1.5 of Huang, Yu, and Zhou (2017) gives `chi'_s(H) <= 3t <= k`. Fix such a coloring using a palette of `k` colors.
5. For any edge `uv in E(G)` with `u in A`, `v in B`, `a = d_G(u)`, and `b = d_G(v)`, every edge `xy in E(G) \ {uv}` (`x in A, y in B`) conflicting with `uv` either shares an endpoint with `uv` or is joined to `uv` by a bridging edge in `G`. By bipartiteness, the bridging edge must be `uy` or `xv`. In all cases, either `y in N_G(u) \ {v}` or `x in N_G(v) \ {u}`. Each `y in N_G(u) \ {v}` satisfies `d_G(y) <= theta - a`, and each `x in N_G(v) \ {u}` satisfies `d_G(x) <= theta - b`. Summing gives at most

   `c(a, b, theta) = (a - 1)(theta - a) + (b - 1)(theta - b)`

   edges in all of `G` conflicting with `uv` (edges between `N_G(v) \ {u}` and `N_G(u) \ {v}` are overcounted conservatively).
6. Insert the edges in `E(G) \ E(H)` one by one in arbitrary order. Since `B` is an independent set, every such edge `uv` has `u in A` and `v in B_big`, so `t + 1 <= b <= theta - 1` (since `a >= 1`) and `1 <= a <= min(3, theta - b)`. Because `c(a, b, theta)` counts conflicts across all of `G`, it upper-bounds conflicts with both edges of `H` and previously inserted edges incident to `B_big`:
   - `theta = 9` (`k = 20, t = 6, t + 1 = 7`): `(a, b) = (1, 7)` gives `c = 12`; `(2, 7)` gives `c = 19`; `(1, 8)` gives `c = 7`. All satisfy `c <= 19 = k - 1`.
   - `theta = 10` (`k = 25, t = 8, t + 1 = 9`): only `(a, b) = (1, 9)` occurs, giving `c = 8 <= 24 = k - 1`.
   - `theta = 11` (`k = 30, t = 10, t + 1 = 11`): `B_big` is empty since `b <= 10`.
   - `theta >= 12`: `theta^2 / 4 >= 3 * theta` since `theta(theta - 12) >= 0`. Because `3 * theta` is an integer, `k = floor(theta^2 / 4) >= 3 * theta`, so `t = floor(k / 3) >= theta` and `t + 1 >= theta + 1 > theta - 1`, hence `B_big` is empty.

At every reinsertion step, at most `k - 1` colors are forbidden among `k` colors, so at least one valid color is available. This yields a strong `k`-edge-coloring of `G`. QED.

(For comparison, the same greedy reinsertion bound fails at `theta = 7` for `(a, b) = (2, 5)` with `c = 13 > 11`, and at `theta = 8` for `(a, b) = (2, 6)` with `c = 16 > 15`.)

## 3. Balanced `C_8` blow-up extremal family

In addition to `K_{floor(theta/2), ceil(theta/2)}` (eq. 1.1 of `arXiv:2612.15484v1`), balanced and near-balanced blow-ups of the 8-cycle `C_8` attain `chi'_s(G) = chi'_{s,f}(G) = floor(theta^2 / 4)` for every `theta >= 4`. Writing `theta = 4q + r` with `q >= 1` and `r in {0, 1, 2, 3}`, take vertex-cluster sizes `(n_0, ..., n_7)` around `C_8` with complete bipartite graphs between consecutive clusters:

- `r = 0`: `(q, q, q, q, q, q, q, q)`, `m = 8q^2`, `m/2 = 4q^2 = floor(theta^2 / 4)`.
- `r = 1`: `(q, q+1, q, q, q, q+1, q, q)`, `m = 8q^2 + 4q`, `m/2 = 4q^2 + 2q = floor(theta^2 / 4)`.
- `r = 2`: `(q+1, q+1, q, q, q+1, q+1, q, q)`, `m = 8q^2 + 8q + 2`, `m/2 = 4q^2 + 4q + 1 = floor(theta^2 / 4)`.
- `r = 3`: `(q+1, q+1, q, q+1, q+1, q+1, q, q+1)`, `m = 8q^2 + 12q + 4`, `m/2 = 4q^2 + 6q + 2 = floor(theta^2 / 4)`.

Every window of four consecutive clusters sums to `theta`, so `theta(G) = theta`. Each edge group `E_i` conflicts with `E_{i-2}, E_{i-1}, E_i, E_{i+1}, E_{i+2}`, so `alpha(L(G)^2) = 2` and `chi'_s(G) >= chi'_{s,f}(G) >= m/2 = floor(theta^2 / 4)`. Conversely, opposite edge groups `E_i` and `E_{i+4}` have equal size for `i in {0, 1, 2, 3}` and do not conflict, so pairing `(E_i, E_{i+4})` gives a strong edge coloring with `m/2` colors. For `theta >= 5`, at least one cluster has size at least 2, so the graph contains an induced `S_{1,1,3}`. Verified in Python for all `theta` in `4..49`.

## 4. Computational search summary

Over 130,000 bipartite graphs were tested with 0 counterexamples:
- Mixed generator + exact DSATUR backtracking (`ore_search.c`): 56,789 graphs across `theta in {6, 7, 8, 9, 10}` (all greedy failures either exact SAT or blown-up `C_8` instances colored by the explicit pairing).
- Deep search in the open regime `Delta_A, Delta_B >= 4, delta >= 2` (`theta7_deep.c`): 75,000 graphs across `theta in {7, 8}`, 0 min-conflicts failures.
- Degree-preserving 2-switch hill-climbing (`ore_anneal.c`): 215 restarts across `theta in {7, 8, 9}`, 198 greedy DSATUR failures, all k-colored by min-conflicts local search.
- Weighted blow-ups of small bipartite graphs via LP/MILP (`C_6, C_8, C_10, K_{3,3} - e, Q_3, C_8 + chord, C_6 + C_4`): 0 counterexamples.

## 5. What remains open

General Conjecture 1.1 remains open whenever `min(Delta_A(G), Delta_B(G)) >= 4` (which forces `theta >= 7`; for `theta = 7`, any minimal counterexample also satisfies `delta(G) >= 2` and contains an induced `S_{1,1,3}`).
