# Partial Progress on Percentile Distortion Gaps (arXiv:2612.20914v1)

Source: Fatih Erdem Kizilkaya, Yusuf Hakan Kalayci, David Kempe, and Evi Micha, "The Percentile Distortion of Asymmetric Maximal Lotteries and the Surprising Equivalence to the Caccetta-Haggkvist Conjecture", arXiv:2612.20914v1 (submitted 13 Dec 2026, cs.GT / cs.DM, 45 pp.), Section 8, p. 24.

Independent gate audit: `swarm6/gate/kizilkaya-dist/GATE.md` (verdict: `PASS`, 29 December 2026; ledger `V-11322`). No Lean 4 formalisation yet.

## Open questions (Section 8, p. 24)

1. General vs weighted tournament gap: resolve the gap between the general randomized lower bound `5 - 2 alpha` (Theorem 7) and the weighted tournament bound `3 + 2 / floor(1 / (1 - alpha))` (Theorem 8, matched conditionally by `ABC_alpha`-Maximal Lotteries under the Thomasse-Charbit conjecture).
2. Median distortion (`alpha = 1/2`) finite-`m` gap: Theorem 7 / Corollary 4 gives `4 - 3/m` for odd `m` and `4 - 4/m` for even `m`, while Corollary 3 gives `4 - 1/m` for `ABC_{1/2}`-Maximal Lotteries.

## Notation and conventions

For an election `E` with `n` voters, `m` candidates `V`, and `alpha in [1/2, 1)`, candidate `c` `alpha`-defeats `c'` if at least `q = floor(alpha * n + 1)` voters prefer `c` to `c'`. The resulting `alpha`-majority digraph `G = G_E^alpha = (V, E^alpha)` is simple and oriented (no self-loops). Candidate `i` covers `j` if `N^-(i)` is a strict subset of `N^-(j)`; `U(G)` denotes the uncovered set.

As in Theorem 1 of arXiv:2612.20914v1, degenerate zero-cost metrics where `min_c cost_d^alpha(c) = 0` follow the same scaling convention (implying `cost_d^alpha(a) = 0` for every lottery `a` supported on `U(G)`).

## Result A: Self-Bonus ABC game `V_self(G)`

In Appendix D.2 (Proof of Theorem 1), for any election `E`, any `alpha in [1/2, 1)`, and any lottery `a` supported on `U(G)`, the paper bounds `cost_d^alpha(i) <= 5` for `(j, i) in E^alpha` (Lemma 11) and `cost_d^alpha(i) <= 3` for `(j, i) not in E^alpha` (Lemma 10), including `i = j` (taking `cost_d^alpha(j) = 1` as the baseline).

Because `G_E^alpha` has no self-loops, `(j, j)` is never in `E^alpha`. Retaining `cost_d^alpha(j) = 1` for the optimal candidate `j` itself subtracts `2 * a_j` from the `3 * a_j` contribution when `j in U(G)` (and leaves the bound unchanged when `j not in U(G)`, since `a_j = 0`). This yields the sharper valid upper bound:

`dist_E^alpha(a) <= max_{j in V} [ 3 + 2 * sum_{(j, i) in E^alpha} a_i - 2 * a_j ]`.

Define the Self-Bonus ABC game value:

`V_self(G) = min_{a in Delta_{U(G)}} max_{j in V} [ 3 + 2 * sum_{(j, i) in E} a_i - 2 * a_j ]`.

Because `V_self(G)` is a linear program over the simplex `Delta_{U(G)}`, it defines a polynomial-time weighted tournament rule whose `alpha`-percentile distortion is unconditionally at most `V_self(G_E^alpha)` for all `n`, all `alpha in [1/2, 1)`, and all ties.

### Exact `m = 3` proof (closing `[3, 11/3]` to `3`)

Every oriented 3-vertex digraph `G` either:
1. has a source `s`, in which case playing `a = e_s` gives `(j, s) not in E` for all `j`, so `V_self(G) <= 3` by Lemma 10; or
2. is the directed 3-cycle `C_3`, in which case playing the uniform lottery `a = (1/3, 1/3, 1/3)` gives `3 + 2 * (1/3) - 2 * (1/3) = 3` (equivalently `(1 + 3 + 5)/3 = 3`) for every `j`.

Therefore the upper bound `3` holds unconditionally for every `n`, and matching the lower bound of `3` from Theorem 7 (attained in the worst-case sense over `n`, such as `n` divisible by `3`), the `m = 3` median distortion is exactly `3`. This closes the `m = 3` gap `[3, 11/3]`.

### Exhaustive finite-`m` LP bounds

Independent exhaustive linear programming verification over labeled oriented digraphs (allowing ties) gives:
- `m = 3` (all 27 labeled oriented digraphs): `max V_ABC = 11/3`, `max V_self = 3`.
- `m = 4` (all 729 labeled oriented digraphs): `max V_ABC = 11/3`, `max V_self = 10/3` (paper UB `15/4 = 3.75`). Exact rational check on the argmax digraph `[(0, 2), (1, 3), (2, 1), (2, 3), (3, 0)]` with `U = {0, 1, 2}` and `a = (1/6, 1/2, 1/3, 0)` yields `(10/3, 2, 10/3, 10/3)` for `j = 0, 1, 2, 3`.
- `m = 5` (all 1,024 labeled tournaments): `max V_ABC = 19/5 = 3.8`, `max V_self = 7/2 = 3.5` (median LB `4 - 3/5 = 3.4`).
- `m = 5` with ties (all 59,049 labeled oriented digraphs, verified during the gate audit): `42,881` have a source (`V_self = 3`), and all `16,168` no-source digraphs satisfy `V_self <= 7/2`, with `max V_self = 7/2`.

## Result B: `Clone(T_k)`, `Clone(C_s)`, and dual bound

Let `T_k` be a regular tournament on odd `k` vertices, and let `Clone(T_k)` (`m = 2k`) be formed by adding one clone `x_y` for each `y in T_k` with `(y, x_y) in E` and identical arcs to all other vertices. Then `N^-(y)` is a strict subset of `N^-(x_y)`, so `U(Clone(T_k)) = T_k`. For any lottery `a` supported on `T_k`:

`sum_{y in T_k} V_self(a, x_y) = 3k + 2 * sum_{i in T_k} deg_{T_k}^-(i) * a_i = 3k + 2 * ((k - 1)/2) * 1 = 4k - 1`,

so `V_self(Clone(T_k)) >= 4 - 1/k = 4 - 2/m`. Exact LP verification confirms `U = T_k` and equality `V_self(Clone(T_k)) = V_ABC(Clone(T_k)) = 4 - 2/m` for `k = 3, 5, 7, 9, 11` (values `11/3, 19/5, 27/7, 35/9, 43/11`).

Similarly, `Clone(C_s)` (`m = 2s`) has girth `s` and satisfies `V_self = V_ABC = 3 + 2/s` exactly for `s = 3, 4, 5, 6` (values `11/3, 7/2, 17/5, 10/3`).

Dual bound when Bob's minimax strategy `b` is supported on `U(G)` (for example, any regular tournament): since `G` is oriented, `2 * sum_{(j, i) in E} b_j b_i <= 1 - sum_k b_k^2`, so playing `a = b` gives

`V_self(G) <= 3 + (1 - sum_k b_k^2) - 2 * sum_k b_k^2 = 4 - 3 * sum_k b_k^2 <= 4 - 3/m`

by Cauchy-Schwarz.

## Result C: Separating general rules from Theorem 8 on `E_{3^t}`

For any `alpha in [1/2, 2/3)` and `n = 3`, we have `q = floor(3 * alpha + 1) = 2` (with no boundary failure: at `alpha = 1/2`, `floor(2.5) = 2`; as `alpha -> 2/3^-`, `floor(3 - eps) = 2`). Theorem 8 uses the recursive cyclic election `E_{3^t}` (`m = 3^t` candidates) to force distortion `4 - 3 / 3^t -> 4` on every weighted tournament rule.

Because the relabelings in Theorem 8 alter the underlying ranking profile, a general randomized voting rule can inspect the rankings directly. Define the 6-candidate lottery `p_6` on `E_{3^t}` placing weight `1/6` on each of the six distinct candidates (for all `t >= 2`):

`{ 0^t, 02^{t-1}, 1^t, 10^{t-1}, 2^t, 21^{t-1} }`,

which are the `v_b`-top and `v_{b-1}`-top candidates in each block `b in {0, 1, 2}`.

Since `G_{E_{3^t}}^alpha` is a vertex-transitive tournament, every candidate is uncovered and Lemma 11 (cost `<= 5`) applies to every candidate. For any metric `d` consistent with `E_{3^t}` having optimal candidate `c*` (wlog in block `0*`) at `cost_d^alpha(c*) = 1` (with zero-cost degenerate metrics handled by the same Theorem 1 convention):

1. `Q = {v0, v2}`: `0^t` and `02^{t-1}` cost `<= 3` (by Lemma 10, including if `0^t = c*` where cost is `1 <= 3`); block `2*` costs `<= 3`; block `1*` costs `<= 5`. Weighted sum `<= (1/3)*3 + (1/3)*3 + (1/3)*5 = 11/3`.
2. `Q = {v0, v1}`: `0^t` costs `<= 3`; `02^{t-1}` costs `<= 5`; blocks `1*` and `2*` cost `<= 3` (since `v1` orders `1 > 2 > 0`). Weighted sum `<= (1/6)*3 + (1/6)*5 + (2/3)*3 = 10/3`.
3. `Q = {v1, v2}`: `02^{t-1}` costs `<= 3`; `0^t` costs `<= 5`; block `1*` costs `<= 3`; block `2*` costs `<= 1` (both `v1` and `v2` rank `2*` ahead of `0*`). Weighted sum `<= (1/6)*3 + (1/6)*5 + (1/3)*3 + (1/3)*1 = 8/3`.

Therefore `dist_{E_{3^t}}^alpha(p_6) <= 11/3` for all `t >= 2` and all `alpha in [1/2, 2/3)`, strictly below both `5 - 2*(3/5) = 3.8` and the weighted-tournament limit `4 - 3/3^t -> 4`.

For `t = 2` (`E_9`, Fig. 4 of arXiv:2612.20914v1), exact MILP verification over all 27 voter-candidate distances and all `Q` of size 2 for each symmetry representative `c* in {00, 01, 02}` yields exact maximum distortion `10/3` (attained at `Q = {v0, v2}` with `min_c cost_d(c) = 1`), strictly below Theorem 8's lower bound `11/3` on `E_9`.

## Result D: Theorem 7 cyclic metric tightness

For the cyclic `n = m` election in Theorem 7, candidate `c_m` `alpha`-defeats `t = m - floor(alpha * m + 1)` candidates and does not `alpha`-defeat the remaining `m - t - 1`. The Fig. 3 metric achieves cost `1` on `c_m`, cost `5` on all `t` `alpha`-defeated candidates, and cost `3` on all `m - t - 1` remaining candidates, verified for `m = 3, 4, 5, 6, 7` and `alpha in {1/2, 3/5, 2/3, 3/4}`. Thus tightening Theorem 7 requires a different election family rather than a different metric on the cyclic profile.

## What remains open

1. Whether `V_self(G) <= 4 - 2/m` holds for all `m`-vertex oriented digraphs (or tournaments).
2. The asymptotic gap `[5 - 2 alpha, 3 + 2 / floor(1 / (1 - alpha))]` between general randomized rules and weighted tournament rules.
3. The median (`alpha = 1/2`) finite-`m` gap `[4 - 4/m, 4 - 1/m]` (even `m`) and `[4 - 3/m, 4 - 1/m]` (odd `m`) for `m >= 6`.
4. Lean 4 formalisation of Result A (`m = 3` exact theorem) and Result C (`p_6` bound on `E_{3^t}`).
