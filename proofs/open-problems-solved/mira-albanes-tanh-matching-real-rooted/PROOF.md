> Priority note (30 December 2026). Answered earlier by others: The full Conjecture 6.6 has an earlier Lean proof in an unmerged pull request, https://github.com/the-omega-institute/trureturing/pull/46298 (opened 21 December 2026; still open on 30 December), and a public repository, https://github.com/mihai14feb/mira-albanes-remark-6-7, also states a Lean proof of it (added 24 December 2026). We compiled neither. Our partial families (29 December 2026) came later.

# Investigation of Mira-Albanes Conjecture 6.6 (arXiv:2612.29742v1)

Date: 29 December 2026
Target: `mira-albanes-tanh-matching-real-rooted` (rank 2 in `swarm6/scout-helium/TARGETS9.md`)
Source: Jhon Jader Mira-Albanes, "On matching polynomials and matching matrices of graphs", arXiv:2612.29742v1 (submitted 17 Dec 2026, `math.CO`), Section 6, Conjecture 6.6, p. 24.

## Outcome

When this was written this run knew of no proof of the full Conjecture 6.6 (see the priority note above). It found no counterexample across extensive exact and numerical testing (over 10,900 graphs on 4 to 12 vertices, plus weighted and multivariate real-stability tests) and produced:
1. Rigorous proofs of Conjecture 6.6 for three infinite families: all graphs in which every even cycle has a private edge lying in no other cycle (including all unicyclic graphs and all cacti), all complete graphs `K_n`, and all complete bipartite graphs `K_{a,b}`.
2. A concrete answer to the multivariate version of Remark 6.7 on `C_4` (no real skew-symmetric matrix with uniform edge magnitudes reproduces the multivariate polynomial, while a unit-modulus Hermitian matrix does).
3. Evidence for a stronger multivariate real-stability conjecture that implies Conjecture 6.6.

## Verbatim definitions and status check

From `arXiv:2612.29742v1` (pp. 20-24):
- For a finite simple graph `G` on `n` vertices and a vertex labelling `lambda`, `A(G, lambda, w) = w_1 I + s B` where `s^2 = w_2` and `B = B(G, lambda)` is the skew-adjacency matrix of the acyclic orientation induced by `lambda`.
- The averaged polynomial is `A_bar(G; w) = (1/n!) sum_lambda det A(G, lambda, w)`.
- Theorem 6.3 (p. 22): `A_bar(G; w) = F_cyc(G; w_1, w_2, z^*)`, where `z_k^* = 0` for odd `k` and `z_k^* = 2 t_{k-1} w_2^{k/2}` for even `k`, with `tanh x = sum_{N odd} t_N x^N = x - (1/3) x^3 + (2/15) x^5 - (17/315) x^7 + ...`.
- Setting `w_1 = x` and `w_2 = -1`, using `t_{2m-1} = (-1)^{m-1} T_{2m-1} / (2m-1)!` where `T_{2m-1} > 0` are the tangent numbers, every even-cycle weight is strictly negative:
  `z_{2m}^*(-1) = -2 T_{2m-1} / (2m-1)!`
  giving `z_4^*(-1) = -2/3`, `z_6^*(-1) = -4/15`, `z_8^*(-1) = -34/315`, `z_{10}^*(-1) = -124/2835`, `z_{12}^*(-1) = -2764/155925`.
- Conjecture 6.6 (p. 24): "For every graph G, the polynomial Ā(G; x, −1) has only real roots."
- Remark 6.7 (p. 24) asks whether `A_bar(G; w) = det(w_1 I_n + s X)` for some real skew-symmetric matrix `X = X(G)` supported on the edges of `G`.
- Known cases in the paper: verified for all connected graphs with at most 7 vertices (and all graphs with no even cycles, since `A_bar = M` by Corollary 6.5).
- Status check (29 December 2026): web search for `"2612.29742"` with `solved`, `proved`, `counterexample`, `zenodo`, `palomar`, `github` returned only the original arXiv preprint `arXiv:2612.29742v1`. No follow-up, proof, or counterexample was found.

## Proofs of three infinite families

### 1. Graphs whose even cycles each have a private edge (including unicyclic graphs and cacti)

Suppose `G` is a graph in which every even cycle `Z` contains an edge `e_Z` that belongs to no other cycle of `G` (this includes every unicyclic graph, every cactus, and every graph whose blocks containing even cycles are single even cycles). Fix any vertex labelling `lambda` of `G`. Define a Hermitian matrix `H` indexed by `V(G)` as follows: for each edge `uv` oriented `u -> v` by `lambda`,
- if `uv = e_Z` for some even cycle `Z` of length `2m`, set `H_{uv} = i exp(i theta_Z)` and `H_{vu} = -i exp(-i theta_Z)`, where `theta_Z in (0, pi)` is chosen so that `cos(theta_Z) = (-1)^{m + invo_lambda(Z)} T_{2m-1} / (2m-1)!`;
- otherwise, set `H_{uv} = i` and `H_{vu} = -i`.

Since `tan(x) = sum_{m >= 1} (T_{2m-1} / (2m-1)!) x^{2m-1}` has positive coefficients, evaluating at `x = 1` gives `0 < T_{2m-1} / (2m-1)! < tan(1) - 1 < 0.56 < 1` for all `m >= 2`, so `theta_Z` always exists.

In the cycle-cover expansion of `det(x I_n - H)`:
- every matching edge `uv` contributes `-H_{uv} H_{vu} = -|H_{uv}|^2 = -1`, independent of `theta_Z`;
- every even cycle `Z` of length `2m` contains its unique phased edge `e_Z` and contributes `2 (-1)^{m - 1 + invo_lambda(Z)} cos(theta_Z) = -2 T_{2m-1} / (2m-1)! = z_{2m}^*(-1)`;
- every odd cycle `C` of length `k` contains no phased edge, so its two orientations contribute `(-1)^{invo_lambda(C)} (i^k + (-i)^k) = 0`.

Therefore `A_bar(G; x, -1) = det(x I_n - H)`. Since `H` is Hermitian, all roots are real.

This identity was verified numerically against exact rational `A_bar(G; x, -1)` on `C_4`, `C_6`, `C_4` with a pendant vertex, `C_4` joined at a vertex to `C_3`, `C_4` joined at a vertex to `C_4`, and `C_4` joined at a vertex to `C_6` (maximum coefficient error `<= 2.6e-14`).

### 2. Complete graphs `K_n`

In `K_n`, every `k`-subset of vertices supports `(k-1)!/2` undirected `k`-cycles. Multiplying by `z_k^*(-1) = -2 T_{k-1} / (k-1)!` gives `-T_{k-1}` per even `k`-subset. Hence the exponential generating function is
`sum_{n >= 0} A_bar(K_n; x, -1) t^n / n! = exp(x t - sum_{m >= 1} T_{2m-1} t^{2m} / (2m)!) = e^{xt} cos(t)`.

Therefore `A_bar(K_n; x, -1) = ((x + i)^n + (x - i)^n) / 2 = Re((x + i)^n)`. Its `n` roots are `x = cot((2j - 1) pi / (2n))` for `j = 1, ..., n`, all real.

This closed form matches the direct exact cycle-matching computation for `n = 1..8`. (It also reflects the fact that all labellings of `K_n` induce isomorphic tournament orientations, so the average equals the determinant for any single labelling.)

### 3. Complete bipartite graphs `K_{a,b}`

In `K_{a,b}`, an even cycle of length `2m` uses `m` vertices from each part, and each pair of `m`-subsets supports `m! (m-1)! / 2` undirected `2m`-cycles. Multiplying by `z_{2m}^*(-1) = -2 T_{2m-1} / (2m-1)!` gives `-2 T_{2m-1} (m!)^2 / (2m)!`. Hence the bivariate EGF is
`sum_{a,b >= 0} A_bar(K_{a,b}; x, -1) (u^a / a!) (v^b / b!) = e^{x(u+v)} exp(2 ln cos(sqrt(uv))) = e^{x(u+v)} cos^2(sqrt(uv))`.

Writing `cos^2(sqrt(w)) = sum_{k >= 0} f_k w^k` with `f_0 = 1` and `f_k = (-1)^k 2^{2k-1} / (2k)!` for `k >= 1`, for `a <= b` we obtain
`A_bar(K_{a,b}; x, -1) = x^{b-a} sum_{k=0}^a gamma_k (-1)^k binom(a, k) binom(b, k) k! x^{2(a-k)}`,
where `gamma_k = (-1)^k k! f_k`. The generating function of `(gamma_k)` is
`sum_{k >= 0} gamma_k z^k / k! = cosh^2(sqrt(z)) = prod_{j >= 1} (1 + 4z / ((2j - 1)^2 pi^2))^2`,
which belongs to the Laguerre-Polya class `LP^+`. By the Polya-Schur theorem, `(gamma_k)_{k >= 0}` is a multiplier sequence of the first kind.

The matching polynomial `M(K_{a,b}; x, -1) = x^{b-a} p(x^2)` has `p(y) = sum_{k=0}^a (-1)^k binom(a, k) binom(b, k) k! y^{a-k} = (-1)^a a! L_a^{(b-a)}(y)`, whose roots are all real and strictly positive. Reversing coefficients gives `p_tilde(t) = t^a p(1/t) = sum_{k=0}^a (-1)^k binom(a, k) binom(b, k) k! t^k`, which also has only positive real roots. Applying the multiplier sequence `(gamma_k)` yields `q_tilde(t) = sum_{k=0}^a gamma_k (-1)^k binom(a, k) binom(b, k) k! t^k`, whose roots are real and positive (all signs alternate). Reversing back gives `q(y) = y^a q_tilde(1/y)` with only positive real roots, so `A_bar(K_{a,b}; x, -1) = x^{b-a} q(x^2)` is real-rooted for all `a, b >= 0`.

This formula matches exact rational `A_bar(K_{a,b}; x, -1)` for all `1 <= a <= b` with `a + b <= 9`, and numerical roots were checked for all `2 <= a <= b <= 18` with zero failures.

## Computational search for counterexamples

All scripts were run in `$RCT_SWARM_TMP/mira-albanes`:
- Named graphs (`search.py`): `K_4..K_10`, `K_{a,b}` (`a + b <= 10`), `C_4..C_11`, `W_4..W_10`, `Prism_3..Prism_5`, Petersen graph, `Q_3`, and theta graphs `Theta(a,b,c)` up to 10 vertices (58 graphs total): 0 candidates.
- Random connected graphs (`search2.py`): 7,583 general random graphs (`n = 8` to `11`, `p in [0.25, 0.92]`) and 3,273 random bipartite graphs (`(4,4)`, `(4,5)`, `(5,5)`, `(5,6)`, `p in [0.35, 0.92]`), 10,856 total: 0 counterexamples (`max_im <= 2.7e-8`, `min_re >= 0` in the `y = x^2` substitution).
- Structured families (`structured.py`): grids `P_a x P_b` (`n <= 12`), cylinders `C_a x P_b` (`n <= 12`), books `K_2 v E_m`, split graphs `K_a v E_b`, complete tripartite graphs `K_{a,b,c}`, joins `C_4 v K_m`, `C_4 v E_m`, `C_4 v C_4`, `C_5 v C_5`, `C_4 v C_6`, `K_{m,m} - k K_2` (`m = 4, 5, 6`), `K_n - k K_2` (`n = 8..11`), `K_n - C_k` (`n = 8..10`), generalized Petersen graphs `GP(5,1), GP(5,2), GP(6,1), GP(6,2)`, Mobius ladders `M_8, M_10, M_12`, and pairs of `K_{2,m}` joined by an edge: 0 counterexamples.

## Remarks on Remark 6.7 and multivariate real stability

On `C_4`, a real skew-symmetric matrix `X` with opposite edge weights `a_1 = a_3 = sqrt(1 + 1/sqrt(3))` and `a_2 = a_4 = sqrt(1 - 1/sqrt(3))` satisfies `det(w_1 I + s X) = w_1^4 + 4 w_1^2 w_2 + (4/3) w_2^2 = A_bar(C_4; w)`. However, no real skew-symmetric matrix matches the multivariate vertex-weighted polynomial `A_bar(C_4; x_1, x_2, x_3, x_4, w_2)`, because matching the `x_i x_j` terms forces `a_1^2 = a_2^2 = a_3^2 = a_4^2 = 1`, which gives constant term `(a_1 a_3 +- a_2 a_4)^2 in {0, 4}`, not `4/3`.

More surprisingly, the multivariate weighted average
`P_G(x_1, ..., x_n; a) = (1/n!) sum_lambda det(diag(x_1, ..., x_n) + i B_lambda(a))`
behaves like a real-stable polynomial in `(x_1, ..., x_n)` for every real edge-weight vector `a in R^E`:
- Weighted univariate tests (`test_stability.py`): 3,700 trials with positive edge weights spanning four orders of magnitude (`10^{-2}` to `10^2`) on `C_4`, `K_4`, `K_{2,3}`, `K_{3,3}`, `K_6`, `Prism_3`, `W_5`, `Theta(2,2,4)`: 0 failures.
- Exact permutation-averaged line restrictions `t -> P_G(t 1 + d; a)` with random real `a, d` (`test_multivar.py`): 600 trials on `C_4`, `K_4`, `K_{2,3}`, `C_4 + pendant`: 0 failures.
- DP line restrictions with random real `a, d` (`test_multivar_dp.py`): 2,700 trials on `K_5`, `K_{3,3}`, `K_6`, `Prism_3`, `W_6`, `Q_3`: 0 failures.
- Branden's multiaffine stability criterion `Delta_{ij} P = P_i P_j - P P_{ij} >= 0` (`test_branden.py`, `test_adversarial.py`):
  - For `C_4`, exact algebra shows both adjacent and non-adjacent `Delta_{ij} P` are explicit sums of squares for all real `x` and `a`:
    `Delta_{12} P = (a_1(x_3 x_4 - a_3^2) + (1/3) a_2 a_3 a_4)^2 + (8/9) a_2^2 a_3^2 a_4^2 >= 0`,
    `Delta_{13} P = (a_1 a_2 x_4 + (1/3) a_3 a_4 x_2)^2 + (8/9) a_3^2 a_4^2 x_2^2 >= 0`.
  - For `K_4`, `K_5`, `K_{2,3}`, `K_{3,3}`, random sampling and L-BFGS-B adversarial minimization over `(a, x)` found no negative value of `Delta_{ij} P` (worst values `2.4e-13`, `3.5e-12`, `1.9e-14`, `1.1e-11`), whereas scaling the even-cycle weights `z_k^*(-1)` up by a factor of `2.0` (or `3.1` on `C_4`) immediately produces negative `Delta_{ij} P`.

## Open next steps

1. Prove or disprove whether `P_G(x_1, ..., x_n; a)` is real stable in `(x_1, ..., x_n)` for all graphs `G` and all real edge weights `a`. A positive proof (via Branden's characterization or a determinantal / hyperbolic-polynomial representation) would settle Conjecture 6.6 completely.
2. As an intermediate step, check whether a unit-modulus Hermitian matrix `H` with `A_bar(G; x, -1) = det(x I - H)` exists for theta graphs such as `Theta(2,2,2) = K_{2,3}` and `Theta(2,2,4)`, where even cycles share edges.
3. For a formal Lean 4 target, the three proved families above (`K_n`, `K_{a,b}`, and private-edge-even-cycle graphs / unicyclic graphs) are self-contained and straightforward to formalize.
