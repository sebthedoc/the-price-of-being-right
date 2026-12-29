# Sharpened Dimension-Dependent Exponent for OMWU (Partial Result)

Problem 273 in *The Price of Being Right* (Edition v53.209, status: `part`, `cs.GT`, Sig 4/5).

Source: Zhen Zou, "Dimension-Dependent Best-Iterate Convergence of Optimistic Multiplicative Weights", arXiv:2612.26146v2 (cs.GT, submitted 16 Dec 2026, updated 17 Dec 2026), Section 6, p. 13 (`sections/sec_blocks_upper.tex`).

## 1. Original open question (verbatim)

From Section 6 ("Open Questions", p. 13, `sections/sec_blocks_upper.tex`) of arXiv:2612.26146v2:

> Open Questions. What are the optimal exponents? For three actions we know only that 1/28 <= p_3^{all} <= p_3^{int} <= 1/3. Neither equality of the two exponents nor optimality of 1/3 is established. For d >= 4, the asymptotic gap between 2^{-O(d^2 log d)} and 2^{-Omega(d)} remains open. The coordinate obstruction in Proposition 1 limits a proof technique and does not determine the dependence on d.

Known bounds established in arXiv:2612.26146v2 (for fixed `0 < eta <= 1/320`, repeated uniform initialization `p_{-1} = p_0 = (1/d) 1`, `q_{-1} = q_0 = (1/d) 1`, `A in [-1, 1]^{d x d}`):

- `d = 2`: `p_2^{all} = p_2^{int} = 1/2` (Lazarsfeld et al. 2026 and Lemma G.1).
- `d = 3`: `1/28 <= p_3^{all} <= p_3^{int} <= 1/3` (Theorem 1 for `eta <= 1/320`, Theorem 4 for `eta <= 1/4`).
- `d >= 4`: `2^{-O(d^2 log d)} <= p_d^{all} <= p_d^{int} <= 2^{-Omega(d)}` for `0 < eta <= 1/2048` (Theorem 2 and Theorem 3, where `K = 2 ceil(8 D^2 log_2(2D))`, `D = m + n`, giving exponent `20^{-K}`).

Note: for `d x d` games (`D = 2d`), Zou's Theorem 3 gives `K log_2(20) = 2 ceil(32 d^2 log_2(4d)) log_2(20) = (32 log_2(400) + o(1)) d^2 log_2 d`, with `32 log_2(400) = 276.603398...`.

An arXiv API check on 29 December 2026 confirmed that arXiv:2612.26146v2 (updated 2026-12-17T11:31:35Z) remains the latest version. Web searches returned no proof, counterexample, or competing resolution.

## 2. Theorem A: sharpened general-dimension lower bound on the convergence exponent

We sharpen the explicit exponent in Theorem 3 (`thm:upper`, Appendix C, `sections/app_upper.tex`) without changing the clean-scale mechanism or prefactor order `(D/eta)^{O(1)}`.

Theorem A (Refined fixed-dimension polynomial rate). Let `m, n >= 1`, `D = m + n`, and `s = mn + 1`. Let `H_0 = max(2(D+1)(D!)^2, D^4 D! D^{6D})`. Define `k(m, n)` to be the least positive integer `k` satisfying

    binom(k(2D+1) + s, s) * (2 + k + k log_2(H_0)) < 2^k.

Then for every `A in [-1, 1]^{m x n}`, every fixed `0 < eta <= 1/4`, and every integer `T >= 1`, OMWU from repeated uniform initialization satisfies

    min_{1 <= t <= T} G(p_t, q_t) <= (D/eta)^{O(1)} T^{-3 * 57^{-k(m,n)}}.

In particular, for `d x d` games (`D = 2d`, `s = d^2 + 1`), `p_d^{all} >= 3 * 57^{-k(d,d)} = 2^{-(log_2(57) + o(1)) d^2 log_2 d}` where `log_2(57) = 5.832890...`, improving the asymptotic constant in front of `d^2 log_2 d` from Zou's `32 log_2(400) = 276.603398...` by a factor of `47.4x`. (For `beta = 2 + eps` with fixed `eps > 0`, rounding `R_{i+1} = 2 ceil(L_i^{2+eps}/2)` to an even integer and choosing `R_0 >= C_eps D` large enough that `rho_0^{eps/(2+eps)} < 1/4`, the constant drops further to `log_2(19(2+eps))`, approaching `log_2(38) = 5.247928...` as `eps -> 0^+`; the `eps`-dependent threshold is absorbed into the prefactor.)

## 3. Proof of Theorem A

Three independent tightenings of Appendix C (`sections/app_upper.tex`, which contains Lemmas C.1 `lem:app-outside`, C.2 `lem:app-centered`, C.3 `lem:app-sbp`, C.4 `lem:app-comp`, C.5 `lem:app-step`, C.6 `lem:app-clean`, C.7 `lem:app-lp`, C.8 `lem:app-sv`, and C.9 `lem:app-pigeonhole`) combine directly.

Step 1: Shortening the clean-scale length from `L = R^{20}` to `L = R^{19}`.
In Lemma C.6 (`lem:app-clean`), taking `N = R^{16}` and `L = R^{19}` (with `M <= C_1 R^3` and `R >= max(10D, C_1 + 2) >= 20`):

- Range check: `M <= C_1 R^3 <= R^4 <= R^{16} = N <= R^{19} = L`.
- Term 1: `M R <= C_1 R^4 <= R^5 <= R^{14} = N / R^2` (strict slack).
- Term 2: `N^2 R / L = R^{32} * R / R^{19} = R^{14} = N / R^2` (exact).
- Term 3: `R^2 N^{3/4} = R^2 * R^{12} = R^{14} = N / R^2` (exact).
- Final average over `N/2 < t <= N`: `CM/N <= C R^{-12} <= C/R`, `8DR/N = 8 D R^{-15} <= C/R`, and `2 sqrt((2/N) * CN/R^2) = 2 sqrt(2C)/R <= C/R`.

All preceding lemmas (C.1 `lem:app-outside`, C.2 `lem:app-centered`, C.3 `lem:app-sbp`, C.4 `lem:app-comp`, and C.5 `lem:app-step`) hold verbatim for `L = R^{19}`: C.1 through C.4 are independent of the exponent of `L`, and in C.5 `log n_t <= log(R^4 + R^{19}) <= log(2 R^{19}) <= C R` holds with strict slack.

Step 2: Replacing the skipped-scale schedule with an alternating schedule.
Zou sets `R_{j+1} = R_j^{20}` for `0 <= j < 2k` and discards all odd-indexed scales to obtain `rho_{i+1} <= rho_i^3`, paying a growth factor of `20^2 = 400` per certificate. Instead, for an even integer `R_0 >= max(10D, C_1 + 2)`, define inductively

    L_i = R_i^{19},   R_{i+1} = L_i^3 = R_i^{57}   (0 <= i < k).

Every `R_i` and `L_i` is an even integer and strictly increasing. Suppose all `k` intervals `[R_i, L_i]` (`0 <= i < k`) are bad. Both Lemma C.7 (`lem:app-lp`, requiring only `0 < 1/L < 1/R` and `R >= 1`) and Lemma C.8 (`lem:app-sv`, requiring only `0 < 1/L < 1/R`) apply verbatim at every scale `[R_i, L_i]`, yielding certificates `f_i = p_i / q_i` defined at `(A, C_0)` (so `q_i(A, C_0) != 0`) with `rho_i = |f_i(A, C_0)| in [1/(D L_i), D/R_i]` (`0 <= i < k`).

We have `rho_0 <= D/R_0 <= 1/10 < 1/4`, and for every `0 <= i < k - 1`,

    rho_{i+1} <= D / R_{i+1} = D / L_i^3 = (D^{7/2} / L_i^{1/2}) * (1/(D L_i))^{5/2} <= rho_i^{5/2},

since `L_i^{1/2} >= (10D)^{19/2} > D^{7/2}` for all `D >= 1`. For any distinct subsets `I, J` of `{0, ..., k - 1}`, let `j = max(I Delta J)` and assume without loss of generality that `j in I \ J`. Since all `rho_i < 1`, the ratio `prod_{i in I} rho_i / prod_{i in J} rho_i` is at most `rho_j / prod_{i < j} rho_i`.

- If `j = 0`, the ratio is at most `rho_0 <= 1/10 < 1/4`.
- If `j >= 1`, backward iteration gives `rho_i >= rho_j^{(2/5)^{j-i}}`, so

    prod_{i < j} rho_i >= rho_j^{sum_{r=1}^j (2/5)^r} > rho_j^{2/3}

(using `sum_{r=1}^{infty} (2/5)^r = 2/3` and `rho_j < 1`). Therefore

    prod_{i in I} rho_i / prod_{i in J} rho_i <= rho_j^{1/3} <= rho_0^{5/6} <= (1/10)^{5/6} = 0.14678... < 1/4.

Step 3: Exact variable count, degree/norm bounds, and binomial monomial count.
In Appendix C (`sections/app_upper.tex`, line 163), the formal variables are the `mn` entries of `A` plus `C_0` (`eta` is absorbed into `C_0`), so `s = mn + 1` (`d^2 + 1` for `d x d`, rather than the relaxed `<= D^2`). Inspection of `F`, the LP constraints in Lemma C.7 (`lem:app-lp`), and the minor matrices `Delta H_S` in Lemma C.8 (`lem:app-sv`) confirms there are zero hidden auxiliary, slack, game-matrix, or bias variables.

By Lemmas C.7 and C.8, both numerator and denominator of every certificate have total degree at most `max(2D + 1, D) = 2D + 1` and integer coefficient `l_1`-norm at most `H_0 = max(2(D+1)(D!)^2, D^4 D! D^{6D})`. Each formal polynomial `P_I = prod_{i in I} p_i prod_{i not in I} q_i` has total degree at most `k(2D+1)`, spanning at most `N_1 = binom(k(2D+1) + s, s)` monomials (by stars and bars), with coefficient `l_1`-norm at most `H_0^k`.

There are `2^{N_0}` subfamilies of `2^{[k]}` (`N_0 = 2^k`), and their sums lie in `[-N_0 H_0^k, N_0 H_0^k]^{N_1}`, containing `(2 N_0 H_0^k + 1)^{N_1}` distinct integer coefficient vectors. Since `2 N_0 H_0^k >= 4`, we have `2 N_0 H_0^k + 1 <= 4 N_0 H_0^k = 2^{2+k} H_0^k`, so `log_2(2 N_0 H_0^k + 1) <= 2 + k + k log_2(H_0)`. Thus the condition

    binom(k(2D+1) + s, s) * (2 + k + k log_2(H_0)) < 2^k

strictly implies `(2 N_0 H_0^k + 1)^{N_1} < 2^{N_0}`. By the pigeonhole principle (as in Lemma C.9 `lem:app-pigeonhole`), there exist distinct families `U, V` with `sum_{I in U} P_I = sum_{I in V} P_I`. Evaluating at `(A, C_0)`, each term has magnitude `|P_I(A, C_0)| = (prod_{i=0}^{k-1} |q_i(A, C_0)|) prod_{i in I} rho_i > 0` with the same strictly positive prefactor. Ordering the nonempty alternating sum over `U Delta V` by magnitude gives `|z_{a+1}| < |z_a| / 4`, hence `|sum z_a| >= (2/3) |z_1| > 0`, contradiction.

Step 4: Horizon cutoff at `L_{k-1}`.
To test `[R_{k-1}, L_{k-1}]` within horizon `T`, we only need `L_{k-1} <= T` (not `R_k <= T`). Since `L_{k-1} = R_0^{19 * 57^{k-1}} = R_0^{57^k / 3}` (as `19 * 3 = 57`), set `U = T^{3 * 57^{-k}}` and `R_0 = 2 floor(U/2)`.

- If `R_0 >= R_* := max(10D, C_1 + 2)` (note `R_* >= 20`), then `L_{k-1} <= U^{57^k / 3} = T` and `R_0 > U - 2 >= U/2`, so the clean scale `[R_j, L_j]` gives `min_{1 <= t <= T} G(x_t) <= C / R_j <= C / R_0 <= 2C / U = 2C T^{-3 * 57^{-k}}`.
- If `R_0 < R_*`, then `U < R_* + 2`, so `G(x_1) <= 2 <= 2(R_* + 2) / U = 2(R_* + 2) T^{-3 * 57^{-k}}`.

Note that for all `m, n >= 1` (`D >= 2`, `s >= 2`), `k(m, n) >= 2` (in fact `k(3, 3) = 95`).

Asymptotic exponent: for `d x d` games, `log_2 binom(k(2D+1)+s, s) = (1 + o(1)) d^2 log_2 d` when `k = (1 + o(1)) d^2 log_2 d`, while `log_2(2 + k + k log_2 H_0) = O(log d)`, so `k(d, d) = (1 + o(1)) d^2 log_2 d` and `log_2(1 / p_d^{all}) = (log_2(57) + o(1)) d^2 log_2 d`. QED.

## 4. Numerical verification

Independent Python verification (`math.comb` for `d <= 50` and `math.lgamma` binary search for `d = 200` and larger `d`) confirms every value of `log_2(1 / p_d^{all})`:

| d | k (Zou) | bits (Zou) | k (Theorem A) | bits (Theorem A) | reduction |
|--:|--:|--:|--:|--:|--:|
| 3 | 1033 | 8929.1 | 95 | 552.5 | 16.2x |
| 4 | 2048 | 17702.6 | 161 | 937.5 | 18.9x |
| 5 | 3458 | 29890.5 | 249 | 1450.8 | 20.6x |
| 6 | 5282 | 45656.8 | 360 | 2098.3 | 21.8x |
| 8 | 10240 | 88513.1 | 652 | 3801.5 | 23.3x |
| 10 | 17031 | 147213.5 | 1042 | 6076.3 | 24.2x |
| 20 | 80921 | 699469.5 | 4543 | 26497.2 | 26.4x |
| 50 | 611509 | 5285795.9 | 31957 | 186400.1 | 28.4x |

At `d = 200`, `k = 599835` and `bits / (d^2 log_2 d) = 11.4431` (decreasing monotonically toward `log_2(57) = 5.8329`, versus Zou's `276.6034`). Sanity checks at `d = 1000` (`k = 17541606`, `bits / (d^2 log_2 d) = 10.2670`) and `d = 10000` (`k = 2113178784`, `bits / (d^2 log_2 d) = 9.2762`) confirm the slow convergence.

Other checked constants:

- `log_2(57) = 5.832890014164741`
- `log_2(38) = 5.247927513443585`
- `32 log_2(400) = 276.6033980727912`
- Ratio `32 log_2(400) / log_2(57) = 47.421329...`
- `(1/10)^{5/6} = 0.14677992676220694`

## 5. What remains open

- The exact values of `p_3^{all}` and `p_3^{int}` remain open in `[1/28, 1/3]`. Neither equality of the two exponents nor optimality of `1/3` is established.
- For all `d >= 4`, the asymptotic gap between `2^{-O(d^2 log d)}` (sharpened here from constant `276.6` to `log_2(57) = 5.833`, or `5.248` as `beta -> 2^+`) and `2^{-Omega(d)}` remains open.
- For `d in {4, 5, 6, 7, 8, 9}`, the best known upper bound on `p_d^{int}` in arXiv:2612.26146v2 remains `1/3`.
- No Lean 4 formalisation exists yet.
