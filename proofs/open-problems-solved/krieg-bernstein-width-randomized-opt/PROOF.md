# Krieg Conjecture 1.4: Randomized Optimization Lower Bound via Bernstein Widths (Partial Result)

Problem 274 in *The Price of Being Right* (Edition v53.210, status: `part`, `math.OC`, Sig 5/5).

Source: David Krieg, "Randomized versus deterministic optimization for convex and symmetric input classes", arXiv:2611.37642v1 (`math.OC`, cross-listed `cs.CC`, `math.NA`; submitted 27 November 2026), Section 1, Conjecture 1.4, p. 3.

## 1. Exact Statement and Context

Definitions (arXiv:2611.37642v1, Section 1, p. 3):
- `B(D)` is the Banach space of bounded real-valued functions on a nonempty set `D` with the uniform norm `||f||_inf = sup_{x in D} |f(x)|`.
- `S(f) = sup_{x in D} f(x)` and `N(f) = ||f||_inf = max{S(f), S(-f)}`.
- `e_n^{ran}(S, F)` is the minimal worst-case expected error of measurable randomized algorithms using `n` function evaluations; `e_n^{ran}(S, F, Lambda^{all})` allows `n` arbitrary linear measurements.
- For `k in N_0`, the `k`-th Bernstein width of `F` in `B(D)` is
  `b_k(F) = sup { lambda >= 0 : lambda (B_{B(D)} cap V) subset F for some subspace V subset B(D), dim V = k + 1 }`,
  with `b_k(F) = 0` if no such subspace exists.

Verbatim statement of Conjecture 1.4 (Section 1, p. 3):
> Conjecture 1.4. There are absolute constants c > 0 and C in N such that for every nonempty, convex and symmetric class F subset B(D) and all n in N,
> `e_n^{ran}(S, F) >= (c / sqrt(n)) b_{Cn}(F)`.

Known bounds in arXiv:2611.37642v1:
- Theorem 1.3 (p. 3): `e_{8n-1}^{det}(S, F) <= 32 n b_{4n-1}(F)` for all `n in N`, and `e_n^{ran}(S, F) >= e_n^{ran}(S, F, Lambda^{all}) >= (c_0 / (4n)) b_{4n-1}(F)` with `c_0 = 1/175` for all `n >= 50`.
- Lemma 2.5 (p. 6): `e_{2n}^{ran}(N, F) <= 2 e_n^{ran}(S, F)` and `e_{2n}^{ran}(N, F, Lambda^{all}) <= 2 e_n^{ran}(S, F, Lambda^{all})`.
- Lemma 4.5 (p. 14): `e_n^{ran}(N, F) >= e_n^{ran}(N, F, Lambda^{all}) >= (c_0 / n) b_{2n-1}(F)` for `n >= 100`.
- Remark 4.4 (p. 14): for Krieg's random-scale uniform prior `xi = t u` (`u ~ Unif(C)`, `t ~ Unif[1/2, 1]`), the `1/n` rate in Lemma 4.2 cannot be improved, as shown by `C = B_2^n x B_inf^n` (giving error at most `3/(8n)`).
- Remark 5.8(2) (p. 21): for `F_{d,1}` (linear functions `<x, xi>` with `||xi||_1 <= 1` on `[-1, 1]^d`), `b_j(F_{d,1}) = 1` for all `j < d` while `e_n^{ran}(S, F_{d,1}) <= 10 n^{-1/2}` (and `e_n^{ran}(||.||_1, B_1^d, Lambda^{all}) <= 10 / sqrt(n)`). Thus `n^{-1/2}` cannot be improved.

Literature context: arXiv:2611.37642v1 does not prove an `n^{-1/2}` lower bound for `l_p` balls for any `p in [1, inf)`. In the classical linear sketching and statistical testing literature (e.g., Indyk-Woodruff, Li-Woodruff 2013, Andoni-Nguyen-Polyanskiy-Wu 2013, and two-Gaussian variance testing), `Omega(n^{-1/2})` error lower bounds for `(1 + eps)` approximation of `l_2` and `l_p` norms from `n` linear measurements (and stronger `d`-dependent sketch bounds for `p > 2` in turnstile models) are standard. The `l_p` result below is therefore a verified specialization showing why Krieg's uniform-times-scale prior stalls at `1/n` while an isotropic Gaussian two-point prior reaches the sharp `n^{-1/2}` rate. Full Conjecture 1.4 for arbitrary convex symmetric classes remains open.

## 2. Reduction to Gauge Estimation and Main Partial Theorem

By Lemma 2.5 (p. 6), `e_n^{ran}(S, F) >= e_n^{ran}(S, F, Lambda^{all}) >= (1/2) e_{2n}^{ran}(N, F, Lambda^{all})`. If `F` contains a `d`-dimensional ball `lambda (B_{B(D)} cap V)` with unit ball `K = {xi in R^d : ||f_xi||_inf <= 1}` (a symmetric convex body in `R^d`), then `e_n^{ran}(N, F, Lambda^{all}) >= lambda e_n^{ran}(||.||_K, K, Lambda^{all})`.

Replacing Krieg's uniform-times-scale prior by a pair of isotropic Gaussian priors `P_1 = N(0, alpha^2 I_d)` and `P_2 = N(0, alpha^2 (1 + delta)^2 I_d)` with `delta = 1 / (2 sqrt(n))` yields the `n^{-1/2}` lower bound for all `l_p` balls `B_p^d` with `1 <= p <= 2` uniformly in `p`, and for every fixed `2 < p < inf`.

Theorem 1 (Gaussian two-point lower bound for `l_p` balls).
(a) (Uniform for `1 <= p <= 2`.) There exist absolute constants `c > 0` and `n_0 in N` such that for all `p in [1, 2]`, all `n >= n_0`, and all `d >= 4n`,
    `e_n^{ran}(||.||_p, B_p^d, Lambda^{all}) >= c / sqrt(n)`.
    For `p = 2`, the tighter dimension `d >= 2n` suffices, and for all `n >= 20` and `d >= 2n` one obtains the explicit bound
    `e_n^{ran}(||.||_2, B_2^d, Lambda^{all}) >= 1 / (600 sqrt(n))`.
(b) (Fixed `p > 2`.) For every `p in (2, inf)`, there exist constants `c_p > 0` and `n_0(p) in N` such that for all `n >= n_0(p)` and all `d >= 4n`,
    `e_n^{ran}(||.||_p, B_p^d, Lambda^{all}) >= c_p / sqrt(n)`.

Corollary 2 (Consequence for optimization of `S`).
Let `F subset B(D)` be nonempty, convex, and symmetric. Suppose there exist `lambda > 0` and a linear map `xi -> f_xi` from `R^{8n}` into `B(D)` with `||f_xi||_inf = ||xi||_p` and `lambda {f_xi : ||xi||_p <= 1} subset F`.
- If `1 <= p <= 2` and `n >= n_0`, then `e_n^{ran}(S, F) >= e_n^{ran}(S, F, Lambda^{all}) >= (c / (2 sqrt(2n))) lambda`, with absolute constants `c, n_0`.
- In particular, for a `4n`-dimensional ellipsoidal (Euclidean) section (`p = 2`, `||f_xi||_inf = ||xi||_2`) and `n >= 10`,
  `e_n^{ran}(S, F) >= e_n^{ran}(S, F, Lambda^{all}) >= (1 / (1200 sqrt(2n))) lambda`.
- If `p > 2` is fixed and `n >= n_0(p)`, then `e_n^{ran}(S, F) >= e_n^{ran}(S, F, Lambda^{all}) >= (c_p / (2 sqrt(2n))) lambda`.

Tightness for `1 <= p <= 2`: for `p = 1`, Remark 5.8(2) gives `e_n^{ran}(||.||_1, B_1^d, Lambda^{all}) <= 10 / sqrt(n)`. For `p = 2`, random orthogonal projection `Q` to `R^n` with estimator `min{sqrt(d/n) ||Q xi||_2, 1}` gives `O(n^{-1/2})`. For general `1 <= p <= 2`, `p`-stable sketching gives `O(n^{-1/2})`. Thus Theorem 1(a) is sharp up to absolute constants across `1 <= p <= 2`.

## 3. Complete Proof of Theorem 1

### Step 1: Adaptive Gaussian Testing Lemma

Let `K subset R^d` be any symmetric convex body with `d > n`. Fix a measurable deterministic algorithm `A` using `n` linear measurements of `x in R^d`. By Gram-Schmidt along each path of observed values (Section 4.1 of arXiv:2611.37642v1), we may assume the measurement vectors `q_1, q_2(y_1), ..., q_n(y_1, ..., y_{n-1})` are orthonormal for every `y in R^n` (replacing linearly dependent or zero functionals by arbitrary orthogonal unit vectors since `d > n`). We may also clamp the output `phi(y)` to `[0, 1]`, since `||x||_K in [0, 1]` for all `x in K`. For `y in R^n`, set `a_y = sum_{j=1}^n y_j q_j(y_{<j})` and `W_y = {q_1, ..., q_n(y_{<n})}^perp` (dimension `d - n`).

For `sigma > 0`, let `P_sigma = N(0, sigma^2 I_d)` with density `gamma_sigma(x) = (2 pi sigma^2)^{-d/2} exp(-||x||_2^2 / (2 sigma^2))`. Since `a_y perp W_y` and `||a_y||_2 = ||y||_2`, we have `||a_y + w||_2^2 = ||y||_2^2 + ||w||_2^2`. By Lemma 4.1 of arXiv:2611.37642v1:
1. The marginal density of `y` under `P_sigma` is
   `p_sigma(y) = integral_{W_y} gamma_sigma(a_y + w) dw = (2 pi sigma^2)^{-n/2} exp(-||y||_2^2 / (2 sigma^2))`.
   Hence `y ~ N(0, sigma^2 I_n)` regardless of adaptivity.
2. Conditionally on `y`, `x = a_y + w` with `w ~ N(0, sigma^2 I_{W_y})`.

Fix `alpha > 0` and `delta in (0, 1]`, and put `P_1 = P_alpha`, `P_2 = P_{alpha(1+delta)}`. By Bakhvalov's averaging argument (eq. (2.1) of arXiv:2611.37642v1) applied to the restricted measures `P_1|_K` and `P_2|_K` (each of mass at most `1`), any measurable randomized algorithm satisfies
`e_n^{ran}(||.||_K, K, Lambda^{all}) >= inf_A (1/2) (E_{P_1}[|phi(y) - ||x||_K| 1_{x in K}] + E_{P_2}[|phi(y) - ||x||_K| 1_{x in K}])`.

Since `0 <= phi(y) <= 1`, we have `|phi(y) - ||x||_K| <= 1 + ||x||_K` everywhere, so
`(1/2)(E_{P_1}[|phi(y) - ||x||_K| 1_{x in K}] + E_{P_2}[|phi(y) - ||x||_K| 1_{x in K}]) >= (1/2)(e_1 + e_2) - T`,
where `e_i = E_{P_i}|phi(y) - ||x||_K|` and `T = (1/2) sum_{i=1}^2 E_{P_i}[(1 + ||x||_K) 1_{x notin K}]`.

To lower bound `e_1 + e_2`, let `Q_i(.|y)` be the conditional law of `||x||_K` given `y` under `P_i`. For every `y in R^n` and every `m in R`, the triangle inequality gives
`E_{Q_1(.|y)}|m - R| + E_{Q_2(.|y)}|m - R| >= |E_{Q_2(.|y)}[R] - E_{Q_1(.|y)}[R]|`.
Define `psi(y) = E_{Q_2(.|y)}[R] - E_{Q_1(.|y)}[R]`. Setting `phi_y(t) = E_{w ~ N(0, I_{W_y})} ||a_y / alpha + t w||_K` for `t >= 0`, we have `psi(y) = alpha (phi_y(1 + delta) - phi_y(1))`. Here `a_y / alpha = sum_{j=1}^n (y_j / alpha) q_j(y_{<j})` uses the actual observed history `y_{<j}` and its orthogonal complement `W_y`.

Because `t -> ||a + t w||_K` is convex for every fixed `a, w`, the function `phi_y` is convex on `[0, inf)`. By symmetry of `w`, `phi_y(t) >= phi_y(0)` for all `t >= 0`, and convexity yields
`phi_y(1 + delta) - phi_y(1) >= delta (phi_y(1) - phi_y(0)) = delta (E_{w ~ N(0, I_{W_y})} ||a_y / alpha + w||_K - ||a_y / alpha||_K) >= 0`.

Therefore, for any Borel set `E subset R^n` on which `E_{w ~ N(0, I_{W_y})} ||a_y / alpha + w||_K - ||a_y / alpha||_K >= G`,
`e_1 + e_2 >= integral_E min(p_1(y), p_2(y)) psi(y) dy >= alpha delta G (1 - d_{TV}(P_1^Y, P_2^Y) - P_1^Y(E^c))`.

For `delta = 1 / (2 sqrt(n))`, the KL divergence between `P_1^Y = N(0, alpha^2 I_n)` and `P_2^Y = N(0, alpha^2(1+delta)^2 I_n)` is
`D_{KL}(P_1^Y || P_2^Y) = n (log(1 + delta) + 1 / (2(1 + delta)^2) - 1/2) <= n delta^2 = 1/4`.
(Check: let `f(t) = log(1 + t) + (1/2)(1 + t)^{-2} - 1/2 - t^2`. Then `f(0) = 0` and
`f'(t) = (1+t)^{-1} - (1+t)^{-3} - 2t = (2t + t^2)/(1+t)^3 - 2t = -t^2(5 + 6t + 2t^2)/(1+t)^3 <= 0` for all `t >= 0`.)
By Pinsker's inequality, `d_{TV}(P_1^Y, P_2^Y) <= sqrt(D_{KL}/2) <= sqrt(1/8) < 0.36`.

Combining the bounds yields the general reduction:
(1) `e_n^{ran}(||.||_K, K, Lambda^{all}) >= (1/2) alpha delta G (0.64 - P_1^Y(E^c)) - T`.

### Step 2: General Gaussian-Lipschitz Bound for `l_p` Balls

For any `p in [1, inf)`, let `g ~ N(0, I_d)` and `m_p = E|Z|^p` for `Z ~ N(0, 1)`. We have `E||g||_p <= (E||g||_p^p)^{1/p} = m_p^{1/p} d^{1/p}`.
Also `||u||_p <= L_p ||u||_2` with `L_p = d^{max(0, 1/p - 1/2)}`, so `g -> ||g||_p` is `L_p`-Lipschitz in the Euclidean norm.
By Gaussian concentration, `P(||g||_p > E||g||_p + t L_p) <= exp(-t^2 / 2)` for all `t >= 0`.

Take `alpha = 1 / (4(1 + delta) m_p^{1/p} d^{1/p})`. By Cauchy-Schwarz, since `E||x||_p^2 <= (E||x||_p^p)^{2/p} = alpha^2 (1 + delta)^2 m_p^{2/p} d^{2/p} <= 1/16`, we have `E[(1 + ||x||_p)^2] <= 2 + 2 E||x||_p^2 <= 4`, and hence
`T <= (1/2) sum_{i=1}^2 2 sqrt(P_i(||x||_p > 1)) <= 2 sqrt(P(||g||_p > 4 m_p^{1/p} d^{1/p}))`.
Since `E||g||_p <= m_p^{1/p} d^{1/p}`, setting `t = 3 m_p^{1/p} d^{1/p} / L_p` gives
`T <= 2 exp(-(9/4) m_p^{2/p} d^{2/p} / L_p^2)`.

Check the exponent `m_p^{2/p} d^{2/p} / L_p^2`:
- For `1 <= p <= 2`: `L_p = d^{1/p - 1/2}`, so `d^{2/p} / L_p^2 = d`, and `m_p^{1/p} >= m_1 = sqrt(2/pi)`, giving `(9/4) m_p^{2/p} >= (9/4)(2/pi) = 1.4324 > 1`. Thus `T <= 2 exp(-d)` uniformly in `p in [1, 2]`.
- For `p > 2`: `L_p = 1`, so `d^{2/p} / L_p^2 = d^{2/p}`, and `m_p^{1/p} >= m_2^{1/2} = 1`. Thus `T <= 2 exp(-(9/4) d^{2/p})`.

For any fixed `p in [1, inf)`, `T` is negligible compared to `1 / sqrt(n)` once `n >= n_0(p)` (and uniformly in `p in [1, 2]` once `n >= n_0`).

### Step 3: Lower Bounding the Residual Gap `G`

Write `a = a_y / alpha in R^d` and `w ~ N(0, I_W)` where `W = W_y` has dimension `d - n`. Under `P_1`, `a` has squared Euclidean norm `||a||_2^2 = ||y / alpha||_2^2 ~ chi^2_n`. Each coordinate `w_i` is `N(0, sigma_i^2)` where `sigma_i^2 = ||P_W e_i||_2^2 in [0, 1]` and `sum_{i=1}^d sigma_i^2 = tr(P_W) = d - n`.

#### Case 1: `p = 2` with `d = 2n` and `n >= 20` (explicit constant)

Here `a perp w`, so `||a + w||_2 = sqrt(||a||_2^2 + ||w||_2^2)` with `||w||_2^2 ~ chi^2_n`. Take `E = {||a||_2^2 <= 2n}`.
By the chi-squared Chernoff bound `P(chi^2_n >= k n) <= (k e^{1-k})^{n/2}` at `k = 2`, `P_1^Y(E^c) <= (2/e)^{n/2} <= (2/e)^{10} = 0.04649 < 0.05`.
For `a in E` and on the event `F = {n/2 <= ||w||_2^2 <= 2n}`, we have
`||a + w||_2 - ||a||_2 = ||w||_2^2 / (sqrt(||a||_2^2 + ||w||_2^2) + ||a||_2) >= (n/2) / ((2 + sqrt(2)) sqrt(n)) > sqrt(n) / 7`.
Since `P(||w||_2^2 > 2n) < 0.05` and by Chebyshev `P(||w||_2^2 < n/2) <= Var(chi^2_n) / (n/2)^2 = 8/n <= 0.4`, we have `P(F) >= 0.55 > 1/2`. Because `||a + w||_2 >= ||a||_2` pointwise, this gives `G = sqrt(n) / 14`.
Retaining the factor `(1 + delta)` from Step 2, take `alpha = 1 / (4(1 + delta) sqrt(2n))` and `delta = 1 / (2 sqrt(n))`. Then `T <= 2 exp(-(9/2) n)` directly from Step 2, and for all `n >= 20`,
`e_n^{ran}(||.||_2, B_2^{2n}, Lambda^{all}) >= (1/2) * (1/(4(1 + delta) sqrt(2n))) * (1/(2 sqrt(n))) * (sqrt(n)/14) * (0.64 - 0.05) - 2 exp(-(9/2) n) >= 1 / (600 sqrt(n))`.
(At `n = 20`, `1 + delta = 1 + 1/(2 sqrt(20))`, so the main term times `sqrt(n)` is `0.001685... > 1/600 = 0.001666...`, and it increases strictly with `n`; meanwhile `2 exp(-90) < 10^{-38}`.)
For `d > 2n`, restricting inputs to the first `2n` coordinates preserves `B_2^{2n} subset B_2^d` and `||.||_2`, so the same bound holds.

#### Case 2: Uniform bound for `1 <= p <= 2` with `d = 4n`

Take `E = {||a||_2^2 <= 2n = d/2}`. For `n >= 12`, `P_1^Y(E^c) <= (2/e)^{n/2} < 0.16`.
For any `a in E`:
1. Since `sum_{i=1}^d sigma_i^2 = d - n = (3/4) d` and `sigma_i^2 <= 1`, at least `d/2` indices satisfy `sigma_i^2 >= 1/2`.
2. Since `sum_{i=1}^d a_i^2 <= d/2`, by Markov's inequality at most `d/4` indices satisfy `a_i^2 > 2`.
3. Therefore at least `d/4` indices satisfy both `sigma_i >= 1/sqrt(2)` and `|a_i| <= sqrt(2)`, so `u_i = |a_i| / sigma_i <= 2`.

For `Z ~ N(0, 1)`, `u in [0, 2]`, and `p in [1, 2]`, set `h_p(u) = E|u + Z|^p - u^p = E[q_p(|Z|)]`, where `q_p(z) = (1/2)(|u + z|^p + |u - z|^p) - u^p`.
By convexity of `x -> |x|^p`, `q_p(z) >= 0` for all `z >= 0`.
For `z >= 4` and `u in [0, 2]`, we have `u + z >= z - u >= 2 >= u` and `u + z >= 4`. Consider `q_p'(p) = (1/2)(u+z)^p log(u+z) + (1/2)(z-u)^p log(z-u) - u^p log u`:
- If `u in [0, 1]`, then `u^p log u <= 0` while both other terms are nonnegative, so `q_p'(p) >= 0`.
- If `u in [1, 2]`, then `z - u >= u >= 1` and `u + z >= u >= 1`; since `x -> x^p log x` is increasing on `[1, inf)`, both terms are at least `u^p log u`, so `q_p'(p) >= 0`.
Hence `q_p(z) >= q_1(z) = z - u >= 2` for all `z >= 4`, `u in [0, 2]`, and `p >= 1`. Thus
`h_p(u) >= 2 P(|Z| >= 4) = 4(1 - Phi(4)) =: c_* > 1.2 * 10^{-4}`.

Summing over the at least `d/4` good indices gives
`E_w ||a + w||_p^p - ||a||_p^p = sum_{i=1}^d sigma_i^p h_p(|a_i| / sigma_i) >= (d/4) 2^{-p/2} c_* >= (c_* / 8) d`.

Now convert from `L^p` to `L^1`. For `a in E`, `||a||_p <= d^{1/p - 1/2} ||a||_2 <= d^{1/p}`. Using `(1 + x)^{1/p} - 1 >= x / (p(1 + x))` (valid for all `x >= 0, p >= 1`), with `x = (c_* / 8) d / ||a||_p^p >= c_* / 8` and `p <= 2`, we obtain
`(E_w ||a + w||_p^p)^{1/p} - ||a||_p >= (c_* / 16) d^{1/p}`.
(If `||a||_p = 0`, the left-hand side is at least `(c_* / 8)^{1/p} d^{1/p} >= (c_* / 8) d^{1/p} > (c_* / 16) d^{1/p}`.)

On the other hand, `w -> ||a + w||_p` is `L_p`-Lipschitz with `L_p = d^{1/p - 1/2}`. Applying Minkowski's inequality and one-sided Gaussian concentration to the positive deviation `(||a + w||_p - E_w ||a + w||_p)_+`, whose `p`-th moment is bounded by
`(E_w[(||a + w||_p - E_w ||a + w||_p)_+^p])^{1/p} <= (2^{p/2} Gamma(p/2 + 1))^{1/p} L_p <= C_0 sqrt(p) L_p`
with `C_0 = 2` for all `p >= 1` (`1.2533 L_p` at `p = 1`, `2.0 L_p` at `p = 2`), we get
`(E_w ||a + w||_p^p)^{1/p} - E_w ||a + w||_p <= C_0 sqrt(p) L_p <= 2 C_0 d^{1/p - 1/2}`.
For `d = 4n` sufficiently large (specifically `sqrt(d) >= 64 C_0 / c_*`), `2 C_0 d^{1/p - 1/2} <= (c_* / 32) d^{1/p}`, so
`G = (c_* / 32) d^{1/p}`.
Since `alpha = 1 / (4(1+delta) m_p^{1/p} d^{1/p})` and `m_p^{1/p} <= m_2^{1/2} = 1 <= sqrt(2)` for `p in [1, 2]`, the factor `d^{1/p}` cancels completely in `alpha G`, giving
`alpha delta G >= c / sqrt(n)`
for an absolute constant `c > 0`, uniformly in `p in [1, 2]` and all `n >= n_0`. Restricting to the first `4n` coordinates extends this to all `d >= 4n`.

#### Case 3: Fixed `p > 2` with `d = 4n`

For `p >= 2`, convexity of `s -> s^{p/2}` and superadditivity of `s -> s^{p/2}` on `[0, inf)` give
`(1/2)(|u + v|^p + |u - v|^p) >= (|u|^2 + |v|^2)^{p/2} >= |u|^p + |v|^p`
for all `u, v in R`. By symmetry of `w`,
`E_w ||a + w||_p^p = sum_{i=1}^d E[(|a_i + w_i|^p + |a_i - w_i|^p)/2] >= ||a||_p^p + m_p sum_{i=1}^d sigma_i^p`.
By Jensen's inequality on the convex function `s -> s^{p/2}`,
`(1/d) sum_{i=1}^d (sigma_i^2)^{p/2} >= ((1/d) sum_{i=1}^d sigma_i^2)^{p/2} = (3/4)^{p/2}`,
so `E_w ||a + w||_p^p >= ||a||_p^p + m_p (3/4)^{p/2} d`.

Under `P_1`, write `x / alpha = a_y / alpha + w` with `w ~ N(0, I_{W_y})`, and let
`E = {y in R^n : P_1(||a_y / alpha + w||_p <= 2 m_p^{1/p} d^{1/p} | y) >= 1/2}`.
By Markov's inequality and Gaussian concentration for the `1`-Lipschitz function `g -> ||g||_p` (with `E||g||_p <= m_p^{1/p} d^{1/p}`),
`P_1^Y(E^c) <= 2 P_1(||x / alpha||_p > 2 m_p^{1/p} d^{1/p}) = 2 P(||g||_p > 2 m_p^{1/p} d^{1/p}) <= 2 exp(-m_p^{2/p} d^{2/p} / 2)`,
which is less than `0.1` for `n >= n_0(p)`.

Fix `y in E` and write `M_y = E_w ||a + w||_p` (with `a = a_y / alpha`). Since `w -> ||a + w||_p` is `1`-Lipschitz, `P_w(||a + w||_p < M_y - 2) <= exp(-2) < 1/2`. Because `y in E`, the two events overlap, so `M_y <= 2 m_p^{1/p} d^{1/p} + 2`. By Minkowski's inequality and one-sided Gaussian concentration (with `C_0 = 2` as in Case 2), `(E_w ||a + w||_p^p)^{1/p} <= M_y + C_0 sqrt(p)`. Choose `n_0(p)` large enough that `C_0 sqrt(p) + 2 <= m_p^{1/p} d^{1/p}` for `d = 4n >= 4 n_0(p)`. Then `M_y + C_0 sqrt(p) <= 3 m_p^{1/p} d^{1/p}`.

Set `gamma_p = m_p (3/4)^{p/2} d`. The lower bound above reads
`||a||_p^p + gamma_p <= (M_y + C_0 sqrt(p))^p <= 3^p m_p d`.
- Subcase 3a: `||a||_p^p <= gamma_p`. Then `M_y + C_0 sqrt(p) >= (2 gamma_p)^{1/p} >= 2^{1/p} ||a||_p`, so
  `M_y - ||a||_p >= (1 - 2^{-1/p}) (2 gamma_p)^{1/p} - C_0 sqrt(p)`.
- Subcase 3b: `||a||_p^p > gamma_p`. From `gamma_p / (M_y + C_0 sqrt(p))^p >= (sqrt(3)/6)^p =: eta_p`, we have
  `M_y + C_0 sqrt(p) - ||a||_p >= (1 - (1 - eta_p)^{1/p}) (M_y + C_0 sqrt(p)) >= (eta_p / p) (2 gamma_p)^{1/p}`.

Since `gamma_p^{1/p} = (sqrt(3)/2) m_p^{1/p} d^{1/p}` grows as `d^{1/p}`, enlarging `n_0(p)` so that both `(1 - 2^{-1/p})(2 gamma_p)^{1/p} >= 2 C_0 sqrt(p)` and `(eta_p / p)(2 gamma_p)^{1/p} >= 2 C_0 sqrt(p)` yields `M_y - ||a||_p >= c_p' d^{1/p}` for every `y in E`, where `c_p' > 0` depends only on `p`. Plugging into (1) cancels `d^{1/p}` against `alpha` and gives `e_n^{ran}(||.||_p, B_p^{4n}, Lambda^{all}) >= c_p / sqrt(n)` for all adaptive measurable randomized algorithms and all `n >= n_0(p)`. Restricting inputs to the first `4n` coordinates extends this to all `d >= 4n`.

## 4. Deduction of Corollary 2

By Lemma 2.5 of arXiv:2611.37642v1, `e_n^{ran}(S, F) >= e_n^{ran}(S, F, Lambda^{all}) >= (1/2) e_{2n}^{ran}(N, F, Lambda^{all})`. Applying Theorem 1 with `n' = 2n` and `d = 4n' = 8n` (or `d = 2n' = 4n` and `n >= 10` for `p = 2`) yields `(c / (2 sqrt(2n))) lambda` for `1 <= p <= 2`, `(1 / (1200 sqrt(2n))) lambda` for `p = 2`, and `(c_p / (2 sqrt(2n))) lambda` for fixed `p > 2`.

## 5. Obstruction for General Symmetric Convex Bodies and Open Gap

The Gaussian two-point inequality (1) holds for every symmetric convex body `K subset R^d` (`d > n`) with `M(K) = E||g||_K` and `L(K) = sup_{||u||_2 = 1} ||u||_K`:
- Making the truncation error `T` small relative to `1 / sqrt(n)` requires `alpha` of order `1 / (M(K) + C L(K) sqrt(log n))`.
- The ratio `k(K) = (M(K) / L(K))^2` is the Dvoretzky dimension of `K`.
- For `K = B_p^d` with `1 <= p <= 2`, `k(K) = Omega(d)` and `phi(1) - phi(0) = Omega(M(K))`, giving the sharp `n^{-1/2}` rate.
- For `K = B_p^d` with fixed `p > 2`, `k(K) = Omega_p(d^{2/p})`, which still beats `log n`, giving `c_p / sqrt(n)`.
- For `K = B_inf^d` (`d = 2n`), `M(K) ~ sqrt(2 log d)` and `L(K) = 1`, so `k(K) ~ log d`, and measuring `n` coordinates of `g ~ N(0, I_{2n})` already captures `max_{i <= n} |g_i| ~ sqrt(2 log n)`, reducing `phi(1) - phi(0)` to `O(1 / log n) * M(K)`.

Thus the isotropic Gaussian two-point method alone cannot prove Conjecture 1.4 in full generality without a separate argument for bodies with small Dvoretzky dimension or high-`l_inf` sections. In particular, Conjecture 1.4 for arbitrary convex symmetric classes (and uniform constants as `p -> inf`) remains open.

## 6. Verification Status

Independently audited in `swarm6/gate/krieg-bernstein/GATE.md` (verdict `PARTIAL`, 29 December 2026) and recorded in `verification/ledger/` as `V-11321`. All four minor non-fatal notation/algebra fixes from `GATE.md` are applied cleanly above:
1. `a_y / alpha` and `W_y` instead of `a_{y/alpha}` and `W_{y/alpha}` (and `a_y / alpha + w` in Case 3).
2. Exact KL derivative `f'(t) = -t^2(5 + 6t + 2t^2)/(1+t)^3 <= 0`.
3. Retaining `(1 + delta)` in Case 1 `alpha = 1 / (4(1 + delta) sqrt(2n))`.
4. One-sided positive deviation `(||a + w||_p - E_w ||a + w||_p)_+` for `C_0 = 2`.

No Lean 4 formalisation exists yet. The proof and independent gate check were performed by AI agents; no human expert has reviewed this result.
