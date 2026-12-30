> Priority note (30 December 2026). Earlier work: A. Holm, https://zenodo.org/records/25369114 (18 December 2026), proves Conjecture 4.1 and the revised Gaussian minima conjecture for n <= 3 zones in every dimension, so the n = 2 statements here are not first. For coplanar configurations with any n we found no earlier answer.

# Proof: Partial Results on Kunisky's Volumetric Zone and Gaussian Minima Conjectures (arXiv:2605.02023)

Source problem: Dmitriy Kunisky, "A revision of Litvak's conjecture on Gaussian minima and a volumetric zone conjecture", arXiv:2605.02023 (3 May 2026), primary subject `math.PR`, Conjecture 3.1 (`conj:main`) and Conjecture 4.1 (`conj:volumetric-zone`).

Status: Solved in part. Theorem A (coplanar optimality for Conjecture 4.1, with exact equality cases for n = 2 and the rank-at-most-2 corollary for Conjecture 3.1) and Theorem B (pointwise small-alpha second-order optimality for Conjecture 4.1, with the analogous Gaussian small-t expansion for Conjecture 3.1) are proved unconditionally. Analytic proofs independently audited line by line in `.rct-incoming/gate-m5-kunisky-volumetric/GATE.md` (verdict PASS, 29 December 2026). No Lean 4 formalisation yet. Both general conjectures remain open.

## 1. Problem Statements (Verbatim from arXiv:2605.02023)

- Conjecture 3.1 (`conj:main`): For every n >= 1, every n x n correlation matrix Sigma, and every t >= 0,
  `P[M(Sigma^cos) >= t] <= P[M(Sigma) >= t]`,
  where `M(Sigma) = min_{1 <= i <= n} |g_i|` for `g ~ N(0, Sigma)` and `Sigma^cos_{ij} = cos(pi (i - j) / n)`. In particular, `E[M(Sigma^cos)^p] <= E[M(Sigma)^p]` for every `p > 0`.

- Conjecture 4.1 (`conj:volumetric-zone`): Let `d >= 2`, let `u_1, ..., u_n` be in `S^{d-1}`, and let `alpha` be in `[0, pi/2]`. For a unit vector `u`, define the spherical zone
  `Z(u, alpha) = {v in S^{d-1} : |<v, u>| <= sin(alpha)}`.
  For `j = 1, ..., n`, define
  `v_j = (cos((j - 1) pi / n), sin((j - 1) pi / n), 0, ..., 0)` in `S^{d-1}`.
  Then
  `sigma_{d-1}(union_{j=1}^n Z(u_j, alpha)) <= sigma_{d-1}(union_{j=1}^n Z(v_j, alpha))`,
  where `sigma_{d-1}` is the normalized surface probability measure on `S^{d-1}`.

- Theorem 4.2 (`thm:conditional-domination`): Conjecture 4.1 implies Conjecture 3.1.
  Proof summary: For `n >= 2` and `t > 0`, realize `Sigma_{ij} = <u_i, u_j>` with `u_1, ..., u_n` in `S^{n-1}`. Writing `g ~ N(0, I_n)` in polar coordinates `g = r w` with `r = ||g||` independent of `w ~ sigma_{n-1}`, and setting `alpha(t, r) = pi/2` for `r <= t` and `alpha(t, r) = arcsin(t/r)` for `r > t`, one obtains
  `P[M(Sigma) <= t] = E[sigma_{n-1}(union_{j=1}^n Z(u_j, alpha(t, ||g||)))]`.
  Applying Conjecture 4.1 pointwise in `||g||` (only the case `d = n` is needed) yields `P[M(Sigma) <= t] <= P[M(Sigma^cos) <= t]`, and atomlessness of `M(Sigma)` yields Conjecture 3.1.

## 2. Theorem A: Coplanar Optimality (All d >= 2, n >= 1, alpha in [0, pi/2])

Statement. Let `d >= 2`, `n >= 1`, and `alpha` be in `[0, pi/2]`. For any unit vectors `u_1, ..., u_n` in `S^{d-1}` lying in a single 2-dimensional linear subspace of `R^d`,
`sigma_{d-1}(union_{j=1}^n Z(u_j, alpha)) <= sigma_{d-1}(union_{j=1}^n Z(v_j, alpha))`.

Proof. By rotational invariance (`O(d)` acts transitively on 2-planes), assume `u_1, ..., u_n` lie in `R^2 x {0}^{d-2}`.

For `d = 2`, identify antipodal points so each zone is a closed arc of length `2 alpha` on `RP^1 = R / (pi Z)`. Any union of `n` such arcs has length at most `min(pi, 2 n alpha)`, which is attained by the equally spaced configuration `v_1, ..., v_n`.

For `d >= 3`, decompose `w ~ sigma_{d-1}` as `w = (r x, sqrt(1 - r^2) y)`, where `r` in `[0, 1]`, `x ~ sigma_1` on `S^1`, and `y ~ sigma_{d-3}` on `S^{d-3}` are mutually independent, with `r^2 ~ Beta(1, (d-2)/2)`, so `P(r <= a) = 1 - (1 - a^2)^{(d-2)/2}`. Conditioned on `r > 0` (an event of probability 1), `w` lies in `union_j Z(u_j, alpha)` if and only if `x` lies in `union_j Z_{S^1}(u_j, beta_r)` (identifying each `u_j` with its `R^2` projection), where `beta_r = pi/2` if `r <= sin(alpha)` and `beta_r = arcsin(sin(alpha)/r)` if `r > sin(alpha)`. Applying the `d = 2` inequality pointwise in `r` and taking expectation over `r` proves the inequality.

Corollaries:
1. Conjecture 4.1 holds unconditionally for `d = 2` (all `n, alpha`), for `alpha >= pi/(2n)` (all `d, n`, since the right-hand side is 1), and for `n = 2` (all `d >= 2`, `alpha` in `[0, pi/2]`, since any two vectors are coplanar).
2. Exact equality cases for `n = 2`: letting `delta = arccos(|<u_1, u_2>|)` in `[0, pi/2]`:
   - for `d >= 3` and `0 < alpha <= pi/4`, equality holds if and only if `u_1` and `u_2` are orthogonal (`delta = pi/2`);
   - for `d >= 3` and `pi/4 < alpha < pi/2`, equality holds if and only if `delta` is in `[pi - 2*alpha, pi/2]`, in which case the union has measure 1;
   - for `d = 2` and `0 < alpha < pi/2`, equality holds if and only if `delta` is in `[min(2*alpha, pi - 2*alpha), pi/2]` (giving measure `4*alpha/pi` for `alpha <= pi/4` and measure 1 for `alpha >= pi/4`).
3. Conjecture 3.1 holds unconditionally for `n = 2` and for all rank-at-most-2 correlation matrices `Sigma` (all `n >= 1`, all `t >= 0`), via Theorem 4.2.

Exact formula for `v_1, ..., v_n` (`d >= 3`, `n >= 1`, `s = sin(alpha)`): conditioning on `theta ~ Unif([0, pi/(2n)])`,
`sigma_{d-1}(union_{j=1}^n Z(v_j, alpha)) = (2n/pi) int_0^{pi/(2n)} (1 - (1 - min(1, s / sin(theta))^2)^{(d-2)/2}) dtheta`.
In particular, for `d = 4` and `0 <= alpha <= pi/(2n)`, the exponent `(d-2)/2` is 1, giving the closed form
`sigma_3(union_{j=1}^n Z(v_j, alpha)) = (2n/pi) (alpha + (1/2) sin(2 alpha) - sin^2(alpha) cot(pi/(2n)))`.
Independently verified against midpoint quadrature for `n = 3, 4, 5` at `alpha = 0.6 pi/(2n)` with agreement better than `3e-10`.

## 3. Theorem B: Pointwise Small-Alpha Second-Order Optimality (All d >= 3, n >= 2)

Statement. Let `d >= 3` and `n >= 2`. For any tuple `u = (u_1, ..., u_n)` in `(S^{d-1})^n` that is not orthogonally equivalent (up to sign flips of individual vectors) to `(v_1, ..., v_n)`, there exists `alpha_0(u) > 0` such that for all `alpha` in `(0, alpha_0(u))`,
`sigma_{d-1}(union_{j=1}^n Z(u_j, alpha)) < sigma_{d-1}(union_{j=1}^n Z(v_j, alpha))`.

Proof. Write `s = sin(alpha)`. If `u_i = +-u_j` for some `i != j`, then the union contains at most `n - 1` distinct zones, so its measure is at most `(n - 1) sigma_{d-1}(Z(e_1, alpha))`, which is strictly smaller than `sigma_{d-1}(union_j Z(v_j, alpha)) >= n sigma_{d-1}(Z(e_1, alpha)) - O(s^2)` for sufficiently small `s` (since `sigma_{d-1}(Z(e_1, alpha)) = Theta(s)` and the overlap loss for `v` is `O(s^2)` by the non-coincident asymptotic below applied to `v`).

Suppose now that `u_1, ..., u_n` are pairwise linearly independent. Let `P_set` be the finite collection of distinct 2-dimensional subspaces `P = span(u_i, u_j)` with `i != j`. For each `P` in `P_set`, let `S_P = {j : u_j in P}`, let `k_P = |S_P| >= 2`, and let `delta_{P,1}, ..., delta_{P,k_P} > 0` be the consecutive angular gaps between the lines spanned by `{u_j : j in S_P}` inside `RP^1`, so `sum_r delta_{P,r} = pi`.

Let `m(w) = #{j : |<w, u_j>| <= s}` and `phi(w) = max(m(w) - 1, 0)`, so that
`n sigma_{d-1}(Z(e_1, alpha)) - sigma_{d-1}(union_{j=1}^n Z(u_j, alpha)) = int_{S^{d-1}} phi(w) dsigma_{d-1}(w)`.
For each `P` in `P_set`, define the plane-level overlap count and excess on all of `S^{d-1}` by
`m_P(w) = #{j in S_P : |<w, u_j>| <= s}`, `phi_P(w) = max(m_P(w) - 1, 0)`.
Define the triple-intersection exceptional set
`E_s = union_{i, j, k distinct; u_i, u_j, u_k linearly independent} (Z(u_i, alpha) intersect Z(u_j, alpha) intersect Z(u_k, alpha))`.

On `S^{d-1} minus E_s`, we have the exact identity `phi(w) = sum_{P in P_set} phi_P(w)`:
- If `m(w) <= 1`, then `m_P(w) <= 1` for all `P`, so both sides vanish.
- If `m(w) >= 2` and `w` is not in `E_s`, then since the `u_j` are pairwise linearly independent and no three active vectors are linearly independent, the active set `I(w) = {j : |<w, u_j>| <= s}` spans a unique 2-plane `P_0` in `P_set`. Thus `m_{P_0}(w) = m(w)` and `m_P(w) <= |S_{P_0} intersect S_P| <= 1` for every `P != P_0`, so `sum_{P in P_set} phi_P(w) = phi_{P_0}(w) = phi(w)`.

Moreover, `sigma_{d-1}(E_s) = O(s^3)`: for each linearly independent triple `(u_i, u_j, u_k)`, let `W = span(u_i, u_j, u_k)` (`dim W = 3`). Any `w` in `Z(u_i, alpha) intersect Z(u_j, alpha) intersect Z(u_k, alpha)` satisfies `||proj_W(w)|| <= C_{ijk} s`. For `d = 3` and small `s`, this set is empty since `||proj_W(w)|| = ||w|| = 1`. For `d >= 4`, the marginal of `sigma_{d-1}` on the unit ball of `W = R^3` has density `c_d (1 - ||x||^2)^{(d-5)/2}`, which is bounded on `||x|| <= 1/2` (including `d = 4`, where the exponent is `-1/2`), so the measure of `{||proj_W(w)|| <= C_{ijk} s}` is `O(s^3)`.

Because `phi` and `sum_{P in P_set} phi_P` are uniformly bounded (by `n` and `n * |P_set|`, respectively), it follows that
`int_{S^{d-1}} phi(w) dsigma_{d-1}(w) = sum_{P in P_set} int_{S^{d-1}} phi_P(w) dsigma_{d-1}(w) + O(s^3)`.

Each term on the right-hand side is evaluated directly over all of `S^{d-1}` via radial projection onto `P = R^2`. The marginal density of `y = proj_P(w)` under `sigma_{d-1}` is `((d - 2) / (2 pi)) (1 - ||y||^2)^{(d-4)/2}` on the unit disk. Substituting `y = s z`, the integrand `max(m_P(s z) - 1, 0) (1 - s^2 ||z||^2)^{(d-4)/2}` is supported on a bounded disk `B(0, R_P)` independent of `s`, because any two distinct lines in `S_P` meet at the origin with positive angle. For `s R_P <= 1/2`, the density factor converges uniformly to 1 (including `d = 3`, where the exponent is `-1/2`). By dominated convergence,
`lim_{s -> 0+} s^{-2} int_{S^{d-1}} phi_P(w) dsigma_{d-1}(w) = ((d - 2) / (2 pi)) int_{R^2} max(m_P(z) - 1, 0) dz`.

To evaluate the planar integral for `k = k_P` unit normals with gaps `delta_1, ..., delta_k` (`sum delta_r = pi`), intersect with a large disk `B(0, R)` (`R > R_P`). Each strip `{|z . u_j| <= 1}` has area `4 R + O(1/R)` inside `B(0, R)`. Decomposing `B(0, R)` into `4k` sub-sectors of angles `gamma = delta_r / 2` (each `delta_r / 2` occurring 4 times by bisection and antipodal symmetry), the union inside one sub-sector is `{rho <= min(R, 1/sin(theta)) : 0 <= theta <= gamma}`, whose area is
`int_0^{arcsin(1/R)} (R^2 / 2) dtheta + int_{arcsin(1/R)}^gamma (1 / (2 sin^2(theta))) dtheta = R - (1/2) cot(gamma) + O(1/R)`.
Summing over all `4k` sub-sectors gives area `4 k R - 2 sum_{r=1}^k cot(delta_r / 2) + O(1/R)`. Subtracting from `4 k R + O(1/R)` and letting `R -> infinity` yields
`int_{R^2} max(m_P(z) - 1, 0) dz = 2 sum_{r=1}^k cot(delta_r / 2)`.

Combining all planes `P` in `P_set` gives the exact second-order asymptotic
`lim_{s -> 0+} s^{-2} (n sigma_{d-1}(Z(e_1, alpha)) - sigma_{d-1}(union_{j=1}^n Z(u_j, alpha))) = ((d - 2) / pi) sum_{P in P_set} sum_{r=1}^{k_P} cot(delta_{P,r} / 2)`.

For each `P` in `P_set`, since `f(x) = cot(x/2)` has `f''(x) = (1/2) csc^2(x/2) cot(x/2) > 0` on `(0, pi)`, `f` is strictly convex. Jensen's inequality gives
`sum_{r=1}^{k_P} cot(delta_{P,r} / 2) >= k_P cot(pi / (2 k_P))`,
with equality if and only if `delta_{P,r} = pi / k_P` for all `r`.

Next, define `g(x) = 2 cot(pi / (2x)) / (x - 1)` for `x >= 2`. With `t = pi / (2x)` in `(0, pi/4]`, we have `g(x) = 4 / s(t)` where `s(t) = (pi - 2t) tan(t) / t > 0`. Differentiating,
`s'(t) = (pi (2t - sin(2t)) - 4 t^2) / (2 t^2 cos^2(t))`.
Setting `u = 2t` in `(0, pi/2]` and using `sin(u) > u - u^3/6` for `u > 0` together with `pi^2 < 12`,
`pi (u - sin(u)) - u^2 < u^2 (pi u / 6 - 1) <= u^2 (pi^2 / 12 - 1) < 0`.
Hence `s'(t) < 0` on `(0, pi/4]`, so `g(x)` is strictly decreasing on `[2, infinity)` (with `g(2) = 2` and `lim_{x -> infinity} g(x) = 4/pi`).

Since every unordered pair `{i, j}` of distinct indices lies in a unique 2-plane `P` in `P_set`, we have `sum_{P in P_set} binom(k_P, 2) = binom(n, 2)`. Therefore,
`sum_{P in P_set} k_P cot(pi / (2 k_P)) = sum_{P in P_set} g(k_P) binom(k_P, 2) >= g(n) sum_{P in P_set} binom(k_P, 2) = g(n) binom(n, 2) = n cot(pi / (2n))`.
Because `g` is strictly decreasing, equality holds if and only if `k_P = n` for all `P` in `P_set`, i.e., `|P_set| = 1` (all vectors are coplanar). Together with the Jensen equality condition, equality holds if and only if `u` is orthogonally equivalent (up to individual sign flips) to `v`. This completes the proof.

## 4. Remark on Conjecture 3.1 at Small t

For `d = n >= 3`, the identical calculation for the standard Gaussian measure `gamma_n` (whose 2D marginal density on each 2-plane `P` is `(1 / (2 pi)) exp(-||y||^2 / 2)`) replaces `(n - 2)/pi` by `1/pi` (reflecting `E[||g||^{-2}] = 1/(n - 2)` for `g ~ N(0, I_n)`, `n >= 3`). Thus, for any correlation matrix `Sigma` realized by pairwise linearly independent unit vectors `u_1, ..., u_n` in `S^{n-1}`,
`P[M(Sigma) <= t] = n sqrt(2/pi) t - (t^2 / pi) sum_{P in P_set} sum_{r=1}^{k_P} cot(delta_{P,r} / 2) + o(t^2)`,
while configurations with `u_i = +-u_j` already lose at first order `O(t)`. Hence `P[M(Sigma) <= t]` is strictly maximized pointwise as `t -> 0+` by `Sigma^cos` (up to orthogonal transformation and sign flips of the `u_j`).

Numerical check (corrected the 1-digit typo noted in `GATE.md` for `n = 4`):
- `n = 3`: cos coefficient `-3 sqrt(3) / pi = -1.653987` (numerical at `t = 0.001`: `-1.65438`); identity coefficient `-6 / pi = -1.909859` (numerical: `-1.90975`).
- `n = 4`: cos coefficient `-4 (1 + sqrt(2)) / pi = -3.073872` (numerical at `t = 0.001`: `-3.07440`); identity coefficient `-12 / pi = -3.819719` (numerical: `-3.81822`).
- Large-`n` ratio: `Sigma^cos` gives `-(2/pi^2) n^2` while general position (or orthonormal `I_n`) gives `-(1/pi) n(n-1)`, so `Sigma^cos` beats general position by a factor of `2/pi` in the overlap loss.

## 5. What Remains Open

The general conjectures (Conjecture 3.1 and Conjecture 4.1) remain open:
1. Uniformity of `alpha_0` over `(S^{d-1})^n` in Theorem B.
2. Global optimality for intermediate `alpha` in `(0, pi/(2n))` with `d >= 3` and `n >= 3`.
3. Lean 4 formalisation of Theorems A and B has not yet been carried out.

## 6. Verification and Prior-Work Check

- Independent gate review: `.rct-incoming/gate-m5-kunisky-volumetric/GATE.md` (verdict PASS, 29 December 2026), after verifying all three mathematical repairs requested in the initial review.
- Source check: `arXiv:2605.02023` LaTeX source was inspected verbatim; Conjecture 3.1, Conjecture 4.1, Theorem 4.2, Proposition 2.1, and Theorem 2.2 match the source. Neither Theorem A nor Theorem B appears in `arXiv:2605.02023`.
- Prior-work search: web searches covering May to December 2026 found no subsequent proof or counterexample resolving the coplanar case, the small-alpha second-order theorem, or either conjecture.
- Note on numerical typo fix: the source report printed `-3.073812` for `-4(1 + sqrt(2))/pi`; corrected here to `-3.073872` as flagged in `GATE.md`.
- No Lean 4 formalisation exists yet. The proof and independent gate check were performed by AI agents; no human expert has reviewed this result.
