# Proof: Three-item reduction theorem and uniform c_2 >= 2 counterexample

Source: Thirumulanathan D, "On Deterministic Optimal Mechanisms in a Two-Item Setting for Distributions with Nondecreasing Density", arXiv:2608.22371v1 [cs.GT] (August 2026), published in Journal of Mathematical Economics, Vol. 127 (2026).

Verification status: part-solved (Edition v53.191; Lean 4 addendum v53.197). [Thirumulanathan.lean](Thirumulanathan.lean) ([axioms.txt](axioms.txt)) formally verifies the self-contained algebraic and threshold inequalities for the necessity counterexample polynomial and Case 2a sharp threshold (exit 0, all 11 `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`). DDT Theorem 1, measure-theoretic integration, convexity arguments, and Case 2b remain analytic.

## Setup

Three heterogeneous items are sold to a single buyer with additive valuations z = (z_1, z_2, z_3) drawn independently from densities f_i(z_i) = g_i(z_i - c_i) on [c_i, c_i + b_i] (and 0 elsewhere), where c_i >= 0, b_i > 0, and each g_i: [0, b_i] -> R_+ is strictly positive, nondecreasing, and continuously differentiable. Let D_12 = [c_1, c_1 + b_1] x [c_2, c_2 + b_2], D = D_12 x [c_3, c_3 + b_3], f_12(z_1, z_2) = f_1(z_1) f_2(z_2), and f = f_12 f_3.

We work with the Daskalakis-Deckelbaum-Tzamos (DDT) signed measure bar{mu}_n on D_n = prod_{i=1}^n [c_i, c_i + b_i] as in equations (1)-(3) of arXiv:2608.22371:
- Interior density: mu_n(z) = -(n + 1) f(z) - z . grad f(z) on D_n.
- Boundary density: mu_{s,n}(z) = (z . n_hat(z)) f(z) on partial D_n, where n_hat is the outer unit normal.
- Point mass: mu_{p,n}(c) = 1 at the bottom corner c = (c_1, ..., c_n).

By Theorem 1 of arXiv:2608.22371 (DDT 2017, Theorem 3), a mechanism with a finite menu |M| < infinity and constant allocation regions R_{q_hat, t_hat} is revenue-optimal if and only if bar{mu}_n|_{R_{q_hat, t_hat}} <=_{cvx(v(q_hat, t_hat))} 0 for every constant allocation region, meaning int_R u d(bar{mu}_n) <= 0 for all convex u: R -> R that are nondecreasing in coordinate i when q_hat_i = 0 (v_i = +1) and nonincreasing in coordinate i when q_hat_i = 1 (v_i = -1).

## Decomposition of bar{mu}_3

Let M*_12 be an optimal two-item mechanism for (z_1, z_2) ~ f_12 on D_12 with finite menu {(q_k, t_k)}_{k=0}^{K-1} and constant allocation regions R_k subseteq D_12, with direction vectors v_k^{(12)} in {-1, 0, 1}^2. Define the product 3D mechanism M_3 that sells item 3 at price c_3 and offers M*_12 for items 1 and 2. Its menu is {((q_k, 1), t_k + c_3)}_{k=0}^{K-1}, its constant allocation regions are R_tilde_k = R_k x [c_3, c_3 + b_3], and its direction vectors are v_k = (v_k^{(12)}, -1).

M_3 preserves incentive compatibility and individual rationality because the utility difference between menu items is independent of z_3 and z_3 - c_3 >= 0. Write bar{mu}_{12}^{no-pt} for bar{mu}_{12} minus the point mass delta_{(c_1, c_2)}. For z = (z_1, z_2, z_3) in D:
- mu_3(z) = mu_12(z_1, z_2) f_3(z_3) - f_12(z_1, z_2) (f_3(z_3) + z_3 f_3'(z_3)),
- mu_{s,3}(z) = mu_{s,12}(z_1, z_2) f_3(z_3) on (partial D_12) x [c_3, c_3 + b_3],
- mu_{s,3}(z_1, z_2, c_3 + b_3) = (c_3 + b_3) f_3(c_3 + b_3) f_12(z_1, z_2),
- mu_{s,3}(z_1, z_2, c_3) = -c_3 f_3(c_3) f_12(z_1, z_2),
- mu_{p,3}(c_1, c_2, c_3) = 1.

Edges and corners have zero (n - 1)-dimensional measure. For every k and every integrable u on R_tilde_k,
int_{R_tilde_k} u d(bar{mu}_3) = A_k(u) + B_k(u) + C_k(u),
where
- A_k(u) = int_{c_3}^{c_3 + b_3} [ int_{R_k} u(z_1, z_2, z_3) d(bar{mu}_{12}^{no-pt})(z_1, z_2) ] f_3(z_3) dz_3,
- B_k(u) = 1_{(c_1, c_2) in R_k} u(c_1, c_2, c_3),
- C_k(u) = int_{R_k} f_12(z_1, z_2) [ (c_3 + b_3) f_3(c_3 + b_3) u(z_1, z_2, c_3 + b_3) - c_3 f_3(c_3) u(z_1, z_2, c_3) - int_{c_3}^{c_3 + b_3} (f_3(z_3) + z_3 f_3'(z_3)) u(z_1, z_2, z_3) dz_3 ] dz_1 dz_2.

Since g_3 > 0 and g_3' >= 0 with z_3 >= c_3 >= 0, we have f_3(z_3) + z_3 f_3'(z_3) > 0 on [c_3, c_3 + b_3], and by the fundamental theorem of calculus,
int_{c_3}^{c_3 + b_3} (f_3(z_3) + z_3 f_3'(z_3)) dz_3 = (c_3 + b_3) f_3(c_3 + b_3) - c_3 f_3(c_3).

Because the constant functions +1 and -1 belong to cvx(v_k^{(12)}), optimality of M*_12 gives bar{mu}_{12}(R_k) = 0 for every k. Evaluating the decomposition at u = 1 gives C_k(1) = 0 and bar{mu}_3(R_tilde_k) = 0 for every k.

## Theorem (3D reduction for finite-menu 2D optima with an exclusion region)

Suppose g_1, g_2, g_3 are strictly positive, nondecreasing, and continuously differentiable on [0, b_i], and let M*_12 be an optimal mechanism for (z_1, z_2) ~ f_1 f_2 on D_12 with a finite menu. Assume that the constant allocation region R_0 containing (c_1, c_2) satisfies:
(a) q*_12(z_1, z_2) = (0, 0) on R_0 (so v_0^{(12)} = (1, 1)),
(b) P_12(R_0) = int_{R_0} f_12(z_1, z_2) dz_1 dz_2 > 0,
(c) R_0 does not intersect the upper boundary faces {z_1 = c_1 + b_1} or {z_2 = c_2 + b_2}.

Let m = g_1(0) g_2(0) > 0. Because R_0 = {z : q_k . z <= t_k for all k} is convex, downward-closed, and of positive measure, it contains an interior point (c_1 + a_1, c_2 + a_2) with a_1, a_2 > 0; choosing any 0 < delta < min(a_1, a_2) ensures [c_1, c_1 + delta] x [c_2, c_2 + delta] subseteq R_0 with strict inequalities q_k . z < t_k for every distinct k with q_k != (0, 0).

Then the product mechanism M_3 (sell item 3 at price c_3, and items 1 and 2 via M*_12) is optimal for the three-item problem whenever:
- c_3 >= 1 / (P_12(R_0) g_3(0)), if P_12(R_0) >= 1/3; or
- c_3 > (1 / g_3(0)) * max(16 / (m delta^2), 1024 / (81 m^3 delta^6)), for any P_12(R_0) > 0.

## Proof

Step 1: Non-origin regions ((c_1, c_2) not in R_k).
Let u in cvx(v_k^{(12)}, -1) on R_tilde_k. Then B_k(u) = 0 and bar{mu}_{12}^{no-pt}|_{R_k} = bar{mu}_{12}|_{R_k}. For each fixed z_3, the slice u(., ., z_3) belongs to cvx(v_k^{(12)}), so Theorem 1 applied to M*_12 gives int_{R_k} u(., ., z_3) d(bar{mu}_{12}) <= 0. Since f_3 >= 0, A_k(u) <= 0.

Since u(z_1, z_2, .) is nonincreasing in z_3, u(z_1, z_2, z_3) >= u(z_1, z_2, c_3 + b_3) for all z_3 in [c_3, c_3 + b_3]. Using f_3 + z_3 f_3' > 0, the bracket inside C_k(u) is at most
c_3 f_3(c_3) (u(z_1, z_2, c_3 + b_3) - u(z_1, z_2, c_3)) <= 0.
Hence C_k(u) <= 0 and int_{R_tilde_k} u d(bar{mu}_3) <= 0 for all c_3 >= 0 (including for randomized allocations q_k in [0, 1]^2).

Step 2: Origin region R_0 containing (c_1, c_2).
Let u in cvx(1, 1, -1) on R_tilde_0. Because bar{mu}_3(R_tilde_0) = 0, replacing u by u - u(c_1, c_2, c_3 + b_3) preserves int_{R_tilde_0} u d(bar{mu}_3); assume u(c_1, c_2, c_3 + b_3) = 0. By monotonicity, u >= 0 on R_tilde_0.

By assumption (c), the only boundary faces of partial D_12 that R_0 can meet are {z_1 = c_1} and {z_2 = c_2}, where mu_{s,12} = -c_i f_12 <= 0. In the interior, since g_1, g_2 > 0 and g_1', g_2' >= 0, mu_12 = -3 f_12 - z_1 d_1 f_12 - z_2 d_2 f_12 <= -3 f_12. Thus bar{mu}_{12}^{no-pt}|_{R_0} <= -3 f_12 dz_1 dz_2.

Define v(z_1, z_2) = u(z_1, z_2, c_3 + b_3) and w(z_1, z_2) = u(z_1, z_2, c_3). Then v is convex, nondecreasing, v >= 0, v(c_1, c_2) = 0, and u(z_1, z_2, z_3) >= v(z_1, z_2). Hence:
- A_0(u) <= -3 int_{R_0} v f_12 dz_1 dz_2,
- B_0(u) = w(c_1, c_2) >= 0,
- C_0(u) <= -c_3 f_3(c_3) int_{R_0} (w - v) f_12 dz_1 dz_2.

Case 2a (P_12(R_0) >= 1/3 and c_3 >= alpha := 1 / (P_12(R_0) g_3(0))).
Here f_3(c_3) = g_3(0) and alpha f_3(c_3) = 1 / P_12(R_0) <= 3. Splitting C_0(u) at alpha:
- -(c_3 - alpha) f_3(c_3) int_{R_0} (w - v) f_12 <= 0 since c_3 >= alpha and w >= v.
- Since w is nondecreasing, w >= w(c_1, c_2) = B_0(u), so B_0(u) - alpha f_3(c_3) int_{R_0} w f_12 <= B_0(u)(1 - alpha f_3(c_3) P_12(R_0)) = 0.
- A_0(u) + alpha f_3(c_3) int_{R_0} v f_12 <= (alpha f_3(c_3) - 3) int_{R_0} v f_12 <= 0.
Summing yields int_{R_tilde_0} u d(bar{mu}_3) <= 0.

Specialization check: for z_1, z_2 ~ Unif[0, 1] and z_3 ~ Unif[c_3, c_3 + 1], the optimal 2D exclusion region Z_12 has P_12(Z_12) = 1/3 and does not meet z_1 = 1 or z_2 = 1. With g_3(0) = 1, Case 2a gives c_3 >= 3, matching Theorem 8 of arXiv:2608.22371.

Case 2b (any P_12(R_0) > 0).
If w(c_1, c_2) = 0, then B_0(u) = 0 and A_0(u), C_0(u) <= 0. Otherwise normalize w(c_1, c_2) = 1 by positive homogeneity. Since w >= max(1, v), w - v >= (1 - v)_+. Setting lambda = c_3 g_3(0), we get
int_{R_tilde_0} u d(bar{mu}_3) <= 1 - J(v),   where   J(v) = int_{R_0} (3 v + lambda (1 - v)_+) f_12 dz_1 dz_2.

Assume for contradiction that J(v) <= 1 while lambda > max(16 / (m delta^2), 1024 / (81 m^3 delta^6)). Let S = {(z_1, z_2) in [c_1, c_1 + delta] x [c_2, c_2 + delta] : v(z_1, z_2) < 1/2}. Then (lambda / 2) P_12(S) <= J(v) <= 1, so P_12(S) <= 2 / lambda.

Let t_1 = sup{x in [0, delta] : (c_1 + x, c_2) in S} and t_2 = sup{y in [0, delta] : (c_1, c_2 + y) in S}. Since S is convex and contains (c_1, c_2), and f_12 >= m = g_1(0) g_2(0) > 0, the triangle bound yields
(m / 2) t_1 t_2 <= P_12(S) <= 2 / lambda,   so   t_1 t_2 <= 4 / (m lambda).

From lambda > 16 / (m delta^2), min(t_1, t_2) <= 2 / sqrt(m lambda) < delta / 2. Assume WLOG t_1 <= 2 / sqrt(m lambda) < delta / 2. For any eps in (0, delta / 2 - t_1), v(c_1 + t_1 + eps, c_2) >= 1/2, so convexity from (c_1, c_2) with v(c_1, c_2) = 0 and monotonicity in z_2 give
v(c_1 + x, c_2 + y) >= x / (2 (t_1 + eps))   on   [c_1 + t_1 + eps, c_1 + delta] x [c_2, c_2 + delta] subseteq R_0.
Integrating gives
J(v) >= (3 m delta / 4) (delta^2 - (t_1 + eps)^2) / (t_1 + eps).
If t_1 = 0, the right-hand side diverges as eps -> 0^+. If t_1 > 0, letting eps -> 0^+ and using delta^2 - t_1^2 > (3 / 4) delta^2 and t_1 <= 2 / sqrt(m lambda) yields
J(v) >= (9 / 32) m^{3/2} delta^3 sqrt(lambda) > 1
under lambda > 1024 / (81 m^3 delta^6), contradicting J(v) <= 1.

Therefore int_{R_tilde_0} u d(bar{mu}_3) <= 0, and by Theorem 1, M_3 is optimal.

## Exact necessity counterexample (c_1 = 0, c_2 >= 2)

Consider z_1 ~ Unif[0, 1], z_2 ~ Unif[c_2, c_2 + 1], z_3 ~ Unif[c_3, c_3 + 1] with any c_2 >= 2 and any c_3 >= 0. By Theorem 4 of arXiv:2608.22371, M*_12 sells item 1 at 1/2 and item 2 at c_2, so q*_12(c_1, c_2) = (0, 1) rather than (0, 0).

Compare:
- Menu A (product mechanism): sell item 1 at 1/2, item 2 at c_2, item 3 at c_3. Expected revenue: c_2 + c_3 + 1/4.
- Menu B (small bundle markup eps in (0, 1/2)): offer (0, 0, 0) at 0, (0, 1, 1) at c_2 + c_3 + eps, and (1, 1, 1) at 1/2 + c_2 + c_3 + eps.

Writing x = z_2 - c_2 ~ Unif[0, 1] and y = z_3 - c_3 ~ Unif[0, 1]:
- For z_1 < 1/2 (probability 1/2), P(x + y < eps) = eps^2 / 2, giving change (1/2) (eps (1 - eps^2 / 2) - (c_2 + c_3) eps^2 / 2).
- For z_1 >= 1/2 (probability 1/2), w = z_1 - 1/2 ~ Unif[0, 1/2], P(w + x + y < eps) = eps^3 / 3 for eps <= 1/2, giving change (1/2) (eps (1 - eps^3 / 3) - (1/2 + c_2 + c_3) eps^3 / 3).

Summing gives the exact closed-form identity:
E[Rev_B] - E[Rev_A] = eps - ((c_2 + c_3) / 4) eps^2 - ((2 c_2 + 2 c_3 + 4) / 12) eps^3 - (1 / 6) eps^4.

As eps -> 0^+, the linear term +eps dominates, so Menu B strictly beats Menu A for every c_2 >= 2 and every c_3 >= 0. At (c_2 = 3, c_3 = 10, eps = 0.05), the exact gain is +0.041561.

## Scope limits

1. Finite-menu assumption: the proof applies Theorem 1 of arXiv:2608.22371 (DDT Theorem 3), which requires |M*_12| < infinity. Arbitrary infinite-menu optimal 2D mechanisms are not covered.
2. Upper-face exclusion condition (c): R_0 is assumed not to intersect {z_1 = c_1 + b_1} or {z_2 = c_2 + b_2}.
3. Non-sharp constant in Case 2b: the explicit bound is finite and rigorous, though not sharp (on Unif[0, 1]^2 with delta = (4 - sqrt(2)) / 6, Case 2b yields 1973.18 compared to Case 2a's sharp 3).
4. Formalization: [Thirumulanathan.lean](Thirumulanathan.lean) ([axioms.txt](axioms.txt), sha256 `2c1ae8a45c642ec91ceb63bfb84c8e3dd7cdfb05b918d0112f7455e4326a538a`, exit 0, zero forbidden tokens, all 11 `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`) formalizes the necessity counterexample polynomial (`revGain_eq_branches`, exact value `39899/960000` at `c_2 = 3, c_3 = 10, eps = 1/20`, strict positivity for all `c_2 >= 2, c_3 >= 0`) and the Case 2a sharp threshold `1 / (P g)` (recovering `c_3 >= 3`). Note that `revGain_factor` and `revGain_instance_3_10_bound` do not carry `#print axioms` lines in the file; both reside in the same clean file with no forbidden tokens. DDT Theorem 1, measure-theoretic integration, convexity arguments, and Case 2b (`0 < P_12(R_0) < 1/3`) remain analytic.
