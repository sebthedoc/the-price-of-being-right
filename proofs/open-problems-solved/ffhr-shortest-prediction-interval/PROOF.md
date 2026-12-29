# Report on Fissler, Frongillo, Hlavinova, and Rudloff (2021), Remark 4.17

## 1. Verbatim Statement and Literature Status (through 30 Dec 2026)

Source: Tobias Fissler, Rafael Frongillo, Jana Hlavinova, and Birgit Rudloff, "Forecast evaluation of quantiles, prediction intervals, and other set-valued functionals", Electronic Journal of Statistics 15(1), 1034-1084 (2021), arXiv:1910.07912v2.

Exact location: Section 4.4 ("Shortest prediction intervals"), page 27 of arXiv:1910.07912v2.

Verbatim text of Remark 4.17:

> Remark 4.17. The classes M specified in (i) and (ii) of Theorem 4.16 are not contained in M_{alpha,inc}, which makes it hard to thoroughly compare the results of Theorem 4.16 with Theorem 4.2. The elicitability of SI_alpha on M_{alpha,inc} remains an open problem, though we conjecture a negative result.
> This should also be compared with the discussion of Brehmer and Gneiting (2020, Condition 3.7 and Theorem 3.8). The class considered in their Theorem 3.8 is also not contained in M_{alpha,inc}. In particular, they also leave open the problem of elicitability on classes of distributions with strictly positive Lebesgue densities.

Status check through 30 Dec 2026:
- arXiv:1910.07912 was accessed and read directly (version v2, 2309 extracted lines).
- Web searches covering 2021 to 2026 across arXiv, Project Euclid (EJS and Bernoulli), ResearchGate, and Zenodo confirm that no subsequent publication explicitly resolves the full unrestricted selective elicitability question for SI_alpha on M_{alpha,inc} or on the class of strictly positive Lebesgue densities.
- The companion paper Brehmer and Gneiting (2021, Bernoulli 27(3), 1993-2010; arXiv:2007.05709) proves non-elicitability of SI_alpha (Theorem 3.8) for classes containing the location-scale family and finite mixtures of a distribution satisfying Condition 3.7, which requires a flat gap F(b) = F(b + epsilon) and a strict length jump len(SI_beta(F)) > len(SI_alpha(F)) + epsilon/2 for beta < alpha. Note on notation: Brehmer and Gneiting (2021) parameterize SI_alpha by miscoverage 1 - alpha (coverage F([a, b]) >= 1 - alpha), whereas Fissler et al. (2021) and this report parameterize SI_alpha by coverage alpha (coverage F([a, b]) >= alpha).
- The Zenodo / Palomar / Hexagon Math search returned no record linking arXiv:1910.07912 or Remark 4.17 to a solved proof entry.
- Note on the arXiv API: HTTPS query to export.arxiv.org returned an empty body in this environment, so status verification relied on the direct arXiv PDF fetch and web search.

## 2. Preliminaries and Structural Properties of M_{alpha,inc}

Recall from Section 4.1 (equations (4.1)-(4.2)) that for alpha in (0, 1], a Borel probability distribution F in M_0 belongs to M_{alpha,inc} if and only if:
- (4.1) #q_alpha(F) = #q_{1-alpha}(F) = 1, and
- (4.2) for all a in R with F(a-) < 1 - alpha: #q_{alpha + F(a-)}(F) > 1 implies q_{F(a-)}(F) = {a}.

Define the following nested convex subclasses of M_{alpha,inc}:
- M_+^{C^infty}: Borel probability distributions on R admitting a strictly positive, bounded, infinitely differentiable (C^infty) Lebesgue density f : R -> (0, inf) with all moments finite.
- M_{inc,cont}: continuous, strictly increasing distribution functions on R.

Clearly M_+^{C^infty} subset M_{inc,cont} subset M_{alpha,inc} for all alpha in (0, 1], and both M_+^{C^infty} and M_{inc,cont} are convex.

Proposition 1 (Non-convexity of M_{alpha,inc}).
For alpha = 1/2, the class M_{1/2,inc} is not closed under convex combinations.

Proof. Define two continuous piecewise-linear CDFs:
- F_0(x) = 0 for x <= -1; (x+1)/4 for x in [-1, 0]; 1/4 for x in [0, 1]; 1/4 + (x-1)/4 for x in [1, 4]; 1 for x >= 4.
- F_1(x) = 0 for x <= -3; (x+3)/4 for x in [-3, 0]; 3/4 for x in [0, 1]; 3/4 + (x-1)/4 for x in [1, 2]; 1 for x >= 2.

For F_0, the only non-singleton quantile level in (0, 1) is 1/4 (with q_{1/4}(F_0) = [0, 1]). Thus #q_{1/2}(F_0) = 1 (at x = 2), and for a in [0, 1] with F_0(a-) = 1/4 we have alpha + F_0(a-) = 3/4, where q_{3/4}(F_0) = {3} is a singleton. Hence F_0 in M_{1/2,inc}.
For F_1, the only non-singleton quantile level in (0, 1) is 3/4 (with q_{3/4}(F_1) = [0, 1]). Thus #q_{1/2}(F_1) = 1 (at x = -1), and q_{1/4}(F_1) = {-2} is a singleton. Hence F_1 in M_{1/2,inc}.
However, F_{1/2} = (F_0 + F_1)/2 satisfies F_{1/2}(x) = 1/2 = alpha for all x in [0, 1], so q_{1/2}(F_{1/2}) = [0, 1], violating (4.1). Thus F_{1/2} is not in M_{1/2,inc}. (Verified with exact rationals in Check 1.)

Remark on Theorem 4.16(i).
In the proof of Theorem 4.16(i), G_1 = U[0, 1], G_2 = U[1, 2], G_3 = U[3, 1 + 2/alpha], and F_0 = alpha G_1 + (1 - alpha) G_3. Here F_0(1) = F_0(3) = alpha, so [1, 3] subset q_alpha(F_0), violating (4.1) for every alpha in (0, 1). (Verified in Check 2.)

Proposition 2 (Selective CxLS* on M_{cont} and length continuity on M_{alpha,inc} cap M_{cont}).
Let alpha in (0, 1).
(a) On M_{cont} (and hence on M_{inc,cont} and M_+^{C^infty}), SI_alpha satisfies the selective CxLS* property (Definition 3.1(ii)): if F_0, F_1 in M_{cont}, lambda in (0, 1), F_lambda = (1 - lambda) F_0 + lambda F_1, and SI_alpha(F_0) cap SI_alpha(F_1) is non-empty, then SI_alpha(F_0) cap SI_alpha(F_1) = SI_alpha(F_lambda). (This property is established in Brehmer and Gneiting 2021, Proposition 3.4(ii), p. 1999.)
(b) For any F_0, F_1 in M_{alpha,inc} cap M_{cont} with F_lambda = (1 - lambda) F_0 + lambda F_1, the optimal interval length is continuous from the right at lambda = 0: lim_{lambda -> 0+} len(SI_alpha(F_lambda)) = len(SI_alpha(F_0)).

Proof.
(a) Let I = [a, b] in SI_alpha(F_0) cap SI_alpha(F_1), and set L = b - a. By continuity of F_0 and F_1, F_0(I) = F_1(I) = alpha, hence F_lambda(I) = alpha. For any interval J with |J| < L, we have F_0(J) < alpha and F_1(J) < alpha, so F_lambda(J) < alpha. Therefore the minimal alpha-interval length for F_lambda is L and I in SI_alpha(F_lambda). For any interval J with |J| = L, F_0(J) <= alpha and F_1(J) <= alpha, so F_lambda(J) = alpha if and only if F_0(J) = alpha and F_1(J) = alpha, i.e., J in SI_alpha(F_0) cap SI_alpha(F_1).
(b) Fix [a, b] in SI_alpha(F_0) and any delta > 0. By continuity, F_0([a, b]) = alpha, so 0 <= F_0(a) <= 1 - alpha. If both F_0(a - delta) = F_0(a) and F_0(b + delta) = F_0(b), then three cases exhaust the range: if F_0(a) = 0, then [b, b + delta] subseteq q_alpha(F_0), violating #q_alpha(F_0) = 1 in (4.1); if 0 < F_0(a) < 1 - alpha, then both q_{F_0(a)}(F_0) and q_{F_0(a) + alpha}(F_0) have cardinality greater than 1, violating (4.2); and at the attainable upper boundary F_0(a) = 1 - alpha, we have [a - delta, a] subseteq q_{1-alpha}(F_0), violating #q_{1-alpha}(F_0) = 1 in (4.1). Hence F_0([a - delta, b + delta]) > alpha strictly. For all sufficiently small lambda > 0, F_lambda([a - delta, b + delta]) > alpha, so len(SI_alpha(F_lambda)) <= (b - a) + 2 delta. Since delta > 0 is arbitrary, limsup_{lambda -> 0+} len(SI_alpha(F_lambda)) <= len(SI_alpha(F_0)). For the lower bound, take a sequence lambda_n -> 0+ and [a_n, b_n] in SI_alpha(F_{lambda_n}) with b_n - a_n = L_n. By tightness of F_0 and F_1, the sequence (a_n, b_n) is bounded; passing to a convergent subsequence (a_n, b_n) -> (a*, b*) and using continuity of F_0, F_1 gives F_0([a*, b*]) = lim F_{lambda_n}([a_n, b_n]) >= alpha, so b* - a* >= len(SI_alpha(F_0)).

Consequence: Proposition 2 explains structurally why the exact discontinuity arguments of Theorem 4.16(i) and Brehmer and Gneiting (2021, Theorem 3.8) cannot be transferred directly to M_{alpha,inc} cap M_{cont} or to M_+^{C^infty}.

## 3. Main Negative Results

### 3.1. Exhaustive Non-Elicitability on M_{alpha,inc} (Unconditional, No Regularity Assumption)

Theorem 1.
For every alpha in (0, 1), the shortest alpha-prediction interval functional SI_alpha is not exhaustively elicitable (with M-finite scores) on M_+^{C^infty}, and hence not exhaustively elicitable (with M-finite scores) on any class M containing M_+^{C^infty}. In particular, SI_alpha is not exhaustively elicitable on M_{inc,cont} or on M_{alpha,inc}.

Proof.
Because any strictly M-consistent exhaustive scoring function restricts to a strictly M_+^{C^infty}-consistent exhaustive scoring function, it suffices to prove the claim on M_+^{C^infty}.
By Proposition 2(a), SI_alpha satisfies the selective CxLS* property on M_+^{C^infty}.
We verify the proper-subset property (Definition 3.4) on M_+^{C^infty}. Define h : R -> R by h(t) = 0 for t <= 0 and h(t) = t exp(-1/t) for t > 0. Then h is C^infty on R, strictly increasing on (0, inf) since h'(t) = (1 + 1/t) exp(-1/t) > 0 for t > 0, and satisfies h(t) >= t/e for t >= 1. Hence I_tail := int_0^inf exp(-h(t)) dt is finite.
Set R = I_tail * (1 + alpha) / (1 - alpha) > 0, Z = 2R + 2 I_tail, c = 1/Z, and define the density
  f(x) = c exp(-h(|x| - R)).
Then f is C^infty, strictly positive everywhere, bounded by c, symmetric, unimodal, and integrates to 1 with all moments finite, so F in M_+^{C^infty}.
The plateau mass on [-R, R] is 2 R c = (1 + alpha) / 2 in (alpha, 1). Set L = alpha / c < 2R. Every interval [a, a + L] contained in [-R, R] has F-mass L c = alpha. Any interval of length <= L not contained in [-R, R] intersects {x : |x| > R} in a set of positive Lebesgue measure where f(x) < c strictly, and therefore has F-mass strictly less than alpha. Consequently,
  SI_alpha(F) = { [a, a + L] : a in [-R, R - L] },
which is uncountably infinite.
Now let G = N(0, sigma^2) with sigma = L / (2 z_{(1+alpha)/2}), where z_{(1+alpha)/2} = Phi^{-1}((1 + alpha) / 2). Then G in M_+^{C^infty} and, because the Gaussian density is strictly unimodal and symmetric, SI_alpha(G) = {[-L/2, L/2]}.
Since L < 2R, we have -R < -L/2 and -L/2 + L = L/2 < R, so
  empty != SI_alpha(G) proper-subset SI_alpha(F).
Because M_+^{C^infty} is convex, (1 - lambda) F + lambda G in M_+^{C^infty} for all lambda in (0, 1). Thus SI_alpha satisfies both the proper-subset property and selective CxLS* on M_+^{C^infty}. By Theorem 3.5 of Fissler et al. (2021), SI_alpha is not exhaustively elicitable (with M-finite scores) on M_+^{C^infty}, and therefore not on M_{inc,cont} or M_{alpha,inc}.

Note on alpha = 1: On M_{1,inc}, #q_0(F) = #q_1(F) = 1, so SI_1 is singleton-valued; Proposition 4.13 and Remark 4.14 of Fissler et al. (2021) cover that case (positive with non-M-finite scores, negative for M-finite scores on classes containing distributions where ess inf / ess sup fail finite-score elicitability).

Numerical verification (Check 3): Verified for alpha in {0.1, 0.25, 0.5, 0.75, 0.9, 0.95} with Simpson quadrature and 60-digit Decimal arithmetic for the Gaussian witness.

### 3.2. Non-Existence of C^2 Selective Scoring Functions on M_{alpha,inc}

Let U_o = {(a, b) in R^2 : a < b}. We say that a selective scoring function S : U x R -> R is expected-C^2 on M_+^{C^infty} if S is M_+^{C^infty}-finite and for every F in M_+^{C^infty}, the expected score map (a, b) -> S_bar(a, b; F) = int_R S(a, b; y) f(y) dy is twice continuously differentiable on U_o. Note that this does NOT require S(a, b; y) itself to be differentiable in (a, b) or y (for comparison, the Winkler score is piecewise linear with kinks at y = a and y = b, yet its expectation is C^2 on U_o for every F in M_+^{C^infty}).

Theorem 2.
For every alpha in (0, 1), there is no expected-C^2 strictly M_+^{C^infty}-consistent selective scoring function for SI_alpha. Consequently, there is no expected-C^2 strictly M-consistent selective scoring function for SI_alpha on any class M containing M_+^{C^infty}, in particular on M_{inc,cont} or on M_{alpha,inc}.

Proof.
Assume for a contradiction that S is an expected-C^2 strictly M_+^{C^infty}-consistent selective scoring function for SI_alpha.
Let V_0 = {h in C_c^infty(R) : int_R h(y) dy = 0}. For any h in V_0 and any F_0 in M_+^{C^infty} whose density f_0 is bounded below by a positive constant on the compact support of h, there exists t_0 > 0 such that F_t := F_0 + t h belongs to M_+^{C^infty} for all |t| <= t_0. Because F_t is a convex combination of F_{-t_0} and F_{t_0}, linearity of expectation yields
  S_bar(a, b; F_t) = S_bar(a, b; F_0) + t L(a, b)[h],
where L(a, b)[h] := (S_bar(a, b; F_{t_0}) - S_bar(a, b; F_{-t_0})) / (2 t_0) = int_R S(a, b; y) h(y) dy is independent of F_0 and t_0, linear in h on V_0, and C^2 in (a, b) on U_o for every fixed h in V_0.

Step 1 (Local invariance of SI_alpha).
Fix any (a_0, b_0) in U_o and set L_0 = b_0 - a_0 > 0, mu = (a_0 + b_0)/2, sigma = L_0 / (2 z_{(1+alpha)/2}), and let F_0 = N(mu, sigma^2) in M_+^{C^infty}. Then:
- F_0([a_0, b_0]) = alpha,
- f_0(a_0) = f_0(b_0) > 0,
- f_0'(a_0) > 0 > f_0'(b_0), so f_0'(b_0) - f_0'(a_0) < 0 strictly,
- g_0(a) := F_0([a, a + L_0]) is strictly increasing on (-inf, a_0] and strictly decreasing on [a_0, inf).

Take any h in V_0 satisfying the two linear constraints
  int_{a_0}^{b_0} h(y) dy = 0   and   h(a_0) = h(b_0).
Let f_t = f_0 + t h and g_t(a) = F_t([a, a + L_0]). Then g_t(a_0) = alpha, g_t'(a_0) = f_t(b_0) - f_t(a_0) = 0, and g_t''(a_0) = (f_0'(b_0) - f_0'(a_0)) + t (h'(b_0) - h'(a_0)). Since f_0'(b_0) - f_0'(a_0) < 0, there exist delta > 0 and t_1 > 0 such that g_t''(a) < 0 for all |t| <= t_1 and all a in [a_0 - delta, a_0 + delta]. Thus g_t(a) < g_t(a_0) = alpha for all a in [a_0 - delta, a_0 + delta] \ {a_0}.
Outside that neighborhood, eta := alpha - max(g_0(a_0 - delta), g_0(a_0 + delta)) > 0, and |g_t(a) - g_0(a)| <= |t| ||h||_{L^1} for all a in R. Hence for |t| < min(t_1, eta / (||h||_{L^1} + 1)) (and small enough that f_t > 0 everywhere), we have F_t in M_+^{C^infty} and F_t([a, a + L_0]) < alpha for all a != a_0. Because f_t > 0 everywhere, every interval of length strictly less than L_0 can be extended to an interval of length L_0 with strictly larger F_t-mass, hence has mass strictly less than alpha. Therefore SI_alpha(F_t) = {(a_0, b_0)} for all sufficiently small |t|.

Step 2 (First-order optimality and finite-codimension representation).
By consistency of S, for all sufficiently small |t|, (a_0, b_0) minimizes (a, b) -> S_bar(a, b; F_t) on U_o. Since S_bar(·, ·; F_t) is C^2 on U_o, we have d_a S_bar(a_0, b_0; F_t) = 0 and d_b S_bar(a_0, b_0; F_t) = 0. Differentiating in t at t = 0 yields
  d_a L(a_0, b_0)[h] = 0   and   d_b L(a_0, b_0)[h] = 0
for all h in V_0 with int_{a_0}^{b_0} h = 0 and h(a_0) - h(b_0) = 0.
Since the two linear functionals h -> int_a^b h and h -> h(a) - h(b) are linearly independent on V_0 (for any a < b), there exist unique scalars c_1(a, b), c_2(a, b), d_1(a, b), d_2(a, b) in R such that for all (a, b) in U_o and all h in V_0:
  d_a L(a, b)[h] = c_1(a, b) int_a^b h + c_2(a, b) (h(a) - h(b)),
  d_b L(a, b)[h] = d_1(a, b) int_a^b h + d_2(a, b) (h(a) - h(b)).

Step 3 (C^1 regularity of coefficients).
Fix (a_0, b_0) in U_o. Pick two fixed functions h_1, h_2 in V_0 such that h_1 vanishes in a neighborhood of {a_0, b_0} with int_{a_0}^{b_0} h_1 = 1, and h_2 satisfies int_{a_0}^{b_0} h_2 = 0, h_2(a_0) = 1, h_2(b_0) = 0 (each adjusted on a compact set disjoint from [a_0 - 1, b_0 + 1] to satisfy int_R h_i = 0). Then the 2x2 matrix
  M(a, b) = [[int_a^b h_1, h_1(a) - h_1(b)], [int_a^b h_2, h_2(a) - h_2(b)]]
equals the identity at (a_0, b_0) and is C^infty in (a, b). Hence M(a, b) is invertible with C^infty inverse on a neighborhood W of (a_0, b_0). Since d_a L(a, b)[h_i] and d_b L(a, b)[h_i] are C^1 on U_o, solving M(a, b) (c_1, c_2)^T = (d_a L[h_1], d_a L[h_2])^T and similarly for (d_1, d_2)^T proves that c_1, c_2, d_1, d_2 are C^1 on W, hence C^1 on all of U_o.

Step 4 (Clairaut cancellation).
For any fixed h in V_0 and any (a, b) in U_o, since L(a, b)[h] is C^2 on U_o, Clairaut's theorem gives d_b d_a L(a, b)[h] = d_a d_b L(a, b)[h]. Computing both sides:
  d_b d_a L(a, b)[h] = (d_b c_1) int_a^b h + c_1 h(b) + (d_b c_2)(h(a) - h(b)) - c_2 h'(b),
  d_a d_b L(a, b)[h] = (d_a d_1) int_a^b h - d_1 h(a) + (d_a d_2)(h(a) - h(b)) + d_2 h'(a).
Because a < b, the five linear functionals h -> (int_a^b h, h(a), h(b), h'(a), h'(b)) are linearly independent on V_0 (we can localize smooth bumps around an interior point of (a, b), around a, and around b, and compensate with a bump outside [a, b] to enforce int_R h = 0). Equating coefficients on all of U_o gives:
- from h'(b): -c_2(a, b) = 0, so c_2 = 0 identically;
- from h'(a): d_2(a, b) = 0, so d_2 = 0 identically;
- from h(b) (using c_2 = d_2 = 0): c_1(a, b) = 0, so c_1 = 0 identically;
- from h(a) (using c_2 = d_2 = 0): -d_1(a, b) = 0, so d_1 = 0 identically.

Hence d_a L(a, b)[h] = d_b L(a, b)[h] = 0 for all (a, b) in U_o and all h in V_0. Since U_o is connected, L(a, b)[h] is independent of (a, b) on U_o for every h in V_0.

Step 5 (Contradiction with strict consistency).
Choose F_0 = N(0, sigma^2) with SI_alpha(F_0) = {(a_0, b_0)} as above, and choose h in V_0 such that int_{a_0}^{b_0} h(y) dy < 0. For sufficiently small t > 0, F_t = F_0 + t h lies in M_+^{C^infty} and satisfies F_t([a_0, b_0]) = alpha + t int_{a_0}^{b_0} h < alpha, so (a_0, b_0) is not in SI_alpha(F_t). By Lemma 4.15, SI_alpha(F_t) is non-empty; pick (a_t, b_t) in SI_alpha(F_t). Since (a_t, b_t) != (a_0, b_0), strict M_+^{C^infty}-consistency gives:
  S_bar(a_t, b_t; F_0) - S_bar(a_0, b_0; F_0) > 0,
  S_bar(a_t, b_t; F_t) - S_bar(a_0, b_0; F_t) < 0.
This contradicts
  S_bar(a_t, b_t; F_t) - S_bar(a_0, b_0; F_t) = S_bar(a_t, b_t; F_0) - S_bar(a_0, b_0; F_0) + t (L(a_t, b_t)[h] - L(a_0, b_0)[h]) = S_bar(a_t, b_t; F_0) - S_bar(a_0, b_0; F_0).

(Verified numerically and algebraically in Checks 6 and 7.)

Note on the style of Theorem 2: This result directly parallels Propositions 4.10 and 4.12 of Fissler et al. (2021), which rule out twice continuously differentiable expected scores for prediction intervals with a specified endpoint or midpoint.

## 4. Positive Subclass and Fiber-Wise Elicitability Results

### 4.1. Symmetric Strictly Unimodal Subclass

Proposition 3.
Let M_{sym,uni} be the subclass of M_{inc,cont} consisting of distributions with a symmetric, strictly unimodal Lebesgue density (meaning u -> f(m + u) is strictly decreasing on [0, infty) around the symmetry center m). For every alpha in (0, 1) and every F in M_{sym,uni}, SI_alpha(F) = ET_alpha(F) = {(q_{(1-alpha)/2}(F), q_{(1+alpha)/2}(F))}. Consequently, SI_alpha is selectively elicitable on M_{sym,uni} (without any smoothness restriction on the score) via the Winkler interval score
  S_W((a, b), y) = (b - a) + (2 / (1 - alpha)) ((a - y) 1{y < a} + (y - b) 1{y > b}),
provided the class is restricted to distributions with finite first moment (or via any sum of strictly consistent bounded-g quantile scores for q_{(1-alpha)/2} and q_{(1+alpha)/2} with no moment assumption). Note that strict unimodality is necessary (cf. Brehmer and Gneiting 2021, Section 3.3, p. 1998): without it, the flat-topped symmetric density F of Theorem 1 gives a counterexample with SI_alpha(F) != ET_alpha(F) and Winkler score gap E_F[S_W((-R, -R + L), Y)] - E_F[S_W((-L/2, L/2), Y)] = (1 - alpha)/(8 c) = I_tail/2 = 0.844681995193463 > 0.

Numerical verification (Check 5): Verified for N(0, 1) at alpha = 0.8 in 60-digit Decimal arithmetic.

### 4.2. Fiber-Wise Elicitability Given the Lower Endpoint

Proposition 4.
For any fixed a in R, any alpha in (0, 1), and any strictly increasing C^1 function g : R -> R, the scoring function
  S_a(b, y) = 1{y in [a, b]} (g(b) - g(y)) - alpha (g(b) - g(a))
(for b >= a) is strictly consistent for b = Gamma_alpha(F)(a) on {F in M_{inc,cont} : F(a) < 1 - alpha} whenever g(Y) is F-integrable (and in fact without any moment condition on g(Y), since S_a(b, y) is bounded on R for fixed a <= b). In particular, for g(t) = t, S_a(b, y) = (b - y) 1{y in [a, b]} - alpha (b - a) has expected derivative d/db E_F[S_a(b, Y)] = F([a, b]) - alpha, which is strictly negative for b < Gamma_alpha(F)(a), zero at b = Gamma_alpha(F)(a), and strictly positive for b > Gamma_alpha(F)(a). Thus b = Gamma_alpha(F)(a) is fiber-wise elicitable for any fixed left endpoint a in R. (Note that this is weaker than conditional elicitability in the sense of Emmer, Kratz, and Tasche 2015 and Fissler and Ziegel 2016, which requires the conditioning functional a(F) itself to be elicitable, whereas a(F) is not known to be elicitable and has no expected-C^2 score by Theorem 2, and SI_alpha(F) is set-valued on M_{inc,cont}.)

Note on novelty: This fiber-wise elicitability result is already proved in Proposition A.1(ii) and Remark A.2 of Fissler et al. (2021, arXiv:1910.07912v2, p. 36), and the scoring formula is the one-dimensional slice of the exhaustive scoring function S_exh in Theorem 4.2(ii) of Fissler et al. (2021) evaluated along the ray of intervals with fixed left endpoint a and measure d mu(a', b') = delta_a(a') g'(b') db'.

Numerical verification (Check 4): Verified for Exp(1) and N(0, 1) at alpha = 0.7 in 60-digit Decimal arithmetic.

## 5. Honest Assessment of Novelty and Open Remainder

What is completely proved here:
1. Non-convexity of M_{alpha,inc} (Proposition 1, exact rational counterexample for alpha = 1/2).
2. Selective CxLS* on M_{cont} (already established in Brehmer and Gneiting 2021, Proposition 3.4(ii), p. 1999) and right-continuity of len(SI_alpha(F_lambda)) on M_{alpha,inc} cap M_{cont} (Proposition 2), identifying precisely why Theorem 4.16(i) and Brehmer-Gneiting (2021, Theorem 3.8) cannot be transferred directly to M_{alpha,inc}.
3. Unconditional (no regularity restriction) non-exhaustive elicitability of SI_alpha (for M-finite scores) on M_+^{C^infty}, M_{inc,cont}, and M_{alpha,inc} for all alpha in (0, 1) (Theorem 1). This closes the exhaustive part of Remark 4.17 even on C^infty strictly positive symmetric unimodal densities with all moments finite.
4. Non-existence of expected-C^2 strictly consistent selective scoring functions for SI_alpha on M_+^{C^infty}, M_{inc,cont}, and M_{alpha,inc} for all alpha in (0, 1) (Theorem 2). This rules out all smooth-in-expectation scoring functions (including all kinked Winkler-type scores whose expectations are C^2 on U_o).
5. Positive subclass characterization on strictly unimodal M_{sym,uni} (Proposition 3; Brehmer and Gneiting 2021, Section 3.3) and fiber-wise elicitability of the upper endpoint b = Gamma_alpha(F)(a) for a fixed left endpoint a in R (Proposition 4; Fissler et al. 2021, Proposition A.1(ii) and Remark A.2, p. 36), both consequences of existing theory.

What remains open:
- Whether there exists a non-expected-C^2 (for example, nowhere differentiable or discontinuous in expected score) strictly M_{alpha,inc}-consistent (or M_+^{C^infty}-consistent) selective scoring function for SI_alpha for alpha in (0, 1).
- The proof of Theorem 2 uses only local Osband/Clairaut cancellation on smooth test perturbations in M_+^{C^infty}; it does not rule out pathological non-C^2 selective scores. Removing the expected-C^2 hypothesis on M_+^{C^infty} (or finding a direct Heinrich (2014)-style contradiction without regularity) remains an open problem.

On novelty: Theorems 1 and 2 are self-contained proofs that were not found in the literature search through 30 Dec 2026; however, Theorem 1 combines a standard C^infty flat-topped bump witness with Theorem 3.5 of Fissler et al. (2021), and Theorem 2 applies standard Osband/Clairaut reasoning in the same spirit as Fissler and Ziegel (2016) and Propositions 4.10 and 4.12 of Fissler et al. (2021).

## 6. Verification Summary

All 7 checks in the pure-stdlib verification script (fractions.Fraction, 60-digit decimal.Decimal, math, and Simpson quadrature) passed with exit code 0:
- Check 1: M_{1/2,inc} non-convexity (exact Fraction arithmetic).
- Check 2: Theorem 4.16(i) F_0 violates (4.1) for alpha in {1/4, 1/2, 3/4, 9/10} (exact Fraction arithmetic).
- Check 3: C^infty strictly positive plateau witness for Theorem 1 verified for alpha in {0.1, 0.25, 0.5, 0.75, 0.9, 0.95}.
- Check 4: Conditional score S_a(b, y) strictly minimized at Gamma_alpha(F)(a) for Exp(1) and N(0, 1) (60-digit Decimal).
- Check 5: Winkler score strictly minimized at SI_alpha = ET_alpha for N(0, 1) at alpha = 0.8 (60-digit Decimal).
- Check 6: Gaussian base F_0 for Theorem 2 verified: F_0([a_0, b_0]) = 0.6, f_0(a_0) = f_0(b_0), f_0'(b_0) - f_0'(a_0) = -0.333794 < 0, and strict global maximality (60-digit Decimal).
- Check 7: Exact rational check of 2x2 invertibility (det = 1) and 5-coefficient Clairaut cancellation in Theorem 2.

Cleanup: The downloaded PDF (1910.07912v2.pdf) and extracted text were deleted from $RCT_SWARM_TMP/ffhr-spi after reading and verification.
