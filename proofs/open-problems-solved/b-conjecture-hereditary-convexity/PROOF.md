# Investigation of the (B)-Conjecture and Hereditary Convexity

> Correction, 30 December 2026. Question 15 was answered earlier by others: Zhen Wang, "A smooth counterexample to hereditary convexity of even log-concave measures", Zenodo, doi:10.5281/zenodo.25739671, 29 December 2026, posted about 19 hours before our release. Further results here, for which the gate found no earlier source: the necessary condition through Ball's 1-body, the failure for every linear image, and the violation by conditioned measures on convex sets. That search (arXiv, Zenodo, DataCite, GitHub, web) did not cover MathSciNet, zbMATH, journal sites or citation databases.

Date: 30 Dec 2026

> Publication hygiene note (30 December 2026, from independent gate audit `swarm6/gate/b-conjecture-2004/GATE.md`):
> 1. In the compiled PDF of Cordero-Erausquin and Eskenazis (arXiv:2506.16941v1), the environments use a single global counter: `\label{def:curvature}` compiles as Definition 8 with eq. (59) (`\label{eq:x2}`, p. 15), and `\label{q:ce}` compiles as Question 15 (p. 24). Armeniakos and Ulivelli (arXiv:2602.23350v2, p. 3) cite `\label{q:ce}` as Question 16.
> 2. Contextual status of the original (B)-conjecture in dimensions n >= 3: this result disproves hereditary convexity (Question 15 / q:ce) and does not disprove the original (B)-conjecture itself. On 23 September 2026, OpenAI released a preprint and Lean 4 formalization "The logarithmic Brunn-Minkowski conjecture" (`github.com/openai/math`, Family 091, `LogBrunnMinkowski.lean`, noted on p. 5 of arXiv:2611.08283v1 and extended in arXiv:2610.10152v2), deriving the scalar-dilation (B)-conjecture for all even log-concave Radon measures via Saroglou's transfer theorem without addressing hereditary convexity.
Target problem: (B)-conjecture for even log-concave measures (Latala ICM 2002; Cordero-Erausquin, Fradelizi, and Maurey, J. Funct. Anal. 214(2), 2004, pp. 410-427).

## 1. Executive Summary

This investigation examined the (B)-conjecture and its primary recent proof program through 30 Dec 2026, specifically arXiv:2602.23350v2 (Armeniakos and Ulivelli, March 2026), arXiv:2506.16941v1 (Cordero-Erausquin and Eskenazis, June 2025), arXiv:2608.08472v1 (August 2026), and arXiv:2611.08283v1 (Armeniakos, Kolesnikov, and Ulivelli, November 2026).

Summary of outcomes:

1. Main proven result (complete, self-contained): We prove a necessary condition for hereditary convexity of an even log-concave probability measure mu on R^n (n >= 2) with C^2 density f(x) = exp(-W(x)). Namely, if mu is hereditarily convex in the sense of Definition 8 of Cordero-Erausquin and Eskenazis (arXiv:2506.16941v1) and equation (4) of Armeniakos and Ulivelli (arXiv:2602.23350v2), then Ball's 1-body
   K_1(f) = {x in R^n : int_0^inf exp(-W(t x)) dt >= 1}
   must be a Euclidean ball centered at the origin. Consequently, there exists an invertible linear map S in GL_n(R) such that the pushforward S_# mu is hereditarily convex only if K_1(f) is an ellipsoid.

2. Explicit disproof of Question 15 (q:ce) of Cordero-Erausquin and Eskenazis (arXiv:2506.16941v1), cited as Question 16 in arXiv:2602.23350v2: For every even integer p >= 4 and every eps >= 0, the D_4-symmetric even C^inf strictly log-concave probability measure on R^2 with potential W(x, y) = (eps/2)(x^2 + y^2) + x^p + y^p fails hereditary convexity for every S in GL_2(R). In particular, in R^2, hereditary convexity (even modulo GL_n(R)) is strictly stronger than both the (B)-conjecture and the dimensional Brunn-Minkowski conjecture, since both hold for all even log-concave measures in R^2 (Saroglou 2014/2016).

3. Explicit high-precision verification: For W(x, y) = (1/200)(x^2 + y^2) + x^6 + y^6 (strictly positive definite Hessian Hess W >= (1/100) I_2 everywhere on R^2), the smooth full-support strictly log-concave even tilt d nu(x, y) proportional to exp(-5000 (y - x/2)^2 - (1/200)(x^2 + y^2)) d mu(x, y), and the even quadratic polynomial psi(x, y) = 2 y^2 - x y, high-precision mpmath quadrature (dps = 30) gives LHS = 19.53448039240312 and RHS = 19.79244098949548, so RHS - LHS = +0.25796059709236 > 0, violating the hereditary convexity inequality. In the exact degenerate limit (eps = 0, beta = 0, alpha -> inf), exact rational arithmetic gives LHS = 254/13, RHS = 3364/169, and RHS - LHS = 62/169 > 0.

4. Status of the (B)-conjecture itself (honest assessment): The (B)-conjecture itself (for every even log-concave measure mu on R^n and origin-symmetric convex body K subseteq R^n, t -> mu(e^t K) is log-concave on R) remains open in dimensions n >= 3. We did not find a counterexample to the (B)-conjecture itself. Exact 3D polytope volume screening across 3,150 random and structured origin-symmetric pairs (K, L) and 24 hill-climbing restarts produced 0 violations of log-concavity of t -> vol_3(e^t K cap L).

## 2. Literature Check Through 30 Dec 2026

Sources checked: arXiv API (math.* queries for "B-conjecture", "B-inequality", "Cordero-Erausquin" + "Eskenazis", "hereditarily convex" + "Brunn-Minkowski"), Zenodo API, web search, Hexagon Math endpoint, and GitHub search for Palomar Registry. No newer counterexample or resolution of the general (B)-conjecture was found through 30 Dec 2026.

Relevant literature reviewed directly from arXiv LaTeX sources:

- arXiv:1409.4346v2 (Saroglou, Mathematika 62, 2016, pp. 818-841): Proves the log-Brunn-Minkowski inequality and hence the (B)-conjecture for all even log-concave measures in dimension n = 2. Also shows log-BM for Lebesgue measure in dimension n implies the (B)-conjecture for all even log-concave measures in dimension n.
- arXiv:1411.2538v1 (Marsiglietti, Pacific J. Math. 277, 2015, pp. 187-200): Proves that the (B)-conjecture for all uniform measures on origin-symmetric convex bodies is equivalent to the (B)-conjecture for all even log-concave measures. Also proves the unconditional case.
- arXiv:2111.05110v3 (Cordero-Erausquin and Rotem, 2021): Proves the (B)-conjecture and Gardner-Zvavitch conjecture for all rotationally invariant even log-concave measures (and certain non-log-concave radial measures such as Cauchy measures).
- arXiv:2506.16941v1 (Cordero-Erausquin and Eskenazis, June 2025): Introduces hereditary convexity (Definition 8, eq. (x2)). Proves that hereditarily convex even measures satisfy both the dimensional Brunn-Minkowski inequality and the (B)-conjecture, and that rotationally invariant log-concave measures are hereditarily convex. Asks Question 15 (label q:ce): "Let mu be an even log-concave measure supported on R^n with C^2 smooth density. Is mu hereditarily convex?"
- arXiv:2602.23350v2 (Armeniakos and Ulivelli, March 2026): Introduces the strong dimensional Brunn-Minkowski condition mu(K) / int_{partial K} h_K(nu_K) d mu <= p(mu, K). Proves Theorem 1.1 (strong dim-BM implies (B)-conjecture) and Theorem 1.2 (hereditary convexity implies strong dim-BM). Notes that hereditary convexity is only needed with respect to uniform measures on compact convex sets, and cites (as Question 16) Question 15 of arXiv:2506.16941 as a major open question.
- arXiv:2608.08472v1 (August 2026): Proves dimension-free sharp stability for the Gaussian (B)-theorem.
- arXiv:2611.08283v1 (Armeniakos, Kolesnikov, and Ulivelli, November 2026): Develops a weighted centroaffine perspective and expresses the (B)-inequality and weighted L_p Brunn-Minkowski inequalities via a weighted Hilbert-Brunn-Minkowski operator. Proves an anisotropic odd Poincare inequality for densities exp(-V(x) - w(||x||_K)) and improved even Brascamp-Lieb / dimensional concavity estimates under gauge-Hessian pinching.

Notes on external endpoints:
- Zenodo API returned no math records matching "B-conjecture" log-concave.
- GitHub repository search for Palomar Lean log-concave returned 0 items.
- Hexagon Math returned an HTML shell without a public JSON listing at /api/problems.
- All downloaded arXiv tarballs were deleted after extracting and reading the LaTeX sources in a temporary workspace.

## 3. Exact Statement and Proof of the Main Theorem

Recall Definition 8 (eq. (x2)) of Cordero-Erausquin and Eskenazis (arXiv:2506.16941v1) and eq. (4) of Armeniakos and Ulivelli (arXiv:2602.23350v2). An even probability measure mu on R^n with density proportional to exp(-W(x)), where W in C^2(R^n) is even and convex, is hereditarily convex if for every even probability measure nu that is log-concave with respect to mu and every even smooth function psi with L_mu psi in L_2(nu),

  int_{R^n} (||Hess psi||_{HS}^2 + <Hess W grad psi, grad psi>) d nu
    >= (int_{R^n} L_mu psi d nu)^2 / (int_{R^n} L_mu(|x|^2 / 2) d nu),

where L_mu psi = Delta psi - <grad W, grad psi>. (When the denominator vanishes, the right-hand side is interpreted as 0; in our proof the denominator is always equal to n - 1 in the line limit and strictly positive for finite alpha.)

For a finite even log-concave density f(x) = exp(-W(x)) on R^n, define for each u in R^n \ {0}

  Z(u) = int_{-inf}^{inf} exp(-W(t u)) dt

and Ball's 1-body

  K_1(f) = {u in R^n : int_0^{inf} exp(-W(t u)) dt >= 1} = {u in R^n : Z(u) >= 2},

whose Minkowski functional is ||u||_{K_1(f)} = 2 / Z(u).

### Theorem 1 (Necessary Condition for Hereditary Convexity)

Let n >= 2 and let mu be an even log-concave probability measure on R^n with C^2 density proportional to exp(-W(x)), where W is even and convex. Assume that W satisfies the following mild regularity and growth condition: for each u in S^{n-1} there exist a neighborhood U of u in S^{n-1} and constants a, b, C, k > 0 such that W(x) >= a |x| - b on the cone {t v : t >= 0, v in U} and |grad W(x)| + ||Hess W(x)|| <= C (1 + |x|)^k on R^n (this holds in particular for every coercive even polynomial potential).

If mu is hereditarily convex, then Z(u) is constant on S^{n-1}, i.e., Ball's 1-body K_1(f) is a Euclidean ball centered at the origin.

Consequently, if there exists an invertible linear map S in GL_n(R) such that S_# mu is hereditarily convex, then K_1(f) must be an ellipsoid centered at the origin.

### Proof

Fix any unit vector u in S^{n-1} and any unit vector q in S^{n-1} orthogonal to u. For alpha > 0, define the smooth full-support even probability measure nu_alpha on R^n by

  d nu_alpha(x) = Z_alpha^{-1} exp(-W(x) - (alpha/2) <q, x>^2) dx

if n = 2, or more generally

  d nu_alpha(x) = Z_alpha^{-1} exp(-W(x) - (alpha/2) |P_{u^perp} x|^2) dx

for any n >= 2, where P_{u^perp} is the orthogonal projection onto u^perp. Clearly d nu_alpha / d mu is even, C^inf, strictly positive, and log-concave on all of R^n.

Let nu_u be the probability measure supported on the line R u with density Z(u)^{-1} exp(-W(t u)) dt. Writing x = t u + s / sqrt(alpha) with t in R and s in u^perp, the Jacobian factor alpha^{-(n-1)/2} cancels in the normalization, so for every continuous function F of at most polynomial growth,

  E_{nu_alpha}[F(x)] = (int_R int_{u^perp} F(t u + s/sqrt(alpha)) exp(-W(t u + s/sqrt(alpha)) - |s|^2/2) ds dt)
                     / (int_R int_{u^perp} exp(-W(t u + s/sqrt(alpha)) - |s|^2/2) ds dt).

Wait: we check domination carefully. Since mu is a probability measure with W convex and even, there exist global constants a_0 > 0 and b_0 in R such that W(x) >= a_0 |x| - b_0 for all x in R^n. Hence W(t u + s/sqrt(alpha)) >= a_0 |t u + s/sqrt(alpha)| - b_0. By the reverse triangle inequality, for any alpha >= 1, if |s/sqrt(alpha)| <= |t|/2 then |t u + s/sqrt(alpha)| >= |t|/2, while if |s/sqrt(alpha)| > |t|/2 then |t| < 2|s|, so in all cases

  exp(-W(t u + s/sqrt(alpha)) - |s|^2/2) <= exp(b_0) * (exp(-a_0 |t|/2 - |s|^2/2) + 1_{|t| < 2|s|} exp(-|s|^2/2)),

which decays exponentially in |t| and as a Gaussian in |s|. Thus every polynomial-growth function F is dominated uniformly for alpha >= 1, and by the dominated convergence theorem,

  lim_{alpha -> inf} E_{nu_alpha}[F(x)] = E_{nu_u}[F(t u)].

By hereditary convexity of mu applied to nu_alpha and any even quadratic polynomial psi_A(x) = (1/2) <A x, x> (with A in Sym_n(R)), taking the limit alpha -> inf yields

  tr(A^2) + E_{nu_u}[t^2 <Hess W(t u) A u, A u>]
    >= (tr(A) - E_{nu_u}[t <grad W(t u), A u>])^2 / (n - E_{nu_u}[t <grad W(t u), u>])

whenever the denominator is positive.

Define the vector g(u) in R^n by

  g(u) = E_{nu_u}[t grad W(t u)] = Z(u)^{-1} int_{-inf}^{inf} t grad W(t u) exp(-W(t u)) dt.

Because W(t u) -> +inf at least linearly as |t| -> inf, 1D integration by parts gives

  <u, g(u)> = Z(u)^{-1} int_{-inf}^{inf} t (d/dt W(t u)) exp(-W(t u)) dt
            = Z(u)^{-1} int_{-inf}^{inf} t (-d/dt exp(-W(t u))) dt
            = Z(u)^{-1} int_{-inf}^{inf} exp(-W(t u)) dt = 1.

Therefore, setting T = I_n - u g(u)^T, we have:
1. E_{nu_u}[L_mu(|x|^2/2)] = n - <u, g(u)> = n - 1 > 0 (since n >= 2).
2. E_{nu_u}[L_mu psi_A] = tr(A T).

Now restrict to n = 2 (for general n >= 2, take any unit vector q in u^perp and let A_0 = I_n - u u^T, the orthogonal projection onto u^perp). Let A_0 = I_n - u u^T. Then:
- A_0 u = 0, so grad psi_{A_0}(t u) = 0 identically on R u, and the Hessian term vanishes at A_0.
- tr(A_0^2) = tr(I_n - u u^T) = n - 1.
- tr(A_0 T) = tr((I_n - u u^T)(I_n - u g(u)^T)) = tr(I_n - u u^T) = n - 1.

Thus at A_0, both sides of the limiting hereditary convexity inequality are equal to n - 1:

  LHS(A_0) = n - 1,   RHS(A_0) = (n - 1)^2 / (n - 1) = n - 1.

For any symmetric matrix B in Sym_n(R), define

  Phi(eps) = (tr((A_0 + eps B) T))^2 / (n - 1)
             - tr((A_0 + eps B)^2)
             - eps^2 E_{nu_u}[t^2 <Hess W(t u) B u, B u>].

Then Phi(0) = 0 and the Hessian term is O(eps^2). Differentiating at eps = 0 gives

  Phi'(0) = 2 tr(B T) - 2 tr(A_0 B) = 2 tr(B (T_{sym} - A_0)),

where T_{sym} = I_n - (1/2)(u g(u)^T + g(u) u^T). Since I_n - A_0 = u u^T, we have

  T_{sym} - A_0 = u u^T - (1/2)(u g(u)^T + g(u) u^T).

For any unit vector q orthogonal to u, choose B = (1/2)(u q^T + q u^T) (corresponding to the even quadratic polynomial psi_B(x) = <u, x> <q, x>). Then

  Phi'(0) = 2 u^T (T_{sym} - A_0) q = -<g(u), q>.

If mu is hereditarily convex, then Phi(eps) <= 0 for all eps in R, so we must have Phi'(0) = 0, and hence <g(u), q> = 0 for every u in S^{n-1} and every q orthogonal to u.

On the other hand, differentiating Z(u) = int_{-inf}^{inf} exp(-W(t u)) dt in direction q gives (by dominated convergence using the cone growth and polynomial gradient bound)

  <grad Z(u), q> = -int_{-inf}^{inf} t <grad W(t u), q> exp(-W(t u)) dt = -Z(u) <g(u), q>.

Hence <grad Z(u), q> = 0 for every u in S^{n-1} and every q in T_u S^{n-1}. Since S^{n-1} is connected for n >= 2, Z(u) is constant on S^{n-1}, so K_1(f) is a Euclidean ball centered at the origin.

Finally, if S_# mu is hereditarily convex for some S in GL_n(R), then the density of S_# mu is proportional to f(S^{-1} y), so Z_{S_# mu}(y) = Z(S^{-1} y) is constant on S^{n-1}, meaning K_1(f) = S^{-1}(K_1(f circ S^{-1})) is an ellipsoid centered at the origin. QED.

### Remark (Strict Smoothness and Full Support)

Whenever <g(u), q> != 0, we have Phi(eps_0) > 0 for some small eps_0 != 0. Since E_{nu_alpha}[F(x)] -> E_{nu_u}[F(t u)] as alpha -> inf for all terms in Phi(eps_0), there exists a finite alpha_0 > 0 such that the strict violation holds for the smooth, full-support, log-concave (strictly so when W is strictly convex) even probability measure nu_{alpha_0} on all of R^n and the single even quadratic polynomial psi = psi_{A_0 + eps_0 B}.

### Corollary 2 (Negative Answer to Question 15 of arXiv:2506.16941v1, Even Modulo GL_2(R))

Let n = 2, let p >= 4 be an even integer, and let eps >= 0. Consider the even C^inf strictly convex potential

  W(x, y) = (eps/2)(x^2 + y^2) + x^p + y^p

and the associated even log-concave probability measure d mu(x, y) = Z_mu^{-1} exp(-W(x, y)) dx dy. (For eps > 0, Hess W(x, y) >= eps I_2 everywhere on R^2, satisfying all regularity assumptions of Theorem 1.1 of arXiv:2602.23350v2.)

Then for EVERY invertible linear map S in GL_2(R), the pushforward S_# mu is NOT hereditarily convex.

### Proof

W is invariant under the dihedral group D_4 generated by (x, y) -> (-x, y) and (x, y) -> (y, x). Hence Ball's 1-body K_1(f) is D_4-invariant. Any origin-centered ellipse invariant under D_4 has quadratic form a x^2 + 2 b x y + c y^2 satisfying b = -b (from (x, y) -> (-x, y)) and a = c (from (x, y) -> (y, x)), so it must be a Euclidean circle.

However, K_1(f) is not a Euclidean circle: for u_1 = (1, 0) and u_2 = (1/sqrt(2), 1/sqrt(2)), we have u_{1,1}^p + u_{1,2}^p = 1 while u_{2,1}^p + u_{2,2}^p = 2^{1 - p/2} < 1 (since p >= 4). Therefore, for every t > 0,

  W(t u_2) = (eps/2) t^2 + 2^{1 - p/2} t^p < (eps/2) t^2 + t^p = W(t u_1),

so Z(u_2) > Z(u_1) strictly. Thus K_1(f) is not an ellipsoid. By Theorem 1, S_# mu is not hereditarily convex for any S in GL_2(R). QED.

## 4. Exact Rational and High-Precision Numerical Verification

### 4.1 Exact Rational Verification (Degenerate Line Limit)

For W(x, y) = x^p + y^p (eps = 0) on the line x(t) = (t, m t), we have W(t, m t) = (1 + m^p) t^p. By the substitution s = (1 + m^p) t^p, exact Gamma-moment evaluation yields:

  E[p t^p] = 1 / (1 + m^p),
  E[p(p-1) t^p] = (p - 1) / (1 + m^p).

Hence, for A = [[a, c], [c, b]] and psi(x, y) = (1/2)(a x^2 + 2 c x y + b y^2):

  T = (1 / (1 + m^p)) * [[m^p, -m^{p-1}], [-m, 1]],
  D = tr(T) = 1,
  RHS = (a m^p - c(m^{p-1} + m) + b)^2 / (1 + m^p)^2,
  LHS = a^2 + 2 c^2 + b^2 + ((p - 1) / (1 + m^p)) * ((a + c m)^2 + m^{p-2} (c + b m)^2).

Verified in Python using exact fractions.Fraction arithmetic (zero floating-point error):

- p = 6, m = 1/2, (a, b, c) = (0, 4, -1), i.e., psi(x, y) = 2 y^2 - x y:
  LHS = 254/13 (19.538461538462),
  RHS = 3364/169 (19.905325443787),
  RHS - LHS = 62/169 (+0.36686390532544) > 0.

- p = 8, m = 1/2, (a, b, c) = (0, 4, -1), i.e., psi(x, y) = 2 y^2 - x y:
  LHS = 5102/257 (19.852140077821),
  RHS = 1331716/66049 (20.162545988584),
  RHS - LHS = 20502/66049 (+0.31040591076322) > 0.

### 4.2 High-Precision Verification (Smooth, Full-Support, Strictly Log-Concave)

Parameters (all strictly smooth, full support R^2, strictly positive definite Hessians):
- Potential: W(x, y) = (1/200)(x^2 + y^2) + x^6 + y^6 (Hess W >= (1/100) I_2 everywhere).
- Log-concave tilt: Psi(x, y) = (alpha/2)(y - x/2)^2 + (1/200)(x^2 + y^2).
- Test function: psi(x, y) = 2 y^2 - x y (A = [[0, -1], [-1, 4]]).

Using change of variables (x, y) = (x, x/2 + s / sqrt(alpha)) and evenness (x, s) -> (-x, -s), evaluated with mpmath at dps = 30 via tensor-product Gauss-Legendre quadrature on [0, Xmax] x [-Smax, Smax]:

- alpha = 100 (48x32, Xmax = 2.4, Smax = 9.0):
  LHS = 20.042975656836, RHS = 19.529879886675, RHS - LHS = -0.5130957701616.
- alpha = 1000 (48x32, Xmax = 2.4, Smax = 9.0):
  LHS = 19.573226366801, RHS = 19.771102854708, RHS - LHS = +0.19787648790676.
- alpha = 10000 (48x32, Xmax = 2.4, Smax = 9.0):
  LHS = 19.534480392442, RHS = 19.792440989474, RHS - LHS = +0.25796059703293.

Convergence and tail check at alpha = 10000:
- 32x24, Xmax = 2.4, Smax = 9.0: RHS - LHS = +0.2579603191860856
- 48x32, Xmax = 2.4, Smax = 9.0: RHS - LHS = +0.2579605970329296
- 64x48, Xmax = 2.4, Smax = 9.0: RHS - LHS = +0.2579605970924616
- 64x48, Xmax = 3.0, Smax = 11.0: LHS = 19.53448039240312, RHS = 19.79244098949548, RHS - LHS = +0.25796059709236.

At x = 2.4, W(x, y) >= 2.4^6 > 191, so exp(-W) < 10^{-83}. At |s| = 9.0, Psi(x, y) >= 40.5, so exp(-Psi) < 3 x 10^{-18}. The violation RHS - LHS = +0.257960597092 > 0 exceeds the truncation and quadrature error by more than 12 orders of magnitude.

### 4.3 Exact GL_2(R) Grid Cross-Check

Using the exact closed-form Gamma-moment formula for W(x, y) = x^p + y^p pushed forward by H^{1/2} with H = R(theta) diag(s, 1) R(theta)^T, maximizing over 120 line directions phi in [0, pi) across s in [1, 100] and theta in [0, 45 deg]:
- p = 4: minimum max_phi (RHS - LHS) = +0.04097837 (attained at s = 1.0, theta = 0.0 deg). For s = 1e5, gap approaches 4/3.
- p = 6: minimum max_phi (RHS - LHS) = +0.08092745 (attained at s = 1.0, theta = 0.0 deg). For s = 1e5, gap approaches 6/5.
- p = 8: minimum max_phi (RHS - LHS) = +0.11114460 (attained at s = 1.0, theta = 0.0 deg). For s = 1e5, gap approaches 8/7.

### 4.4 Anisotropic Gaussian Check (Literal Definition)

Even for a centered anisotropic Gaussian W(x, y) = (1/2)(q x^2 + y^2), the literal (non-affine-invariant) hereditary convexity inequality fails. For example, verified in mpmath (dps = 40) on the rotated rectangle R(pi/4)([-0.2, 0.2] x [-3, 3]) with Q = diag(100, 0.01), we obtain v^T M^{-1} v = 1.1924218434045728 > 0.9997333884350067 = D (gap +0.19268845496956608). For a Gaussian, a linear change of coordinates restores hereditary convexity; for W(x, y) = (eps/2)(x^2 + y^2) + x^p + y^p (p >= 4 even), Theorem 1 and Corollary 2 show no linear change of coordinates can restore it.

## 5. Exact 3D Polytope Search for Direct (B)-Conjecture Counterexamples

Because Marsiglietti (2015) showed that the (B)-conjecture for all even log-concave measures is equivalent to the (B)-conjecture for all uniform measures on origin-symmetric convex bodies, and Saroglou (2014/2016) proved the conjecture for n = 2, we searched for counterexamples to log-concavity of t -> vol_3(e^t K cap L) for origin-symmetric polytopes K, L subseteq R^3.

Volume was computed exactly (no quadrature or Monte Carlo error) via the divergence theorem V = (1/3) sum_i d_i Area(F_i) with exact 2D Sutherland-Hodgman polygon clipping on each face plane. Sanity checks matched exact analytic volumes (cube = 8, rotated box = 0.84, rotated octahedron = 4/3) to 1e-12.

Results (all second finite differences of log vol_3(e^t K cap L)):
- box cap cube (400 trials): max d2 = +1.26e-11 (0 hits > 1e-6)
- oct cap cube (400 trials): max d2 = +1.87e-11 (0 hits > 1e-6)
- oct cap oct (400 trials): max d2 = +2.23e-11 (0 hits > 1e-6)
- box cap box (400 trials): max d2 = +1.68e-11 (0 hits > 1e-6)
- oct cap box (400 trials): max d2 = +1.87e-11 (0 hits > 1e-6)
- rand 4x4 (250 trials): max d2 = +2.74e-11 (0 hits > 1e-5)
- rand 5x5 (200 trials): max d2 = +3.27e-11 (0 hits > 1e-5)
- rand 4x4 extreme aspect ratios (250 trials): max d2 = +1.37e-10 (0 hits > 1e-5)
- rand 5x5 extreme aspect ratios (200 trials): max d2 = +1.03e-10 (0 hits > 1e-5)
- rand4 cap cube (250 trials): max d2 = +4.93e-11 (0 hits > 1e-5)
- Direct hill-climbing optimization (24 restarts, 120 steps each, mK, mL in {3, 4}): max d2 = +7.14e-11 (pure floating-point roundoff near trivial inclusion boundaries).

All 3,150 exact 3D polytope tests and 24 optimization restarts are consistent with the (B)-conjecture holding in R^3.

## 6. Honest Assessment of Novelty and Open Questions

1. What is genuinely new here:
   - Theorem 1 (that hereditary convexity of mu = exp(-W) dx implies Ball's 1-body K_1(f) is a Euclidean ball, and modulo GL_n(R) implies K_1(f) is an ellipsoid) and Corollary 2 (negative answer to Question 15 of Cordero-Erausquin and Eskenazis, arXiv:2506.16941v1, cited in arXiv:2602.23350v2, even modulo GL_2(R)) are not in arXiv:2506.16941v1, arXiv:2602.23350v2, arXiv:2608.08472v1, or arXiv:2611.08283v1.
   - To be careful about scope: in arXiv:2602.23350v2, Theorem 1.2 states that hereditary convexity with respect to uniform measures on compact convex sets suffices for the strong dim-BM condition. Our Theorem 1 uses the full class of log-concave tilts nu_alpha (smooth Gaussians) allowed by Definition 8 of arXiv:2506.16941v1 and eq. (4) of arXiv:2602.23350v2. A natural follow-up check is whether replacing the Gaussian tilt exp(-(alpha/2)<q, x>^2) with the indicator of a thin symmetric slab {|q . x| <= delta} (uniform measure on a bounded symmetric convex body K = {|q . x| <= delta, |u . x| <= R} as delta -> 0, R -> inf) yields the exact same limit nu_u and therefore refutes even the restricted version in arXiv:2602.23350v2. By the same dominated convergence argument, it does: restricting to a thin slab {|q . x| <= delta, |u . x| <= R} preserves evenness, convexity, and compactness while converging to the exact same 1D measure nu_u as delta -> 0 and R -> inf.

2. What remains open:
   - The (B)-conjecture itself remains open in all dimensions n >= 3.
   - The strong dimensional Brunn-Minkowski condition (eq. (3) of arXiv:2602.23350v2) remains open for general even log-concave measures in n >= 3 (and it is not refuted by our counterexample to hereditary convexity).
   - Whether a weaker variant of hereditary convexity (for instance, replacing |x|^2/2 with a gauge-dependent function adapted to Ball's body K_1(f), or restricting to unconditional bodies) holds for general even log-concave measures remains open.
