# Conjecture 2.1 of Giles and Reisinger is false for every correlation 0 < rho < 1

Written proof only, not checked in Lean. A reading by an AI session that did not write the proof passed it on 30 December 2026. No human referee.

## Summary

For 0 < rho < 1 the strong error estimate of Conjecture 2.1 of Giles and Reisinger (2012) is false, because of the error
right at the boundary (within O(h) of x = 0).

The boundary behaviour used here is not new. S. Ledger, "Sharp regularity near an absorbing boundary for solutions to second
order SPDEs in a half-line with constant coefficients", arXiv:1303.6894, already has the same exponent (critical weight
pi/alpha - 1 = 2g - 1, proved sharp) through the same two-particle wedge argument. The new step is only that it bounds from
below the error of any method that uses just the increments of M on the time grid.

An observation: formula (1.4) of that paper, as printed, has alpha = pi/2 + arcsin(sigma_M / sqrt(sigma_M^2 + sigma_I^2)).
The correlation of two particles is the square of that ratio, and the exponent agrees with the numerical test below when
alpha = arccos(-correlation), not with the printed square root. It appears to be a slip of notation.

## The question

M. B. Giles and C. Reisinger, "Stochastic finite differences and multilevel Monte Carlo for a class of
SPDEs in finance", SIAM J. Financial Math. 3 (2012) 572-592, DOI 10.1137/110841916. Read: the journal text
(copy in the Oxford repository ORA) and arXiv 1204.1442v1. The SPDE is

    dv = -mu v_x dt + (1/2) v_xx dt - sqrt(rho) v_x dM,  x > 0,   v(t,0) = 0.

Quoted, section 2 (formulas retyped):

> "Denote U_T = u(T, .) the solution to the initial-boundary value problem at time T for a given Brownian
> path and Uhat_T its numerical approximation with grid size h and timestep k proportional to h^2.
> Conjecture 2.1. The error in the solution at time T satisfies the strong error estimate in the L2 norm
> ||.||: sqrt(E[||Uhat_T - U_T||^2]) = O(h^2)."

and after it: the introduction of the boundary condition at x = 0 "does not affect the (weak and) strong
error, which is supported by the numerical results". The scheme (11) uses only the normalised increments
Z_n of M. The paper's numerics measure the norm as a sum over grid points (formulas (16), (17)).

## The result

Let g = pi / (2 arccos(-rho)), in (1/2, 1). Fix T, x0 > 0, mu and lambda > 0, and let k = lambda h^2 with
T/k an integer. The initial condition is a point mass at x0, and u is the solution defined below.

Theorem. There are c, h0 > 0 such that for h < h0 every square-integrable approximation Uhat built from
the increments of M on the time grid (and deterministic data) satisfies

    E[ h sum_{j>=1} (Uhat(jh) - u(T,jh))^2 ]  >=  h E(Uhat(h) - u(T,h))^2  >=  c h^{2g+1},
    E[ int_0^inf (Uhat(x) - u(T,x))^2 dx ]    >=  E[ int_h^{2h} (same) ]     >=  c h^{2g+1}.

So the root mean square error is at least c h^{g+1/2}, both in the grid norm and in L2(0, infinity). Since
g + 1/2 < 3/2, it is not O(h^2), nor O(h^{3/2}). Schemes (11) and (12) of the paper are of this kind.

The loss proved sits within O(h) of the boundary. Nothing is claimed about a norm restricted to
x > delta > 0, about payoffs or loss functionals, or about the complexity bound. For rho = 0 there is no
noise and the argument says nothing; rho = 1 is not treated.

## The solution and its continuous version

Write sigma = sqrt(1-rho). Let X_t = x0 + mu t + sigma W_t + sqrt(rho) M_t, with W a Brownian motion
independent of M, killed at the first time it reaches 0. In the paper u(t, .) is the density of the particle
limit of such particles (their (3), (7), (8), after Bush et al.), that is, of the killed particle given M.

Definition. For a continuous path M, t > 0 and x > 0 put

    e = (x - x0 - mu t - sqrt(rho) M_t)/sigma,    b(r) = -(x0 + mu r + sqrt(rho) M_r)/sigma,
    u(t,x) = (2 pi sigma^2 t)^{-1/2} exp(-e^2/(2t)) Q_t(x),
    Q_t(x) = P( B_r + (r/t) e > b(r) for all r in [0,t]  |  M ),

where B is a standard Brownian bridge from 0 to 0 on [0,t] independent of M. Conditioning the particle on
its endpoint shows that P(X_t in dx, not yet killed | M) = u(t,x) dx. This u is what "the solution" means
here for a point-mass start. No uniqueness theorem is claimed for it: Ledger's Theorem 1.1 covers bounded
initial densities, where the killed conditional density is the unique solution, but not a point mass.

It is continuous in x on (0, infinity), for every path. Let m(e) be the minimum over [0,t] of
B_r + (r/t) e - b(r), so Q_t(x) = P(m(e) > 0). At both ends the function is positive: x0/sigma at r = 0 and
x/sigma at r = t. Let psi(r) = r(t-r). The events E_d = {min(B + d psi + (r/t) e - b) = 0}, d real, are
pairwise disjoint, because such a minimum is attained inside (0,t), where psi > 0, so raising d makes it
positive. By Cameron-Martin the law of B + d psi is equivalent to that of B. If P(E_0) > 0, then all the
uncountably many E_d would have positive probability, which is impossible. So P(m(e) = 0) = 0. Since m(e)
is continuous in e, dominated convergence gives continuity of Q_t. Also 0 <= u(t,x) <= (2 pi sigma^2 t)^{-1/2},
so u(t,x) is square integrable and (x, x') -> E u(t,x) u(t,x') is continuous.

## Proof

Here u is the continuous version defined above. Write eps = sqrt(k), s = T - eps^2. All points x = eps y with y in a fixed compact
interval [a,b] in (0, infinity). It is enough to show

    (*)  E Var( u(T, eps y) | G ) >= c eps^{2g},   G = sigma-field of the increments on the grid,

uniformly in y in [a,b]. Indeed E(Y - u)^2 >= E Var(u | G) for every G-measurable Y. With
y = h/eps = lambda^{-1/2} this gives the nodal bound; with x in (h, 2h), integrating, the second one.

Reduction to one step. Let F = sigma(M_r, r <= s; M_T). Then G is contained in F, so
E Var(u|G) >= E Var(u|F). Set beta_r = (M_{s + eps^2 r} - M_s)/eps, r in [0,1]. Then beta is a standard
Brownian motion independent of M up to s, and given F it is a bridge from 0 to w = beta_1. By the Markov
property of the particle given M, and scaling,

    u(T, eps y) = eps^g Phi,   Phi = int_0^inf f(z) q(z,y;beta) dz,   f(z) = eps^{-g} u(s, eps z),

where q(z,y;beta) is the density at y at time 1 of Y_r = z + mu eps r + sqrt(rho) beta_r + sigma Wt_r,
killed at 0, with Wt a Brownian motion independent of M (q is the Gaussian endpoint density times the
survival probability of the bridge, continuous in y by the argument above). The identity holds for a.e. y
by the Markov property, and both sides are continuous in y, so it holds for every y.
The function f >= 0 depends on M up to s only.

Two sets of bridges. Restrict to |w| <= 1, an event independent of f with positive probability. Let
delta = min(a,1)/2, take eps small, z in [1,2].

* A = { |beta_r - r w| <= delta for all r }. Then Y_r >= z + mu eps r + sqrt(rho)(r w) - delta + sigma Wt_r.
  A sufficient condition for survival is that the bridge of Wt, from 0 to
  e = (y - z - mu eps - sqrt(rho) w)/sigma, stays above the line
  l(r) = -(z - delta + (mu eps + sqrt(rho) w) r)/sigma. The gaps at the two ends are
  d0 = (z - delta)/sigma > 0 and d1 = (y - delta)/sigma > 0, and the probability is 1 - exp(-2 d0 d1).
  Hence q(z,y;beta) >= c0 > 0.
* D = { beta_{1/2} <= -K }. Put R = sqrt(rho) K and z <= R. Survival needs
  sigma Wt_{1/2} > -z - |mu| - sqrt(rho) beta_{1/2} >= sqrt(rho) K - z - |mu|. Given the endpoint
  Y_1 = y, sigma Wt_{1/2} is normal with mean (y - z - mu eps - sqrt(rho) w)/2 and variance sigma^2/4.
  The threshold exceeds the mean by at least sqrt(rho) K / 2 - C. The endpoint density is bounded. Hence
  q <= C eta_K on [0,R], where eta_K = exp(-2 (sqrt(rho)K/2 - C)^2 / sigma^2).
* For z > R and every beta with |w| <= 1: q is at most the endpoint density, so q <= C gamma(z), where
  gamma(z) = exp(-(z - C')^2/(2 sigma^2)).

For |w| <= 1 the probabilities of A and of D given w are bounded below (for fixed K). Set
I = int_1^2 f, J = int_0^R f, L = int_R^inf f gamma. With beta, beta' independent copies given F,

    Var(Phi|F) = (1/2) E[(Phi(beta) - Phi(beta'))^2 | F]
              >= P(A|w) P(D|w) ( c0 I - C eta_K J - C L )_+^2
              >= p_K ( c0^2 I^2/2 - 2 C^2 eta_K^2 J^2 - 2 C^2 L^2 ),

using (alpha - e)_+^2 >= alpha^2/2 - e^2 for alpha, e >= 0.

Moments of f. E[u(s,x) u(s,x')] = p2(s; x, x'), the joint density of two particles that share M, that
is, of a planar Brownian motion with drift (mu,mu), unit variances and correlation rho, killed on leaving
the quadrant. The linear map Sigma^{-1/2} turns the quadrant into a wedge of angle alpha = arccos(-rho),
where the driftless heat kernel is (Carslaw and Jaeger)

    (2/(alpha t)) exp(-(r^2 + r0^2)/(2t)) sum_{n>=1} I_{n pi/alpha}(r r0/t) sin(n pi th/alpha) sin(n pi th0/alpha).

Note pi/alpha = 2g. The drift is a bounded factor after Girsanov (Gaussian decay absorbs the
exponential). With I_v(z) <= (z/2)^v e^z / Gamma(v+1) this gives, uniformly for s in [T/2, T],

    p2(s; x, x') <= C min( (x^2 + x'^2)^g, 1 ).

For x = eps z, x' = eps z' with z, z' in [1,2] the angle th stays inside a compact part of (0,alpha),
th0 = alpha/2, the term n = 1 is at least c eps^{2g} and the others are O(eps^{4g}). Hence:

    E I^2 >= c1 > 0,   E J^2 <= C R^{2+2g},   E L^2 <= C exp(-c R^2).

Therefore E Var(Phi|F) >= P(|w|<=1) p_K ( c0^2 c1/2 - C eta_K^2 R^{2+2g} - C exp(-c R^2) ), and p_K here
is the lower bound of P(A|w)P(D|w). Take K large and then fixed: the bracket is positive. This is (*). QED

## What is not proved

* A matching upper bound. The true order of the scheme is not claimed.
* Nothing about the weak error, payoff or loss functionals, Corollary 2.2 on payoffs (journal numbering), the complexity
  bound, or the error away from the boundary. The paper's O(eps^-2) complexity claim is not refuted.
* The constant c is very small. An estimate of a one-step lower bound at the paper's parameters does not contradict the
  paper's Figure 2; the asymptotic regime may be far beyond practical grids.
* The theorem is not formally verified. Lean was not used to check the result.

## Numerical evidence

`check.py` needs numpy and scipy and uses no Monte Carlo. It computes
E Var(u(T,x) | M up to T-k, M_T) by quadrature, using

    E Var = p2(T;x,x) - int int p2(T-k;z,z') K(z,z') dz dz'

with K the one-step kernel of two particles with independent bridges and a shared endpoint M_T.
T = 0.5, x0 = 0.5, x = y sqrt(k), k down to 4^-14:

| rho | predicted slope 2g in sqrt(k) | observed, y=2, mu=0 | observed, y=1, mu=0.7 |
|---|---|---|---|
| 0.2 | 1.7728 | 1.7728 | 1.7729 |
| 0.5 | 1.5000 | 1.5000 | 1.5001 |
| 0.9 | 1.1676 | 1.1676 | 1.1677 |

The control rho = 0 gives zero to rounding. This checks the core lower bound (*) by a route that uses
neither the rare bridges nor the moment estimates. It is numerics, not proof, and it does not measure the
error of the paper's scheme.

## Search for earlier answers (30 December 2026)

arXiv:1204.1442 has one version, and the journal text states the same conjecture. We searched arXiv, OpenAlex, Zenodo,
DataCite, GitHub and the web, and screened the titles of 75 citing works; most of their texts were not read, and SSRN was
searched only through the web. We found no earlier disproof. That is not proof that none exists.

Significance 3 of 5 and novelty 2 of 5 by the judgement of an independent AI reading; no human referee.
