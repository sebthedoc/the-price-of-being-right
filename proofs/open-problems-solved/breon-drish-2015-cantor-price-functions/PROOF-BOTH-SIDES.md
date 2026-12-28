# Breon-Drish's conjecture: both sides

Lean checks both claims of section 1 ([Main.lean](Main.lean)); sections 3 and later are a paper proof that Lean does not check.

## 1. Theorem

Setting. v lies in an interval V, z in an interval Z, (v, z) has a positive density on V x Z. Investor i has risk tolerance tau_i (bounded), signal s_i = v + e_i, e_i normal with variance sigma_i^2, and a = int tau_i / sigma_i^2 di is positive and finite. Exact law of large numbers: total demand at (p, v) is D(p, v) = int E[X_i(v + e_i, p)] di. The map (i, s, p) -> X_i(s, p) is jointly measurable. X_i(s, p) is optimal under Bayes' rule for almost every (s, p) with respect to the joint law of (s_i, P). P(v, z) is continuous.

(A) If D(P(v, z), v) = z in every state, then P = g(av - z) with g continuous and strictly monotone on aV - Z.

(B) If D(P(v, z), v) = z only with probability one, this fails: in the normal model with all parameters 1 there is a continuous equilibrium price that is not a function of v - z.

## 2. Proof of (A)

Good prices. Since D depends only on (p, v), clearing gives z = D(P(v, z), v), so z -> P(v, z) is one-to-one for each v. Hence {P = v} has at most one point for each v and is null. So for almost every price p the conditional law kappa_p of v is not the point mass at p. Let G be the set of prices where this holds and where, for almost every i, X_i(., p) is optimal under kappa_p for almost every s. By Fubini the price lies in G with probability one. (The law of P may be singular; "almost every price" means with respect to that law.)

Demand at a good price. The objective is finite, differentiable and strictly concave in x, since the normal density of the signal error bounds every exponential. With theta = x / tau_i - s / sigma_i^2 the first order condition reads int (v - p) exp(-theta (v - p)) exp(-v^2 / 2 sigma_i^2) kappa_p(dv) = 0. The left side is strictly decreasing in theta, so there is one root h_i(p), free of s. Hence X_i(s, p) = tau_i (h_i(p) + s / sigma_i^2) and D(p, v) = av - Psi(p), with Psi(p) = -int tau_i h_i(p) di. So every state whose price lies in G has z = av - Psi(P).

P depends on the mix only. Let two states have mix av - z = l and different prices, and let J be the open interval between the prices. On the segment between them the mix is l and the price takes every value in J. So Psi(q) = l for all q in J and G. Then every state with price in J and G lies on the line av - z = l, a null set. But the states with price in J form a nonempty relatively open set, of positive probability, and almost all of them have a price in G. Contradiction. So P = g(av - z); g is continuous because av - z has continuous local sections on the box V x Z.

g is strictly monotone. Let g(l1) = g(l2) = p with l1 < l2. If g = p on [l1, l2], then p is an atom of the law of P, so p is in G and all states with price p have mix Psi(p): impossible. Otherwise g has on [l1, l2] a maximum above p or a minimum below p. Each value strictly between is taken at two mixes. One such value q lies in G, as the states with price in that interval have positive probability. Then Psi(q) equals both mixes: impossible. ∎

Corollary (Hellwig model, continuum, v ~ N(mu, s_v^2), z ~ N(m_z, s_z^2)). The usual linear equilibrium is the only one with a continuous price. Proof: by (A) the price carries exactly the information of L = av - z. So v given L is normal with precision Pi = 1/s_v^2 + a^2/s_z^2 and mean m(L) = (mu/s_v^2 + a (L + m_z)/s_z^2)/Pi. With T = int tau_i di, total demand is T Pi m(L) + av - p (T Pi + a). Clearing gives p = (L + T Pi m(L)) / (T Pi + a) for almost every L, hence by continuity for every L. ∎ Under their definition (clearing in all states) this answers the sentence of Pálvölgyi, Venter and Yang quoted above.

## 3. Proof of (B)

Paper construction; its numerical bounds were checked only in floating point on a grid. The Lean proof of (B) does not use it.

v, z ~ N(0, 1) independent, e_i ~ N(0, 1), risk aversion 1. l = v - z, c(l) = 2l/3, s = 1/sqrt(3). The linear price is c(l).

Reduction. Put w_l(v) = exp(lv - v^2/2), and nu_l = N(c(l), s^2), which is the law of v given l, N(l/2, 1/2), times w_l, normalised. It suffices to find a continuous P with a measurable Psi such that Psi(P) = l almost surely and, under nu_l, E[v | P = p] = p. Then take x(s, p) = s - Psi(p). Beliefs given P = p are kappa_p = (nu_l conditioned on P = p) / w_l, l = Psi(p), normalised. Signal errors are independent of (v, z), so the first order condition at x = s - l is int (v - p) w_l(v) kappa_p(dv) = 0, which holds. Total demand is v - Psi(P) = v - l = z almost surely.

Price laws. In the window 0 < c(l) < 1/64 put t = 64 c, theta = 1/4 + t/2, beta = law of sum xi_k 2^-k with independent xi_k equal to 1 with probability theta, and w = min(t, 1 - t). There is one r in (t - w, t) with E_beta[Y | r <= Y <= r + w] = t, because this mean increases strictly and continuously in r. Let p_l(q), q in [0, 1], be 1/64 times the quantile function of beta conditioned on [r, r + w]. It is jointly continuous in (l, q), strictly increasing in q, has mean c(l), and |p_l - c(l)| <= w/64.

Fold. Let Q be the quantile function of nu_l. For q in (0, 1) let A(q) solve

Phi(A, q) = int_0^A Q + int_{2/3 - q/3}^{2/3 + 2q/3 - A} Q - int_0^q p_l = 0,

with A in [max(0, (2q - 1)/3), min(2q/3, 0.36)]. Write y = (p_l - c)/s, |y| < 0.028, and let zq be the standard normal quantile. Then Phi/s = g(A, q) - int_0^q y, where g is the same two integrals of zq. Phi is strictly decreasing in A on the bracket. At the lower end g >= 0 (for q <= 1/2 the interval is centred above 1/2; for q > 1/2, g is a difference of normal densities of the right sign) and int_0^q y < 0, since y increases and has mean zero. At the upper end g <= -0.095 q for q <= 0.54 and g <= -0.072 for q >= 0.54, while |int_0^q y| <= 0.028 q. So there is one root, continuous in (l, q), with A(q) -> 0 as q -> 0 and -> 1/3 as q -> 1. Differentiating, with x1 = Q(A), x2 = Q(2/3 - q/3), x3 = Q(2/3 + 2q/3 - A),

A' = [(2/3)(x3 - p_l) + (x2 - p_l)/3] / (x3 - x1),

and the bounds zq(0.36) < -0.358, zq(2/3) = -zq(1/3) < 0.431 give 0 < A' < 2/3.

So u = A(q), u = 2/3 - q/3 and u = 2/3 + 2q/3 - A(q) run over (0, 1/3), [1/3, 2/3] and (2/3, 1) up, down, up. For u = F_l(v), F_l the cdf of nu_l, let q_l(v) be the q of the branch containing u. It is continuous in (l, v). Under nu_l, q_l is uniform (branch masses A', 1/3, 2/3 - A'), and E[v | q] = A' x1 + x2/3 + (2/3 - A') x3 = p_l(q).

Price. P(v, z) = p_l(q_l(v)) in the window and c(l) = 2(v - z)/3 elsewhere. It is continuous, since |p_l - c(l)| -> 0 at the window ends. Psi(p) = 3p/2 for p outside (0, 1/64); inside, with f the upper frequency of ones in the binary digits of 64p, Psi(p) = 3 (f - 1/4)/64. Under nu_l, hence under the law of v given l, f = theta almost surely, so Psi(P) = l. In the window kappa_p has three atoms with weights proportional to A'/w_l(x1), 1/(3 w_l(x2)), (2/3 - A')/w_l(x3), Borel in p; outside it is N(l/2, 1/2). Demand is optimal for every s and almost every p, hence almost everywhere in the joint law. Conditional utility is finite, and unconditional utility too, since |P - c| <= 1/64. P is not a function of v - z: on a mix line in the window it takes a whole interval of values. ∎

The states that do not clear (Psi(P) != l) form a null set, dense in the window. So this is not an equilibrium in the sense of Definition 1 of the draft or Definition 3 of Pálvölgyi, Venter and Yang, and it does not contradict (A).

### How far the price can be from the linear one

Under clearing with probability one the price can be as close to the value v itself as wished, so on every line of equal mix it takes every real value. This holds for any continuous positive density of (v, z) and unequal risk tolerances.

### Theorem: close to the value everywhere

(v, z) has a continuous positive density f on the plane. A continuum of CARA investors with bounded risk
tolerances tau_i, T = int tau_i > 0, sees s_i = v + e_i, e_i normal with one variance sigma^2; exact law of large
numbers. Equilibrium: a price P(v, z) and measurable demands X_i(s, p), optimal under Bayes' rule for almost every
(s, P), with int X_i(v + e_i, P) di = z for almost every (v, z). Then for every delta > 0 there is an equilibrium
with P continuous and |P - v| <= delta in every state.

### Proof

Put a = T/sigma^2, l = av - z, w_l(v) = exp(lv/T - v^2/(2 sigma^2)).

Reduction. On a cell C = [k delta, (k+1) delta] let nu be the law on C with density proportional to
w_l(v) f(v, av - l) (only cells are normalised, so f needs no integrability along lines). Suppose P is continuous,
P and v lie in the same cell, a Borel Psi has Psi(P) = l almost surely, and E_nu[v | P = p] = p. Take
X_i(s, p) = tau_i (s/sigma^2 - Psi(p)/T) and the belief kappa_p = (nu given P = p) divided by w_l, normalised,
l = Psi(p). This is the law of v given P = p, since the law of v given l has density proportional to nu/w_l on the
cell. The first order condition, after constants cancel, is int (v - p) w_l dkappa_p = 0, which holds; the problem
is strictly concave. Total demand is av - Psi(P) = z.

One cell, rescaled to [0, 1]. Let Q be the quantile function of nu; Q' is continuous, 0 < m <= Q' <= M, m <= 1 <= M,
and m, M are continuous in l. Put kappa = sqrt(m/M), w2 = kappa q(1-q), w1 = (1-q)(1 - kappa q/2),
w3 = q(1 - kappa(1-q)/2): nonnegative, sum one. Let alpha = 1/2 - kappa/12, beta = 1/2 + kappa/12,
A0 = int_0^q w1, B = beta - int_0^q w2, and for a function A(q): u1 = A, u2 = B, u3 = B + q - A, x_j = Q(u_j).
At A = A0, u1 runs from 0 to alpha, u2 from beta down to alpha, u3 from beta to 1.

Base price p0 = w1 x1 + w2 x2 + w3 x3 (at A0): p0(0) = 0, p0(1) = 1, and
p0' = w1'(x1 - x2) + w3'(x3 - x2) + w1^2 Q'(u1) - w2^2 Q'(u2) + w3^2 Q'(u3).
Here w1' < 0 < w3', x1 <= x2 <= x3, w1^2 + w3^2 >= (1-w2)^2/2 >= 9/32, w2^2 <= m/(16 M). So
m (9/32 - 1/16) <= p0' <= 3 + M.

Price law. Put eps = m^2/(50 M (3+M)), theta = 1/2 + l/(4(1+|l|)), beta_theta the law on [0, 1] of independent
binary digits equal to one with probability theta. For an integer n >= 1 cut each [2^(-j-1), 2^(-j)], j >= 1, into
2^n equal intervals, mirror on [1/2, 1), and give each interval J the mass of the law of p0(U), U uniform, spread
as a rescaled copy of beta_theta: this is lambda_n. It has full support, no atoms, digit frequency theta, and its
quantile lies in the same J as p0(q), so it is within 2^(-n) min(p0, 1-p0) of p0. Let
n(l) = log2(16(3+M)/eps) + log_{4/3}(32(3+M)/3) + 2, N = [n], h = 2^(-N) <= eps/(16(3+M)), and mix lambda_N,
lambda_{N+1} with weights 1-{n}, {n}; this is continuous in l also where N jumps. Its mean differs from that of
p0(U) by e, |e| <= h/2. Add t (mu_H - mu_L), where mu_L, mu_H are the copies of beta_theta on [1/4, 3/8] and
[5/8, 3/4] and t = -8e/3, |t| <= 4h/3. The result lambda is a positive measure: it is enough that
lambda_N >= |t| mu_L and the same for lambda_{N+1} and on the right. On a level-N interval J in [1/4, 3/8],
lambda_N(J) >= |J|/(3+M) = 2^(-N-2)/(3+M) and mu_L(J) <= rho^(N-1) with rho = max(theta, 1-theta) < 3/4, and both
measures are the same copy of beta_theta inside J. Since rho^(N-1) <= 3/(32(3+M)) by the choice of n, the
inequality holds, also at level N+1, strictly. So lambda has full support, no atoms and digit frequency theta, and
its mean is that of p0(U). Its distribution function changed only on [1/4, 3/4], by at most |t|; there the
quantile p is within h + (3+M)|t| < eps/5 of p0. Hence |p - p0| <= eps min(p0, 1-p0) everywhere, and p is
continuous and strictly increasing in q, jointly continuous in (q, l). Not checked in Lean; Lean uses a different price law in the normal case.

Fold. Solve G(A, q) = int_0^A Q + int_B^{B+q-A} Q = int_0^q p for A. At A0, G = int_0^q p0 (differentiate). With
r = min(q, 1-q): int_0^1 (p - p0) = 0, so |int_0^q (p - p0)| <= eps (3+M) r^2/2. For |A - A0| <= r^2/12 the
arguments stay in [0, 1], dG/dA = -(x3 - x1), and x3 - x1 >= m/8 because at A0, u3 - u1 = beta - q(1-q) >= 1/4.
So there is one root, |A - A0| <= 4 eps (3+M) r^2/m <= r^2/12, continuous, A(0) = 0, A(1) = alpha.
Differentiating, A'(x3 - x1) = (1-w2) x3 + w2 x2 - p and (1-w2-A')(x3 - x1) = p - (1-w2) x1 - w2 x2. At A0 the
right sides are w1 (x3 - x1) and w3 (x3 - x1), both at least m r/8; they move by at most
M |A - A0| + |p - p0| < m r/8. So 0 < A' < 1 - w2.

Hence u = A(q), u = B(q), u = B(q) + q - A(q) cover (0, 1) once: up, down, up. The q of the branch containing u,
q(u), is continuous, uniform if u is (the branch masses A', w2, 1-w2-A' add to one), and given q, v takes
x1, x2, x3 with these probabilities, with mean p(q).

Price. For v in cell k let u be the nu-distribution function at v, and P = delta (k + p(q(u))). At cell ends
P = v, so P is continuous, jointly in (v, l), and |P - v| <= delta. Under nu, P/delta - k has the law lambda, so
the fraction of ones among the binary digits of the fractional part of p/delta has limit theta(l), in every cell,
negative ones included. Let Psi(p) be theta^(-1) of the upper frequency (arbitrary outside (1/4, 3/4)). By Fubini
Psi(P) = l almost surely. kappa_p has atoms x1, x2, x3 with weights A'/w_l(x1), w2/w_l(x2),
(1-w2-A')/w_l(x3), normalised, Borel in p. The reduction applies. ∎

### Consequences

1. v lies within delta of P and in a known cell, so Var(v | s_i, P) <= delta^2/4.
2. Trades are X_i = tau_i (e_i/sigma^2 + z/T), for every delta.
3. Expected utility is -E exp(-(e_i/sigma^2 + z/T)(v - P)). If E exp(c|z|) is finite for some c > 0 it tends to
   -1, the value of not trading. (Without such a condition each investor's conditional utility given (s, P) is
   still finite, the unconditional one need not be.) In the normal model the linear equilibrium gives strictly more
   than -1, so for small delta every investor is worse off. With all parameters 1 the suppliers' expected receipt
   tends to 0, against -2/3 at the linear price.
4. P tends to v uniformly, and P = v itself is not an equilibrium: demands then give a total depending on v only.
5. Proposition (every equilibrium, not only this one). If P is continuous and P - v is bounded, then no demand
   function is continuous in the price at any price, not even after changing it on a null set.
   Proof. Optimality and the normal signal error give X_i(s, p) = tau_i (s/sigma^2 - c(p)) with one function c
   for all investors (the first order condition has one root in x/tau_i - s/sigma^2, unless the belief at p is the
   point v = p, which happens only on a null set, since otherwise total demand, a function of v there, could not
   equal z). Clearing gives T c(P) = l almost surely. Suppose c is essentially continuous at p0. On every line
   av - z = l the function v -> P(v, av - l) takes the value p0, because P - v is bounded. Take such a state with
   l different from T c(p0). Nearby states have positive probability, price near p0, so T c(P) near T c(p0), and
   mix near l. Contradiction. ∎

Without continuity of P the matter is simple: P = k delta + delta m_k(l), m_k(l) the nu-mean of the cell, has
|P - v| <= delta, reveals l when m_k is strictly increasing (as in the normal model), and clears in every state.

### What limits it, what is known, what is open

In the normal model p = E[v | P] under nu_l gives E_nu[(P - c)^2] <= 1/3.

Known: discontinuous equilibria close to full revelation in the Grossman and Stiglitz model (Pálvölgyi, Venter and Yang, Theorem 5). New, as far as searched: a continuous price with this property, at the price of clearing only with probability one and of demands continuous at no price. It is a limit on what continuity of the price delivers under that definition, not a claim that near revelation is new or that such a market could operate.

Open: utilities other than CARA; unequal signal precisions; finitely many traders; which definition the printed article uses.
