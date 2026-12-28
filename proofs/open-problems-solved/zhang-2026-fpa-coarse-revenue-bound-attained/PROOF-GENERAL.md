# The lowest revenue of a first-price auction: found when buyers are alike, reached only with common values: general theorems and proofs

Source of the question: Linchen Zhang, "Coarse Revenue Guarantee in First Price Auction and Beyond", arXiv 2610.24901v1; page numbers are PDF pages. The proofs below are written for people. Lean checks Theorems 1 to 6 ([Main.lean](Main.lean)); [EqualityStep.lean](EqualityStep.lean) is an earlier check of one step. In Theorems 3 and 4 Lean assumes only that the marginals have no atoms; the statements below, like the article, assume continuous positive densities. Theorem 6 is checked, including that an equilibrium with reserve $r>0$ exists. Section 7 (the decimals) is not in Lean. The formula for alike buyers needs no density. Checked by a second AI agent; not refereed. We found no earlier statement (arXiv, Zenodo, hexagonmath; citing works could not be listed); the paper is ten weeks old.

## 1. Setting

Setting: N >= 2 buyers, values v in [0,V]^N with law pi, bids in [0,V], the highest bid wins and pays it, ties split equally. A BCCE (Definition 2, p.9; Lemma 1, p.11; for private values p.23) is a joint law of values and bids with value law pi in which no buyer gains by one fixed bid. CRG(pi) is the infimum of expected revenue over all BCCE. The fixed bid does not depend on the buyer's own value.

Notation: M = max_i v_i, m_N = E M > 0, y = (v_1+...+v_N)/N, x its quantile function, m = E y, Phi(q) = int_0^q x, R(K) = int_0^1 (Phi(q)-K)^+ / q dq. For a marginal mu_i: Phi_i, R_i, kappa_i(R) = inf{K : R_i(K) <= R}. Zhang's bound (Theorems 4 and 5, pp.25-26) is R*, the smallest R with sum_i kappa_i(R) <= m_N - R; with a common marginal R* = R_mu(K), m_N - N K = R_mu(K).

K denotes the positive root of m_N - N K = R(K), q0 = sup{q : Phi(q) <= K}, L = ln(1/q0).

## 2. Theorems

1. (Every prior) CRG(pi) >= R(K).
2. (Exact guarantee) CRG(pi) = R(K) if (a) E[v_i | y] = y for all i and (b) a highest-value buyer w can be chosen, possibly at random, with P(w=i | y) = 1/N and E[M; w=i] = m_N/N. Both hold if pi is invariant under a group of permutations of the buyers that is transitive; in particular for every exchangeable prior. No density or independence.
3. (Zhang's bound, marginals with continuous positive densities) CRG(pi) = R* if and only if there is t such that max v > t implies all v_i equal, and E[v_i; v_i <= t] = kappa_i(R*) for all i.
4. (Attainment, same priors) Some BCCE has revenue R* if and only if v_1 = ... = v_N almost surely.
5. (Many buyers) For independent values with a common law on [0,V], CRG -> E v as N -> infinity.
6. (Reserve) If L > 0, then for every prior CRG_r >= R(K) + (1+Lam) K r/(N t) - o(r) as the reserve r -> 0, where Lam = (L/N)/(1-L/N) and t = lim x(q) as q falls to q0. So under the hypotheses of 2 a small reserve strictly raises the guarantee (also when L = 0, if every buyer has positive mean).

## 3. Proof of 1

Root. g(K) = m_N - N K - R(K) is concave. R(0) <= m <= m_N, so g(0) >= 0; g(0) = 0 only if all values equal one constant c, and then g(K) = K(ln(c/K) - (N-1)) > 0 near 0. R(m) = 0 and m_N <= N m, so g(m) <= 0. Hence there is one positive root K <= m, with g' < 0 there. R'(K) = -L, so L < N. If q0 = 1 then R(K) = 0 and there is nothing to prove.

Price quantile. Q(q) = (Phi(q)-K)^+ / q is 0 up to q0 and then strictly increasing, since x(q) - Q(q) >= K/q > 0 and Q' = (x-Q)/q. Put P = Q(1), q_p = Q^{-1}(p), gam(p) = x(q_p) - p >= K. Then dp/gam(p) = dq/q, so int_0^P dp/gam = L. Put c = L/N, Lam = c/(1-c), lam(p) = (1+Lam)/(N gam(p)) on (0,P) and 0 elsewhere. lam is bounded and int lam = Lam.

For z >= 0 let G_z(p) = p(1+Lam) + N int_p^inf lam(d)(z-d) dd. On (0,P), G_z'(p) = (1+Lam)(x(q_p)-z)/gam(p), and above P it is 1+Lam. So G_{x(s)} is minimal at p = Q(s).

A BCCE. Let p be the highest bid, M_i the highest bid of the others, W_i buyer i's winning probability, u_i = E W_i(v_i - p). For every d that is an atom of no M_i, u_i >= E(v_i - d)1{M_i < d}. Multiply by lam(d), integrate, sum over i and use sum u_i = E[sum_i W_i v_i - p]. This gives E p >= E H, where, after drawing the winner w with probabilities W, c = M_w <= p and M_i = p for i != w,

H = p(1+Lam) + sum_{i != w} int_p lam (v_i - d) + int_c lam (v_w - d) - Lam v_w.

Claim: H >= min G_y - Lam M. If c > M, lowering it to M does not raise H (derivative in c is -lam(c)(v_w - c) >= 0). Then if p > M, lowering p to M does not raise H (derivative 1+Lam - lam(p) sum_{i != w}(v_i - p) > 0). So take c <= p <= M. Then H - (G_y(p) - Lam M) = int_c^p lam (v_w - d) dd + Lam (M - v_w). If p <= v_w both terms are >= 0. If p > v_w the integral is >= -Lam(p - v_w), and the sum is >= Lam(M - p) >= 0.

Expectation. Write y = x(S), S uniform. {Q(S) < d} = {S < q_d} and E[x(S) - d; S < q_d] = Phi(q_d) - d q_d = K. Hence E G_y(Q(S)) = (1+Lam) R(K) + N K Lam, and E p >= (1+Lam)R(K) + Lam(N K - m_N) = R(K). QED

## 4. Proof of 2

Take h > 0 small, k = K - h, and Q_k, q0(k), P_k with k in place of K. Draw v; let S be the rank of y, uniform (independent randomisation inside atoms), c = Q_k(S), and w as in (b), independent of S given v. Buyer w bids c+e, the others bid c. Revenue is R(k) + e. By (b) and because c depends on v only through y, E[M - c; w=i] = (m_N - R(k))/N, so each buyer gets at least (m_N - R(k) - e)/N.

Fixed bid d. The highest competing bid is c or c+e. Compare with D(d) = E[(v_i - d)1{c < d}]. By (a), E[v_i; S < q] = Phi(q), so D(d) = Phi(q) - d q with q = P(c < d), which is k for 0 < d <= P_k and less than k above. The payoff differs from D(d) only if d is in [c, c+e], by at most e + V om(e), om(e) = sup_d P(c in [d-e,d], c > 0) -> 0 since c has no atom above 0. At d = 0 the payoff is at most E[v_i; c = 0] = k.

So the profile is a BCCE if (m_N - R(k) - e)/N >= k + e + V om(e). By convexity R(k) <= R(K) + h ln(1/q0(k)), and R(K) = m_N - N K, so the left side minus k is at least h(1 - ln(1/q0(k))/N) - e/N. Now ln(1/q0(k)) -> L < N as h -> 0. Choose h small, then e small. Revenue R(k) + e -> R(K). Transitive invariance gives (a), and (b) with w uniform among the highest. QED

(a) alone is not enough. N = 3, v_1 = 1/2, {v_2, v_3} = {1/4, 3/4}. Here y = 1/2 and (a) holds, but buyer 1 is never highest. In section 3, P = 1/2 - K < v_1, so whenever buyer 1 wins the slack H - (min G_y - Lam M) is at least Lam/4. Hence E p >= R(K) + (Lam/4) E W_1. A BCCE with E p near R(K) < 1/2 must give buyer 1 a payoff bounded away from 0 (bid d between R(K) and 1/2), so E W_1 is bounded away from 0. So CRG > R(K).

## 5. Proof of 3 and 4

Here R* < m_N, R* > 0, and with k_i = kappa_i(R*) one has sum k_i = m_N - R*.

Necessity. Let BCCE sigma_n have revenue -> R*. Take a weak limit sigma of the law of (v, bids, winner shares); payoffs are continuous in it, so E_sigma B = R* (B the highest bid), and by the closing argument of Lemma S.1, u_i >= E[(v_i - d); M_i <= d] for all d. (If a BCCE attains R*, take it.)
1. sum u_i <= m_N - R*.
2. With G(d) = P(M_i <= d): u_i >= Phi_i(G) - d G. Hence the quantile Q_i of M_i satisfies Q_i(q) >= (Phi_i(q) - u_i)^+/q; at an atom use this at G(d-) and G(d) and convexity in G. So R* = E B >= E M_i >= R_i(u_i), and u_i >= k_i.
3. So u_i = k_i and total surplus is efficient: the good goes to a highest value.
4. Some k_j > 0. Then E M_j >= R_j(k_j) = R* = E B >= E M_j, so M_j = B with quantile (Phi_j - k_j)^+/q, which is 0 exactly up to some q_j > 0. If k_i = 0, the bid 0 gives 0 >= E[v_i; M_i = 0] >= E[v_i; B = 0] > 0. So all k_i > 0, all M_i = B, the quantiles agree: there is one q0 with Phi_i(q0) = k_i, and F_i^{-1} are equal above q0; t their value at q0.
5. For q > q0, d = Q(q): P(B <= d) = q and k_i >= E[v_i - d; B <= d] >= Phi_i(q) - d q = k_i. So {B <= d} = {v_i <= F_i^{-1}(q)} for every i. Hence max v > t implies all equal, and k_i = E[v_i; v_i <= t].

Theorem 4. If sigma attains R*, on {B = 0} = {all v_i <= t} all bid 0, each wins with chance 1/N, and step 3 forces equal values; above t they are equal. Conversely, with common values the paper's Theorem 1 gives an attaining BCCE.

Sufficiency in 3. Let A = {max v <= t}, q0 = P(A), L = ln(1/q0); off A all values equal v, with quantile x above q0. g(R) = sum kappa_i(R) + R - m_N is convex, zero at R*, negative at max_i R_i(0), so g'(R*) < 0, that is L < N. For small h > 0 take the price c: off A, c = (int_{q0}^{F(v)} x + h)/F(v); on A, independent of v with P(c <= d) = (k-h)/(k - d q0) on [0, h/q0], k = min k_i. D_i(d) = E[v_i - d; c <= d] <= k_i - h for every d: for d <= h/q0 it is P(c <= d | A)(k_i - d q0), and (k-h)(k_i - d q0) <= (k_i - h)(k - d q0); for d = price of value s it equals Phi_i(F(s)) - d F(s) = k_i - h. A highest-value buyer, chosen with shares w, bids c+e, the others c; a fixed bid then earns at most k_i - h + e + V om(e).

Shares: we need E[w_i (M - c)] >= r_i = k_i - h(1-theta), theta > 0. This is a transport problem over the sets T of highest buyers, solvable if for every set U of buyers the surplus of the states with T meeting U is at least sum_U r_i. (States with M < c lie in A, have total surplus O(h^2), and are shared equally.) Total surplus: E[c; off A] = R* + h L and E[c; A] <= h^2/k, so it is sum k_i - h L - O(h^2).
- No buyer is strictly highest almost surely on A. Take theta = (N-L)/(2N). U = all holds since L < N(1-theta). For proper U with complement U', at h = 0 the states with T inside U' lie in A and have surplus at most sum_{U'} E[v_i; A] = sum_{U'} k_i, strictly since values are positive and nobody dominates. So the margin is fixed.
- Buyer j is strictly highest on A. Then L < N-1: above t the common quantile gives E[v; not A] - R* = int_{q0}^1 x(s)(1 + ln s) ds = sum_{i != j} k_i. Since x - t >= 0 and 1 + ln s are nondecreasing and int_{q0}^1 (1+ln s) = q0 L, Chebyshev's inequality makes the right side at least t q0 L. But k_i = E[v_i; A] < t q0 for i != j. Take theta = (N-1-L)/(2(N-1)). U = all but j: surplus sum_{i != j} k_i - h L + O(h^2) against sum_{i != j} k_i - (N-1)h(1-theta), with room since L < (N-1)(1-theta). Other U without j: U' has j and another buyer, margin fixed. U with j meets every state.

So u_i >= r_i - e, above k_i - h + e + V om(e) for small e. Revenue <= R* + h L + h^2/k + e. QED

## 6. Proof of 5 and 6

5. y -> E v by the law of large numbers, so Phi(q) -> q E v uniformly. K <= m_N/N <= V/N -> 0. Hence (Phi(q)-K)^+/q -> E v for q > 0, and R(K) -> E v. With Theorem 2 this is the claim. For comparison, with a density the symmetric Bayes-Nash revenue is the mean second highest value, which tends to the top of the support. (A buyer there uses the own value; the fixed deviations of the BCCE do not.)

Existence with a reserve r > 0, for every prior. In state v let M be the highest value, w a buyer with value M and s the highest value of the others. If M < r, all bid 0. If M >= r, buyer w bids max(s, r). If s < r, the others bid 0. If s >= r, draw U uniform on (0,1], independent of v, put b = max(M - (M-s)/U, 0), and let each other buyer i bid min(b, v_i). No fixed bid d gains, state by state. When M > s >= r, w always wins and earns M - s; a bid d in [r, s) wins with probability (M-s)/(M-d) and so earns at most M - s, and a higher bid earns no more. The others never win, and winning needs a bid of at least s >= v_i. In the remaining cases the bids are immediate to check.

6. A BCCE with reserve r: bids below r cannot win. Use the dual of section 3 cut off below r: lam_r = lam 1{d > r}, mass Lam_r = Lam - kap, where kap = int_0^r lam = (1+Lam) r/(N t) (1+o(1)). The same steps give, over states with a sale, E[H; sale], with H >= A(y) - Lam_r M, A(y) = min_{p >= r} [G_y(p) - kap p]; (if M < r <= p, lower p only to r and count bids below r as r, since lam_r = 0 there; at c <= p = r the difference H - (G_y(r) - kap r - Lam_r M) is Lam_r (M - v_w) >= 0;) without a sale the deviations contribute H_0 = N int lam_r (y-d) = B(y) := G_y(r) - kap r - r(1+Lam_r), and the revenue is 0. So the revenue is at least E min{A - Lam_r M, B}. Since B >= A - r(1+Lam_r), the minimum is at least A - Lam_r M - (r(1+Lam_r) - Lam_r M)^+.

For y = x(S): the minimiser lies in [r, max(P,r)], so A(y) >= G_y(max(Q(S), r)) - kap P. Therefore the bound minus R(K) is at least
E[G_y(max(Q(S),r)) - G_y(Q(S))] + kap (m_N - P) - E(r(1+Lam_r) - Lam_r M)^+.
The first bracket is >= 0, and on {S <= q0}, where y <= t and x(q_p) >= t, it is at least (1+Lam) r (t-y)/t, so its expectation is at least (1+Lam) r P(y=0). If Lam > 0 the last term is at most (1+Lam) r (P(M=0) + o(1)), and {M=0} = {y=0}. These cancel. There remains kap (m_N - P) - o(r), and P = Q(1) = m - K <= m_N - K. QED
The case L = 0 with E v_i > r for all i: u_i <= V P(sale) and u_i >= E v_i - d - V P(sale) for d in (r, E v_i), so P(sale) is bounded below.

## 7. Numbers (independent uniform values)

| N | guarantee (Theorem 2) | Zhang's bound |
|---|---|---|
| 2 | in [0.020637151, 0.020637160] (exact enclosure) | 0.017598 |
| 3 | 0.059410 | 0.043610 |
| 5 | 0.133304 | 0.084890 |
| 8 | 0.210071 | 0.123006 |
