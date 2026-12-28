# Which value laws force the equilibrium: statements and proofs for point 9 of Problem 243

Three levels of evidence are kept apart and each result says which it has: checked in Lean; proof on paper (read by AI sessions, not by a person); computer-assisted. No result here is claimed as new beyond the fact that we did not find it. Ahunbay and Bichler (arXiv:2401.01185v4) already give another play for F(x) = x^2 numerically (Example 4.11) and another law with another play (Example 4.12).

## Setting

N >= 2 identical bidders (N = 2 for the test family and for Theorem 9). Types t_i independent uniform on (0,1), value v(t_i), v: (0,1) -> (0, infinity) strictly increasing with finite mean; F is the law of v(t). Equilibrium beta(t) = (N-1) t^(1-N) int_0^t r^(N-2) v(r) dr. Play: a signal s independent of all types; for every value of s the pairs (t_i, b_i) are independent over the bidders i; b_i >= 0; private randomness allowed. No regret, fixed bids only: for every bidder i, for almost every type t and every fixed bid d >= 0, the payoff of following is at least that of always bidding d. "Unique" means: every such play, for every signal space, has b_i = beta(t_i) almost surely for every i. These plays are not correlated equilibria.

## Results

The section numbers are those of the working text; some numbers are left out.

### 2.1 Part 1: sufficient condition, two necessary conditions, truncated normal

The setting is that above, with m = N-1, R = v - beta, W(t) = R(t) t^(N-1), M_i the highest rival bid.
#### 1. Theorem 1: a weighted sufficient condition

Status: Lean (`weighted/Main.lean`, `B81N.theorem1`, and `conditions/Main.lean`) and proof on paper.

Assume int_0^1 v(t)/t dt < infinity. Let a: (0,1) -> (0,infinity) be bounded and strictly decreasing. Put A(z) := a(beta^(-1)(z)) for z < beta(1-) =: beta1 and A(z) := 0 for z >= beta1. Condition:

(P) for all 0 < s < t < 1 and p >= 0:
a(s)(v(s)-p)/s - a(t)(v(t)-p)/t < (1/t) int_p^{beta(t)} (A(z) - a(t)) dz.

The integral is signed; it is >= 0 for every p, and it is 0 only if p = beta(t), because A - a(t) is positive below beta(t) and negative above.

Theorem 1. Under (P), every play without regret, with any tie rule, has b_i = beta(t_i) a.s.

Proof. Write l(t) := a(t)/t (decreasing) and Psi(x) := int_x^infinity A.

(a) No regret. Use only the deviation d = beta(t): u_i(t) >= R(t) H_i(beta(t)). Letting d decrease to 0 = beta(0+) gives u_i >= 0, and u_i <= v. Multiply by m l(t), integrate and sum over i. Since m a R/t = a beta', the right side is sum_i int_0^{beta1} A(z) P(M_i < z) dz = sum_i E Psi(M_i). The left side is m E[l(t_w)(v(t_w) - p)], finite by 0 <= u_i <= v and int v/t < infinity. So

m E[l(t_w)(v(t_w)-p)] >= sum_i E Psi(M_i).    (1)

(b) An inequality valid for every play with finite E[p/t_max] (here E[p/t_max] <= sum_i int v/t by u_i >= 0). Let t := t_max = max_j t_j and Q := int_p^{beta(t)} (A - a(t)) >= 0. Then

sum_i E Psi(M_i) >= m E[l(t)(v(t) - p)] + m E[Q/t].    (2)

Lemma (for c_j: (0,1) -> [0,1], cb_j := int c_j): m E[prod_j c_j(t_j) / t_max] <= sum_i prod_{j != i} cb_j.
Proof. If some cb_j = 0 the left side is 0. Put C_j(r) := int_0^{min(r,1)} c_j <= min(r, cb_j). As 1/t_max = int_0^inf 1{t_max <= r} r^(-2) dr, E[prod c_j/t_max] = int_0^inf r^(-2) prod C_j(r) dr <= int_0^inf r^(-2) prod_j min(r,cb_j) dr. Divide by prod cb_j, set x_j := 1/cb_j, r = 1/y: the integral is int_0^inf prod_j min(x_j/y,1) dy <= prod_j (int min(x_j/y,1)^N dy)^(1/N) = prod_j (N x_j/m)^(1/N) <= sum_j x_j/m. QED

Proof of (2). Fix s and z >= 0, let c_j(t_j) := P(b_j < z | t_j, s) and alpha := A(z). Pointwise
a(t) 1{p<z} = alpha 1{p<z} + (a(t)-alpha)^+ - q_z,   q_z := (a(t)-alpha)^+ 1{p>=z} + (alpha-a(t))^+ 1{p<z} >= 0.
Divide by t, take conditional expectations, multiply by m, and apply the Lemma to alpha-term (P(p<z | types, s) = prod c_j(t_j), sum_i P(M_i<z|s) = sum_i prod_{j != i} cb_j). After averaging over s:
m E[a(t) 1{p<z}/t] <= alpha sum_i P(M_i<z) + m E[(a(t)-alpha)^+/t] - m E[q_z/t].
Integrate over z in (0,Z), Z >= beta1. The left side is m E[l(t)(Z - min(p,Z))]. The alpha term is sum_i E Psi(M_i) (with M_i cut at Z). Next, int_0^Z (a(t)-A(z))^+ dz = int_{beta t}^{beta1} (a(t)-A) + a(t)(Z-beta1) = a(t)(Z - beta(t)) - Psi(beta t). And int_0^Z q_z dz = int_{min(p,Z)}^{beta t} (A - a(t)). Hence
m E[(a(t)(beta(t) - min(p,Z)) + Psi(beta t) + int_{min(p,Z)}^{beta t}(A-a(t)))/t] <= sum_i E Psi(M_i).
Now E[(Psi(beta t) - a(t) R(t))/t] = 0 for t = t_max (density N t^m): it equals N int t^(m-1) (int_t^1 a beta') dt - N int t^(m-1) a R dt, and int_0^1 t^(m-1) int_t^1 a beta' = int a beta' t^m/m = int a R t^(m-1). Replace Psi(beta t) by a(t)R(t) and let Z -> infinity (E[l(t) p] is finite). QED

(c) Conclusion. From (1) and (2), E[G - Q/t_max] >= 0 with G := l(t_w)(v(t_w)-p) - l(t_max)(v(t_max)-p). If t_w < t_max then (P), with s = t_w, says G < Q/t_max. If t_w = t_max then G = 0 <= Q/t_max. So G - Q/t_max <= 0 everywhere, hence = 0 a.s. Therefore t_w = t_max a.s. and then Q = 0 a.s., that is, p = beta(t_max).

So max_j b_j = beta(max_j t_j) a.s. Fix i and condition on (s, t_i, b_i). With positive probability all other types are below t_i, and then b_i <= p = beta(t_i); so b_i <= beta(t_i). On {t_max = t_i} the other bids are at most beta(t_j) < beta(t_i) and p = beta(t_i), so b_i = beta(t_i). This event has positive probability given (s, t_i, b_i). QED

#### 2. Two consequences

##### 2.1 v/t strictly increasing

Status: Lean (`B81N.ratio_unique`, same files); needs no differentiability.

V := v/t strictly increasing and locally absolutely continuous with V' > 0 a.e. Take a(t) := 1 - int_0^t w, w := min(V'/(2V), h), where h > 0 is integrable with int h < 1/2. Then a is strictly decreasing, a > 1/2. For s < t: a(s)(v(s)-p)/s - a(t)(v(t)-p)/t = (a(s)-a(t)) V(s) - a(t)(V(t)-V(s)) - p (a(s)/s - a(t)/t). The last term is <= 0, and (a(s)-a(t)) V(s) <= int_s^t V(s) V'/(2V) <= (V(t)-V(s))/2 < a(t)(V(t)-V(s)). So (P) holds. (The case v/t merely nondecreasing is also unique; that was known before this note and is not reproved here.)

##### 2.2 A law with unique equilibrium and v/t decreasing on (1/2,1)

Status: Lean (`condP22`, `law22`, `uniqueness_does_not_force_monotone_ratio`, same files).

v(t) := t V(t), V(t) = t for t <= 1/2, V(t) = 1/2 - eta (t - 1/2) for t > 1/2, eta := 1/500.
v is strictly increasing (on the upper part v' = V - eta t > 0). In terms of F: F(x) = sqrt(x) on [0,1/4], and F(x)/x = 1/V increases strictly on [1/4, v(1)], v(1) = 0.499.

Weight: a(t) := 1 - sigma t - r(t)/4, r(t) := min(max(4t-1,0),1), sigma := 1/1000. So 0.749 <= a <= 1, strictly decreasing, with slope at most 1 + sigma in absolute value.

Claim: (P) holds for every N >= 2. Hence this law has a unique equilibrium, although v/t is not nondecreasing.

Proof. beta(t) = m t^2/(m+2) for t <= 1/2, so beta(1/4) >= 1/48. Let s < t, D := a(s)-a(t) >= 0. The left side of (P) is
L = D V(s) - a(t)(V(t)-V(s)) - p (a(s)/s - a(t)/t),  and a(s)/s - a(t)/t >= a(t)(t-s)/(st).
The right side is RHS = (1/t) int_p^{beta t} (A - a(t)) >= 0.

Case 1, t <= 1/2. D V(s) <= (1+sigma)(t-s)/2 < 0.501 (t-s), a(t)(V(t)-V(s)) >= 0.749 (t-s). So L < 0.

Case 2, t > 1/2 and V(s) <= V(t). Then s <= 1/2, V(s) = s. Here r(t) - r(s) <= 4(1/2 - s), so D <= sigma(t-s) + (1/2 - s), and V(t)-V(s) = (1/2-s) - eta(t-1/2). Writing t-s = (t-1/2) + (1/2-s),
D V(s) - a(t)(V(t)-V(s)) <= (1/2-s)(sigma s + s - a(t)) + (t-1/2)(sigma s + a(t) eta) <= (t-1/2)(sigma/2 + eta) <= 0.0025 (t-s).

Case 3, t > 1/2 and V(s) > V(t). Then s > V(t) >= 1/2 - eta/2. If s >= 1/2: V(s)-V(t) = eta(t-s), D = sigma(t-s). If s < 1/2: V(s)-V(t) = s - 1/2 + eta(t-1/2) <= eta(t-s); also 1/2 - s < eta(t-1/2) <= eta(t-s), so D <= (sigma+eta)(t-s). In both, D V(s) - a(t)(V(t)-V(s)) = D V(s) + a(t)(V(s)-V(t)) <= ((sigma+eta)/2 + eta)(t-s) = 0.0035 (t-s).

In case 2 the p-free part of L is therefore at most 0.0025 (t-s) <= 0.0025. In case 3 s > V(t) >= 0.499, so t-s <= 0.501 and it is at most 0.0035 x 0.501 < 0.0018.
If p <= beta(1/4)/2: RHS >= int_p^{beta(1/4)} (A - a(t)) >= (beta(1/4)/2)(a(1/4)-a(t)) >= (1/96)(1/4) > 0.0026 > 0.0025 >= L.
If p > beta(1/4)/2 >= 1/96: L <= (t-s)(0.0035 - 0.749/96) < 0 <= RHS. QED

#### 3. Theorem 2: W(t)/t must be nondecreasing

Status: Lean (`necessary/Main.lean`, `B88.theorem_two`, `B88.theorem_two_C1`, `B88.corollary`) and proof on paper of the C^1 form. The Lean play differs from the one in the text.

Theorem 2 (Lean, `theorem_two`). Let N >= 2, v measurable, positive, strictly increasing and continuous on (0,1), with a strict derivative p at one point t0 where p t0 < v(t0) - beta(t0). Then there is a play without regret against fixed bids, with no ties, under every tie rule, whose bids differ from beta with positive probability (every bidder's bid differs from beta on a whole interval (X0, X1) of types).

Theorem 2, C^1 form (paper proof below; also Lean, `theorem_two_C1`). v in C^1 on (0,1), v' > 0, and t v'(t) < R(t) somewhere (equivalently (R t^(N-2))' < 0, since (R t^m)' = t^m v'). Then there is such a play.

Corollary (Lean, `corollary`; immediate from the C^1 form). For v in C^1 with v' > 0: if every play without ties and without regret against fixed bids has all bids equal to beta of the type, then (v - beta) t^(N-2) is nondecreasing.

The paper proof below proves the C^1 form, not the Lean statement with one strict derivative; for the latter see necessary/Main.lean (an exact inequality on each cell, with the error averaged over a random grid offset).

The proof first uses common cell prices with ties split equally, then removes the ties.

Proof. Take [x0,x1] in (0,1) with R - t v' >= c > 0 on it.

Cells. Let phi(t) := (t-x0)(x1-t), G' = 1/phi on (x0,x1) (G maps onto the real line), h > 0 small, theta uniform on (0,1), and J_k := G^(-1)([(k+theta)h, (k+1+theta)h)), k integer. These intervals partition (x0,x1). Let omega be another uniform variable. In cell J = [al,ga) the public bid is c_J := beta(U_J), U_J := (al^m + omega(ga^m - al^m))^(1/m).

Play. s = (theta, omega). A type in cell J bids c_J; a type outside (x0,x1) bids beta(t). Bids are a function of (s,t), so conditional independence holds.

Deviations are worth what they are in equilibrium. Fix theta, a rival profile, and d = beta(y) with y in J = [al,ga). All rivals bid below d iff every rival type is below ga, and either all are below al or c_J < d. The probability over types and omega is al^m + (ga^m - al^m) P(U_J < y) = y^m. For y outside (x0,x1) it is y^m directly. So H_i(beta(y)) = y^m for every y, and the best fixed bid at type t earns (v(t)-beta(y)) y^m maximised at y = t, that is W(t). M_i has no atoms after averaging over omega, so ties with a fixed bid have probability 0.

Following. Outside (x0,x1) a type wins iff all rivals' types are lower, so it earns exactly W(t). In cell J a type beats all rivals in lower cells, loses to higher ones and shares with those in its own cell: its win probability is
w_J = sum_k C(m,k) (ga-al)^k al^(m-k)/(k+1) = (ga^N - al^N)/(N (ga-al)),
the average of r^m over the cell. It earns u = w_J (v(t) - bb_J), bb_J := E beta(U_J). The regret condition is D(t) := u - W(t) >= 0.

Expansion. Let J = [al, al+h'], s in [0,h']. Since dW = t^m dv, D(al+s) = D(al) + int_al^{al+s} (w_J - r^m) v'(r) dr. Using beta' = m R/t, beta'' = m(t v' - (m+1)R)/t^2, w_J = al^m + m al^(m-1) h'/2 + m(m-1) al^(m-2) h'^2/6 + o(h'^2), and E[U_J - al] = h'/2 + (m-1)h'^2/(12 al) + o(h'^2), E[(U_J - al)^2] = h'^2/3 + o(h'^2), a direct expansion of D(al) = R(al)(w_J - al^m) - w_J (bb_J - beta(al)) gives: the first order cancels and D(al) = h'^2 m al^(m-2) (R - 2 al v')/12 + o(h'^2). Hence, with q := s/h',
D(al+s) = h'^2 [ m al^(m-2)(R - 2 al v')/12 + m al^(m-1) v' q(1-q)/2 ] + o(h'^2),
uniformly for al in [x0,x1] (R, v' at al).

Average over theta. For a given t, the cell containing t has length h' = h phi(t)(1+O(h)), and the position q is uniform on (0,1) up to O(h) (the fraction of G(t)/h - theta is exactly uniform; the change from G to t coordinates is O(h)). Since E q(1-q)/2 = 1/12,
E_theta D(t) = h^2 phi(t)^2 [ m t^(m-2) (R(t) - t v'(t))/12 + o(1) ] > 0
uniformly on (x0,x1) for h small. So u_i(t) >= W(t) for every t: no regret, exactly. The play pools each cell, so it is not beta.

Removing the ties. In cell J = [al, ga) let bidder i bid beta(U_J + (ga-al)^2 (ga - U_J) V_i), V_i private uniform on (0,1) (conditional independence still holds). Rivals' bids only rise, so every fixed bid wins with probability at most y^m and is worth at most W(t). By symmetry a follower still wins with probability w_J. The payment rises by at most C h'^3, against a gain of order h'^2 whose average is at least c h^2 phi^2. So there is no regret for h small, ties have probability 0, and the tie rule is irrelevant. QED

Remarks. (i) A single pool (one cell) gives no regret for small h only if t v' < R/2 (the formula at q = 0); the random offset is what reaches t v' < R. (ii) In F terms the necessary condition reads: int_{low}^x F^(N-1) / F(x) is nondecreasing, that is F(x)^N >= f(x) int^x F^(N-1). Every log-concave F satisfies it (f(x)/F(x) <= f(y)/F(y) for y < x, integrate), so it never decides log-concave laws.

#### 4. Theorem 3: the bottom of the law

Status: Lean (`bottom/Main.lean` and `conditions/Main.lean`, `B88.necessary`) and proof on paper. The Lean statement assumes only v in C^1 with v' > 0, v(0+) = 0 and finite mean, and uses a shorter play; it confirms the statement, not the expansions of 4.3 line by line.

Theorem 3. v in C^3 on (0,1), v' > 0, v(0+) = 0, and g(t) := beta(t)/v(t) - m/N > 0 on (0,x]. Then there is a play without regret different from beta, with no ties.

Note R = v(1 - N g)/N, so g > 0 means R < v/N.

Order of choices: x (any x < 1 as above), y in (x,1), a function chi, then eta, delta, delta', theta, and last eps.

##### 4.1 The play

With probability eps a pool round, otherwise a usual round. Signal: the kind of round, and in usual rounds a fair sign tau.

Usual round. Everyone bids beta(phi(t)), phi(t) := t + tau sqrt(eps) k(t). Here k(t) := sqrt(eta) t chi(t), chi >= 0 smooth enough (C^5), zero outside (x/4, y), with chi(t) = (y-t)_+^P for t >= x/2, P >= 6 so large that 2P t/(y-t) > sup_{[x/2,y]} t v'/R on [x/2,y).

Pool round. Choose delta small, delta' much smaller, theta := 4 m delta/x. With Q(q) := x - delta + q:
- t < delta': bid beta(t);
- delta' <= t < delta: bid lam(t) := [beta(delta') Q(delta')^m + int_{delta'}^t v d(Q^m)] / Q(t)^m;
- delta <= t <= x (the pool): bid beta(delta' U), where with private coins U is uniform on (0,1) with probability 1-theta, and U = (x-t)/(x-delta) otherwise;
- t > x: bid beta(t).

For uniform pool types U is uniform in both branches, so a random rival's pool bid has the law of beta(delta' Uniform). With y0 := x - delta + delta', a rival bids below b with probability q and H_i(b) = q^m, where
b = beta(q delta'/y0) for q <= y0;  b = lam(r), q = Q(r), for r in [delta', delta];  q = x for b in [lam(delta), beta(x)];  b = beta(q) for q >= x.
(lam(delta) <= v(delta) < beta(x) for delta small; all bid laws are atomless, so ties have probability 0.)

##### 4.2 Pool rounds, deviation by deviation

Types t < delta' and in [delta', delta] are exact best replies. For t < delta' the payoff at q <= y0 is (y0/delta')^m (v(t) - beta(r)) r^m with r = q delta'/y0, maximal at r = t. On [y0, x] the payoff (v(t) - lam(r)) Q(r)^m has derivative (v(t)-v(r)) d(Q^m)/dr. For q >= x it is (v(t) - beta(q)) q^m, decreasing for q > t, and at q = x it is at most the value at bid lam(delta). The same four lines with t in [delta', delta] show the maximum is at its own bid. So no fixed bid gains for t < delta.

Pool types. Following earns E[(v(t) - beta(delta' U)) (y0 U)^m] >= (v(t) - beta(delta')) y0^m K, K := (1-theta)/N + theta z^m, z := (x-t)/(x-delta). Let D_p(t) := following - R(t) x^m. Claim: D_p > 0 on [delta,x]. It is enough that
(1 - om)(y0/x)^m (1 - theta + N theta z^m) > 1 - N g(t),   om := beta(delta')/v(delta),
and (y0/x)^m >= 1 - kap, kap := m delta/x. Take r in (0,1) with (1-r)^m >= 3/(2N) and delta' so small that om <= kap/4. For t <= r x: z >= 1 - r, so the last factor is at least 1 + theta/2 = 1 + 2 kap, and (1 - kap/4)(1-kap)(1+2 kap) > 1 for small kap > 0. For t in [r x, x]: g >= g1 > 0 there, and the left side is at least 1 - om - kap - theta > 1 - N g1 for delta small. QED
Also, as delta, delta' -> 0, D_p -> v x^m g uniformly on [x/4,x]; so D_p >= c1 > 0 there with c1 independent of delta.

Any type t in [delta,1], fixed bid beta(z'): H <= x^m for z' < x and H = z'^m for z' >= x.

The priority coin theta is needed: with theta = 0, types just above delta would prefer to bid just above the bids of the lower types.

Types t > x follow beta(t) and get W(t), the same as the deviation beta(t).

##### 4.3 Usual rounds

psi_tau := phi_tau^(-1). Following wins with probability exactly t^m. A fixed bid beta(z) wins with probability psi(z)^m. Put h(z) := E_tau psi(z)^m - z^m and j(t) := E_tau beta(phi(t)) - beta(t). The gain of the fixed bid beta(z) over following is
Gu(t,z) = -L(t,z) + (v(t) - beta(z)) h(z) + t^m j(t),
L(t,z) := W(t) - (v(t)-beta(z)) z^m = m int_z^t r^(m-1)(v(t)-v(r)) dr >= 0.
h and j vanish outside (x/4,y) and are even in tau, so they are of order eps. Expanding psi(z) = z - tau sqrt(eps) k + eps k k' + ... :
h = eps [m z^(m-1) k k' + m(m-1) z^(m-2) k^2/2] + O(eps^2),  j = eps beta'' k^2/2 + O(eps^2).
With k^2 = M t^2, M := eta chi^2, and beta'' = m(t v' - (m+1)R)/t^2 one gets
Gu(t,t) = R h + t^m j = -eps D_u(t) + O(eps^2),  D_u := -(m/2) R t^m (t M' + kap(t) M),  kap(t) := t v'/R.
By the choice of chi: D_u > 0 on [x/2,y), of order eta (y-t)^(2P-1) at y; and |D_u| <= C eta on [x/4,x]. By Taylor's theorem in sigma = tau sqrt(eps) the O(eps^2) terms near y are O(eps^2 (y-t)^(4P-4)).

##### 4.4 Total gain G(t,z) = (1-eps) Gu(t,z) + eps Gp(t,z) <= 0

Gp is the pool-round gain. Choose eta so that |D_u| <= c1/2 on [x/4,x]. Then delta, delta', then eps. Constants C, c > 0 below may depend on everything chosen before eps.

A. t < x/4. j(t) = h(t) = 0, so Gu = -L + (v(t)-beta(z)) h(z), and h(z) = 0 unless z is in (x/4,y). There |h(z)| <= C eps (z - x/4)^3, while L >= c (z-t)^2 for t in [x/8, x/4) and L >= c for t < x/8. So Gu <= -L/2. If t < delta, Gp <= 0 by 4.2, done. If t in [delta, x/4): Gp <= -D_p(t) + C (t-z)^+ (from the bound H <= x^m), with D_p bounded below. So G <= (1-eps)Gu + eps(-D_p + C |z-t|). For z >= delta/2, -c' |z-t|^2 + eps C |z-t| <= eps^2 C^2/(4c') < eps D_p. For z < delta/2, L is bounded below. So G <= 0.

B. t in [x/4, x]. Gp <= -c1 + C |z-t|. Gu <= -L + eps c1/2 + C eps |z-t| + C eps^2. L >= c (z-t)^2. So G <= -c (z-t)^2 + eps C' |z-t| - eps c1/3 < 0.

C. t in (x,y). Gp(t,z) <= C (x - z)^+ (it is <= 0 for z >= x). Margin: eps D_u(t) >= c eps (y-t)^(2P-1). Write Gu(t,z) = -L + Gu(t,t) + R(t)(h(z)-h(t)) - (beta(z)-beta(t)) h(z). With |h| <= C eps (y-.)^(2P-1)_+, |h'| <= C eps (y-.)^(2P-2)_+, the last two terms are at most C eps [(y-t)^(2P-2) |z-t| + (z-t)^2]. For t <= (x+y)/2 the margin is at least c eps and everything else is at most eps C|z-t| - c (z-t)^2 <= C eps^2: done. For t > (x+y)/2: if z < x then L >= c, done; if z >= x then Gp <= 0 and
G <= -c (z-t)^2 + C eps (y-t)^(2P-2) |z-t| - c eps (y-t)^(2P-1) <= C eps^2 (y-t)^(4P-4) - c eps (y-t)^(2P-1) < 0.

D. t >= y. j(t) = h(t) = 0. For z in supp h: L(t,z) >= c [(y-z)^2 + (v(t)-v(y))(y-z)] and |h(z)| <= C eps (y-z)^(2P-1), so Gu <= -L/2. Elsewhere Gu = -L. If z >= x, Gp <= 0. If z < x, L >= c and Gp <= beta(t) x^m <= C (beta(1-) <= m int v). So G <= 0.

Bids above beta(1-) win surely in every round and pay more than beta(1-); bid 0 is the limit z -> 0. So no fixed bid gains at any type. The play differs from beta in pool rounds. QED

#### 5. The truncated normal

Status: Lean (`conditions/Main.lean`, `B88.normal_bounded`, `B88.normal_halfline`). The more general statement in the last but one paragraph has no Lean theorem of exactly that form.

Let F be N(mu, sigma^2) conditioned on [0,B] (0 < B <= infinity). v is smooth, v' > 0, v(0+) = 0, finite mean.
- mu > 0: the density increases on [0, min(mu,B)], so v is strictly concave near 0 with v(0+) = 0. So v(tU) > U v(t) for U in (0,1), and beta(t) = E v(tU) with U of density m u^(m-1) exceeds E[U] v(t) = (m/N) v(t). Theorem 3: not unique.
- mu <= 0: the density decreases strictly on [0,B], so v is strictly convex with v(0+) = 0 and V = v/t has V' = (t v' - v)/t^2 > 0. Also int v/t < infinity. Theorem 1 (through 2.1 above): unique.

The same first argument gives: if F starts at 0, has finite mean, v is C^3 with v' > 0, and F(x)/x increases strictly on some (0,x'], then uniqueness fails (the argument only needs v(tU) > U v(t)).

The direction mu <= 0 also follows from the result that v/t nondecreasing suffices (point 1 of the entry); 2.1 above gives an independent proof.

#### 7.2 The shift construction of Theorem 4, as used by Theorem 6

Status: proof on paper only. Only what the proof of Theorem 6 uses is kept. Here "pi" or "the smoothed mixture" means the play pi' of step 2 of Theorem 6, and "pool round" means a round of that play. Its properties: no ties; Delta = 0 outside [x0,x1]; H(beta s) Lipschitz, at most min(s,x0)^m for s <= x0 + e1 and equal to s^m for s >= x1; Delta piecewise continuous with finitely many jumps; bids of window types above beta(x0); C > 0 on (x0,x1]; Delta >= c0 > 0 near x0. In this text v is in C^3; step 3 of Theorem 6 treats corners.

The function K. Now Delta is that of the smoothed mixture. It is piecewise continuous with finitely many jumps, C_pi > 0 on (x0,x1] and Delta_pi >= c0/2 near x0. Approximating from below, there is a smooth lambda with lambda <= Delta - c on (x0,x1) for some c > 0 on [x0 + e0/2, x1], lambda flat (all derivatives zero) at x0 and at most c0/4 near x0, int_{x0}^t lambda/s ds > 0 on (x0,x1], and lambda(x1) < 0. Choose M >= 0 smooth, sqrt M smooth, put k := t sqrt M and K := W M; take M flat at x0, M close to K0/W in C^1 on [x0+e, y1], where K0 := (2/m) int_{x0}^t lambda/s, and M = (y-t)^{2P} near some y in (x1,1), M = 0 above y, P large as in 4.1. So that (m/2) t K' <= Delta - c/2 on [x0+e, x1], (m/2) t K' equals lambda up to a small error there, and K' < 0 on [x1,y).

The play. With probability 1 - eps a usual round with common shifts, bids beta(t + tau sqrt(eps) k(t)), tau a fair sign, k := t sqrt M (equal to t sqrt(K/W)). With probability eps a round drawn from the smoothed pi.

No regret. Let G(t,z) := (payoff of always bidding beta(z) at type t) - (following) = (1-eps) Gu + eps Gp. As in 4.3, Gu(t,z) = -L(t,z) + (v(t) - beta(z)) h(z) + t^m j(t), with h, j of order eps, supported on [x0,y], h Lipschitz with constant C eps; and Gu(t,t) = eps (m/2) t K'(t) + O(eps^2). Following minus beta(t) in the whole play is therefore eps [Delta(t) - (m/2) t K'(t)] + O(eps^2), where Delta is that of the smoothed mixture and Delta = 0 outside [x0,x1].

A. t <= x0. In pool rounds the type bids beta(t), wins with probability t^m and earns W(t), since pool bids exceed beta(x0). For z <= x0 + e1, H_pi(beta z) <= z^m, so Gp <= (v(t) - beta z) z^m - W(t) = -L <= 0 if v(t) >= beta(z), and Gp < 0 otherwise. j(t) = 0, h is supported on [x0,y] and vanishes to high order at x0, and L(t,z) >= c' (z - x0)^2 for z >= x0 >= t. So Gu <= -L/2, and G <= 0. For z > x0 + e1, L >= c' and Gp is bounded, so G < 0.

B. t in (x0, y1], y1 < y fixed with y1 > x1. The margin m(t) := -G(t,t) is at least c'' eps (the previous display, K' < 0 on [x1,y1], Delta = 0 there). Then
G(t,z) = -m(t) + (1-eps)[Gu(t,z) - Gu(t,t)] + eps [(v(t) - beta z) H_pi(beta z) - (v(t) - beta t) H_pi(beta t)]
<= -c'' eps - c' (z-t)^2 + C eps |z - t| < 0
for eps small.

C. t in (y1, y). Here t > x1, so in pool rounds the type bids beta(t) and Gp(t,z) <= (v(t) - beta z) H_pi(beta z) - R(t) H_pi(beta t). For z >= x1, H_pi(beta z) = z^m, so Gp = -L <= 0, and G <= (1-eps) Gu(t,z) - eps L with margin eps (m/2) t |K'| of order (y-t)^{2P-1}: exactly case C of 4.4. For z < x1, L is bounded below and G < 0.

D. t >= y. j = 0. Gu <= -L/2 as in case D of 4.4. For z >= x1, Gp = -L <= 0; for z < x1, L >= c (v(t) - v(x1)) + c, and eps Gp <= eps v(t), so G <= 0.

Bids above beta(1-) and near 0 are as in 4.4. The play differs from beta in pool rounds. QED

#### 7.3 Theorem 5: the dip family is unique for eta < 1/12

Status: proof on paper only.

Any tie rule.

Weight: a(t) := 1 on (0,1/4], 1/(4t) on [1/4,1/2], 1/2 on [1/2,1). It is continuous and nonincreasing. Put A := a o beta^{-1} (0 above beta1 = beta(1-)), Psi(x) := int_x^inf A, and for s < t, p >= 0,
G(s,t,p) := right side minus left side of (P) = (Y(t) + Psi(p))/t - h(s),   Y(t) := a(t) R(t) - Psi(beta t),   h(s) := a(s)(v(s) - p)/s.
Note G(s,s,p) = (1/s) int_p^{beta s} (A - a(s)) >= 0.

Claim: G(s,t,p) > 0 for all 0 < s < t < 1, p >= 0.

Case 1, t <= 1/2. Y' = a' R + a v', so dG(s,t,p)/dt = n(t,p)/t^2 with n = t (a v' + a' R) - a R + Psi(beta t) - Psi(p) >= n(t,0), as Psi(p) <= Psi(0). Here beta = t^2/3 and R = 2t^2/3. For t <= 1/4: n(t,0) = 2t^2 - 2t^2/3 - t^2/3 = t^2 > 0. For t in (1/4,1/2): t(a v' + a' R) = t/3, a R = t/6, int_0^t a dbeta = 1/48 + (t - 1/4)/6, so n(t,0) = 1/48 > 0. Hence G(s,t,p) > G(s,s,p) >= 0.

Case 2, 1/2 <= s < t. Put c := 1/2, b := beta(1/2) = 1/12. It is enough to take p = beta(tau) with tau <= 1 (for p > beta1, G increases with p). Let J := int_tau^{1/2} a dbeta - c (b - beta(tau)). Direct computation gives
G = (t-s)[-c eta + c beta(tau)/(s t)] + J/t = (c/t)[J/c - (t-s)(t eta - beta(tau)/s)],
with J = 0 for tau >= 1/2. If tau >= 1/2, beta(tau) >= 1/12 > eta s t, so G > 0.
If tau < 1/2, beta(tau) = tau^2/3 and
J/c = (1/2 - tau)^2/3 for 1/4 <= tau < 1/2,   J/c = 1/24 - tau^2/3 for tau < 1/4.
The largest value M of (t-s)(t eta - tau^2/(3s)) over 1/2 <= s < t <= 1 is at t = 1 (if positive): M = max over s of (1-s)(eta - tau^2/(3s)). So M = (eta - 2 tau^2/3)/2 if tau^2 <= 3 eta/4 (s = 1/2); M = (sqrt eta - tau/sqrt 3)^2 if 3 eta/4 < tau^2 <= 3 eta; M = 0 beyond. We show M < J/c.
- tau >= 1/4, first range: the inequality is (1/2-tau)^2 + tau^2 > 3 eta/2; the left side is at least 1/8 > 3 eta/2.
- tau >= 1/4, second range: (sqrt eta - tau/sqrt 3)^2 < (1/2 - tau)^2/3 is sqrt eta < 1/(2 sqrt 3).
- tau < 1/4, first range: 1/24 - tau^2/3 > eta/2 - tau^2/3 is eta < 1/12.
- tau < 1/4, second range: sqrt eta < 2 tau/sqrt 3, so M < tau^2/3 <= 1/24 - tau^2/3 as tau^2 <= 1/16.
- M = 0 < J/c.

Case 3, s < 1/2 < t. G(s,t,p) = G(1/2,t,p) + h(1/2) - h(s). h is continuous and nondecreasing on (0,1/2]: it is s - p/s below 1/4 and 1/4 - p/(4 s^2) above. So G(s,t,p) >= G(1/2,t,p) > 0 by case 2. QED (claim)

Uniqueness. Inequalities (1) and (2) of the proof of Theorem 1 did not use that a is strictly decreasing (nonincreasing suffices in the identity for q_z and in the two integrals over z), and int v/t < infinity. So as in (c) there, E[l(t_w)(v(t_w)-p) - l(t_max)(v(t_max)-p) - Q/t_max] = 0 with a nonpositive integrand, and (1) is an equality. The claim gives t_w = t_max a.s., and Q = int_p^{beta t_max}(A - a(t_max)) = 0 a.s.

So t_w = t_max a.s. It remains to show that b_i = beta(t_i); here N = 2.

Equality in (1) gives u_i(t) = R(t) H(beta t), H(d) = P(rival bid < d), and no regret gives u_i(t) >= sup_d (v(t)-d) H(d). So U = R H(beta t) is that supremum, and dU = H(beta t) dv. With d beta = R dt/t this gives H(beta t) = c t; bidding just above beta(1-) wins surely, so c = 1. Hence each bid has the law of beta(uniform). Since the higher type wins, u_i(t) = t (v(t) - q_i(t)) with q_i(t) = E[b_i | t_i = t], so q_i = beta. Then E(b_i - beta(t_i))^2 = E b_i^2 - 2 E[beta(t_i) q_i(t_i)] + E beta^2 = 0. QED

#### 8.1 Theorem 6

Status: proof on paper only. A sufficient condition; not shown necessary.

Hypotheses on v: continuous, strictly increasing, finite mean; on every compact subinterval of (0,1) piecewise C^5 with finitely many corners, and with one-sided derivatives bounded and bounded away from 0.

The play pi: any play (any signal), ties broken uniformly at random, such that for a window 0 < x0 < x1 < 1 (no corner of v at x0) and some c1 > 0: types outside [x0,x1] bid beta(t), types inside bid in [beta(x0) + c1, beta(x1)]. Let Delta(t) be the average over bidders of (payoff of following at type t) - (payoff of the fixed bid beta(t)), and C(x) := int_0^x Delta(t)/t dt. (C = 0 below x0.)

Theorem 6. If C > 0 on (x0,x1] and liminf_{x -> x0+} C(x)/(x - x0) > 0, then there is a play without regret different from beta, with no ties (so for any tie rule).

No bid order inside pools, no priority form, and no condition on Delta itself are needed. v need not be C^3.

Proof. A random permutation of the bidders, put in the signal, makes all bidders symmetric, with Delta the average.

Step 1, private rotation. Cut [x0,x1] into a first cell [x0, x0+e] and cells of length at most rho. Bidder i draws omega_i uniform, privately; in a cell [c, c+l) let R(t) := c + ((t - c + omega_i l) mod l). A bidder of type t now bids as the original play does at type R(t). Bids are still conditionally independent across bidders given the signal. R preserves Lebesgue measure, so the law of a rival's bid is unchanged. If q(s), p(s) are the win probability and expected payment of type s in pi, the follower at type t in cell c now earns v(t) Q_c - P_c, with Q_c, P_c the averages of q, p over c. So the new margin is Delta'(t) = v(t) Q_c - P_c - (v(t) - beta t) H(beta t).

On a cell, int_c (Delta' - Delta)/t = int_c [v(t)(Q_c - q(t)) - (P_c - p(t))]/t dt. As Q_c - q and P_c - p have mean zero on c, v(t)/t and 1/t may be replaced by their differences from a constant; v/t is Lipschitz on [x0,x1], q is in [0,1] and p in [0, beta(x1)]. So the integral is at most K |c|^2. Hence the new C_1 differs from C by at most K (e^2 + rho (x1-x0)) at cell ends, and inside a small cell by O(rho) more.

On the first cell, for e small, beta(x0+e) < beta(x0) + c1, so H(beta t) = x0^m there, and Delta(s) = v(s) q(s) - p(s) - R(s) x0^m. Averaging, Delta'(t) = (1/e) int_c Delta + O(e). And int_c Delta = int_c s dC = (x0+e) C(x0+e) - int_c C = x0 C(x0+e) + O(e^2), since C is Lipschitz and C(x0) = 0. So Delta'(t) >= x0 kappa0 - O(e) > 0 on the whole first cell, where kappa0 > 0 is below the liminf. So C_1 > 0 on (x0, x0+e]. For x in [x0+e, x1], C(x) >= min(kappa0 e, m1) for e small, with m1 > 0 (the minimum of C away from x0), and C_1(x) >= C(x) - K e^2 - K' rho > 0 once e is small and then rho much smaller.

Step 2, private jitter. Types in the window subtract tau xi from their bid, xi private uniform on (0,1). As tau -> 0 the follower's win probability tends to the one with uniform tie-breaking and his payment changes by at most tau; the fixed bid beta(t) wins with probability tending to H(beta t), except for the countably many t at whose beta(t) some bid law has an atom. So C_{1,tau} -> C_1 uniformly (dominated convergence), and Delta'_tau -> Delta' uniformly on the first cell (there H(beta t) does not change). Fix tau so small that C_{1,tau} > 0 on (x0,x1], Delta'_tau >= c0 > 0 near x0, and beta(x0+e1) <= beta(x0) + c1 - tau for some e1 > 0. Call the result pi'. Now: ties have probability 0; types outside the window have Delta = 0; H(beta s) is Lipschitz in s; H(beta s) <= min(s,x0)^m for s <= x0+e1, H(beta s) = s^m for s >= x1; Delta is continuous on each cell, so piecewise continuous with finitely many jumps. This is all that the proof of Theorem 4 uses of its pool rounds.

Step 3, shifts when v has corners. As in Theorem 4 take smooth lambda <= Delta - c (Delta now of pi'), with K0 := (2/m) int_{x0} lambda/s > 0 after x0 and lambda(x1) < 0. Fix delta > 0 small, chi a smooth function with 0 <= chi <= 1, equal to 1 within 2 delta of every corner in (x0,y) and 0 outside 3 delta, and replace lambda by lambda - E chi, E a large constant fixed first. This changes the integral by O(delta), so K0 stays positive. Let M be K0/W away from the corners and a mollification of K0/W (width much smaller than delta) within 2 delta of them; sqrt M is smooth. Where (K0/W)' is taken, it equals (2 lambda/(m t) - t^m v' K0/W)/W, so near a corner, for every value w of v' on a small neighbourhood of t,
(m/2) t (t^m w M + W M') <= (mollified lambda - E chi) + (m/2) t^{m+1} M (range of v' nearby) + o(1) <= Delta - c/2,
by the choice of E. The order of choices is E, then delta, then the mollification width, then eps. M passes from K0/W to the mollified function by a smooth cut-off between delta and 2 delta from the corner, whose derivative term is O(width/delta). Away from the corners the same holds as in Theorem 4.
In the usual round, j(t) = E beta(t +- sqrt(eps) k) - beta(t). beta is C^1 with Lipschitz derivative (beta' = m R/t, and beta'' = m (t v' - (m+1) R)/t^2 almost everywhere), so j(t) <= eps (k^2/2) sup beta'' over [t - sqrt(eps) k, t + sqrt(eps) k] + o(eps), and the margin of following over beta(t) is at least eps [Delta - (m/2) t (t^m w M + W M')] - o(eps) with w an essential value of v' near t. It is therefore at least eps c/4 on (x0, y1]. h(z) depends on k only and is as before. Near y there is no corner. Cases A to D of Theorem 4 now apply word for word: besides h, j and the margin they use v' >= c > 0 (for L(t,z) >= c (z-t)^2) and the properties of pi' listed in step 2. QED

Remarks. (i) A round with a priority order inside pools is covered: realise the order by bids z - sigma (1 - position). As sigma -> 0, C tends uniformly to the C of the priority rule, and Delta does so uniformly near x0. So a mixture of priority pools with C > 0 (positive slope at x0) satisfies the hypotheses. (ii) Rotation and jitter are enough; step 1 also shows that the lower-edge margin need only be assumed on C, through one large first cell. (iii) The condition at x0 is not automatic: a positive value of the programme on a window [y0,x1] with x0 < y0 does not give it. (iv) Theorem 6 is a sufficient condition for non-uniqueness. Its hypotheses are not shown to be necessary.

#### 8.2 Corollary 7: the dip family is not unique for every eta in [0.158, 1/3]

Status: computer-assisted (ball arithmetic) together with Theorem 6, which is on paper. 0.158 is where this mixture stops working, not a threshold.

Write the bids of a play in type units: price z = beta_eta(g). Then v_eta, beta_eta and every such price are affine in eta, and the win probabilities of a priority-pool round depend on g and the order only. So Delta(t), and C(x), are affine in eta for a fixed such mixture. If C > 0 on (x0,x1] with positive slope at x0 holds at eta_a and at eta_b, it holds in between. (So the set of eta at which a fixed type-unit play satisfies the hypotheses of Theorem 6 is an interval.)

The mixture mixh_158.txt (151 rounds, pools in [0.08, 0.99]; prices read as types g made at eta = 0.158) was checked with ball arithmetic at eta = 79/500 and at eta = 1/3 (cert_affine.py, with prices held in type units). Both runs certify Delta > 0 on the first piece above x0 and C > 0 on (x0, 0.99]:

| eta | C(0.99) | smallest C at breakpoints past x0 + 1/300 |
|---|---|---|
| 79/500 = 0.158 | 2.7919e-6 | 4.3e-9 |
| 1/3 | 3.1102e-3 | 4.3e-9 |

By Theorem 6 (remark (i)) every law of the family with 0.158 <= eta <= 1/3, corner included and not smoothed, has a second play without regret. (At eta = 1/3, v'(t) = (2/3)(1 - t) > 0 on (0,1), and Theorem 6 asks for v' bounded away from 0 only on compact subintervals. Above 1/3, v is not increasing.) Computer-assisted: the certificate is rigorous ball arithmetic on a stored mixture; Theorem 6 is by hand. File sha256: 42e2bddc660342b1f446a2b19a6bd2276f66ecb2ebc58c4cc269c8c646f984fa.


#### 9. Theorem (two bidders, F(x) = x^2)

Values independent with F(x) = x^2 on [0,1]. Let a_k = k/20 (k = 0..12), h = 1/20, and
10^4 w_k = 397, 368, 335, 307, 295, 277, 303, 338, 289, 261, 243, 123 (k = 1..12), tau = sum w_k = 221/625.

Play. With probability 1 - tau both bidders bid 2x/3 (x the own value). With probability w_k a public price c is drawn uniformly from [a_{k-1}, a_k]; a bidder with x >= c bids c, a bidder with x < c bids 2x/3. Ties among highest bids are split equally. The signal is (kind of round, c); bids are functions of (own value, signal), so (value, bid) pairs are independent given the signal.

Claim. For every value x in [0,1] and every fixed bid d >= 0, always bidding d pays at most what following pays; the expected price is 63048706171/144000000000 = 0.437838..., which is 0.820946... of 8/15.

Proof. Rivals' bids have no atom after averaging over c, so a fixed bid ties with probability 0 under any tie rule. Bids above 2/3 = max bid win surely and pay more, so take d = 2y/3 with y in [0,1]. In a price round a follower with x >= c bids c and wins with probability F(c) + (1-F(c))/2 = (1+c^2)/2; with x < c it earns what it earns in equilibrium, x^3/3. A fixed bid d wins with probability 1 if c < d, and with probability min(y,c)^2 if c >= d (only rivals below c and below y lie under it). Hence following minus deviating is
S(x,y) = L(x,y) + sum_k (w_k/h) [ int_{I_k, c<=x} ((x-c)(1+c^2)/2 - x^3/3) dc - (x - 2y/3) ( int_{I_k, c<2y/3} (1-y^2) dc + int_{I_k, 2y/3<=c<y} (c^2-y^2) dc ) ],
L(x,y) = x^3/3 - (x - 2y/3) y^2 >= 0, I_k = [a_{k-1}, a_k].
On each cell cut out by the points a_k in x and a_k, 3a_k/2 in y, S is a polynomial with rational coefficients. The program cert.py shows S >= 0 on [0,1]^2 by bisection until all Bernstein coefficients on a box are nonnegative, which implies nonnegativity on the box. Near the origin it uses y = r x and checks S(x, rx)/x^2 >= 0 for x in [0, 1/30], r in [0, 3/2]; for r > 3/2 the bid exceeds the value and S > 0 trivially. Revenue: in a price round, if both values are below c the price is 2/3 of the larger value, otherwise c, giving expectation c - (7/15) c^5. QED

Run (standard Python, about one second): near origin 5 boxes; elsewhere 273 cells, 435 boxes, depth 5; output CERTIFIED. Negative control: with all w_k raised by 10% the program stops at a box corner with S < 0. A separate floating point evaluation from the description of the play (801 values, 1201 bids, 24,000 prices) gives smallest S = 9e-10 and the same revenue.

