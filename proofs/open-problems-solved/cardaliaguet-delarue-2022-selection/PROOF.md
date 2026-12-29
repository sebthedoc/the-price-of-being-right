# Finite games need not select the minimiser in potential mean field games with d states

Status. Written by AI agents. No human expert has reviewed it. The main statements of Theorems A and B are proved in Lean 4.
Sections 9.1 and 10 say exactly what the Lean theorems state and what is proved on paper only.

## 1. The question

P. Cardaliaguet and F. Delarue, "Selected topics in mean field games", ICM 2022 (DOI 10.4171/ICM2022/17), section
4.3, consider finite state mean field games that are potential, that is, derived from a mean field control problem,
and ask which equilibria the game with finitely many players selects. On p. 3691:

> Very interestingly, this principle is consistent with the results mentioned above when the state space E is of
> cardinality 2.

and, on whether solutions selected by the large-N finite game minimise the control problem:

> The answer is yes. The same result remains open when |E| >= 3.

Their condition (4.18), p. 3690, asks the costs to be derivatives of a potential in the measure variable, and they
remark that it suffices to identify the projections orthogonal to (1,...,1). So the control problem fixes the costs
only up to a term that is the same in all states, and two choices are natural: the derivative with mean zero over
the states, and the one that vanishes in all states but one. Section 1.1 (p. 3664) describes, for diffusions, the
N-player game with Markov closed-loop controls in which each player's cost is evaluated at the empirical measure of
the other players. Section 4.3 does not write the finite game out. We take the finite state analogue; that is our reading.

With mean zero the answer is no for some analytic potential costs, for every number of states d >= 2 (Theorem A).
With the other choice the answer is also no, for a moderate cost which is the same for every d (Theorem B).

The mechanism in Theorem A. Think of a room that people may leave. Having stayed costs more than having left, very
much more if hardly anyone else stayed. Part of this difference is paid to those who left: they receive a bonus
-g/d, which is large when hardly anyone stays. A planner who counts everyone's effort lets almost half stay. In the
game each departure is a jump that changes the final bill of everyone, inside and outside. These jumps carry the
great urgency of an almost empty room back to the full one, so people rush out. More players means smaller jumps but
more of them, and the effect remains. The proof uses this bonus. Nothing is claimed for this cost without it.

In Theorem B there is no bonus and the error goes the other way: the planner empties state 0 almost completely,
while in the game more than a third of the players stay.

## 2. Setting

States E = {0, 1, ..., m}, d = m+1 >= 2. N = M+1 players. A player in any state may move to any other state. The
horizon is T = 1/m.

The N-player game. A strategy of player i gives, for each time tau in [0,T] and each joint state z = (z^1,...,z^N),
rates alpha_k >= 0 (measurable and bounded in tau) of moving to the states k other than z^i. Player i minimises the
expectation of

    integral_0^T (1/2) sum_k alpha_k^2 dtau  +  F_{z^i(T)}(mu(T)),

where mu(T) is the empirical distribution of the OTHER M players at time T. A Markov perfect equilibrium is a
profile of such strategies that is a Nash equilibrium from every initial time and joint state.

The cost. g is a positive nonincreasing function on [0,1], G(y) = integral_0^y g, and Phi(mu) = G(mu_0). The
derivative of Phi with mean zero over the states is

    F_0(mu) = g(mu_0) (d-1)/d,        F_j(mu) = - g(mu_0)/d        (j = 1,...,m).

Two choices of g, with a parameter A:

- smooth: g(y) = 1 + (A-1) exp(-2 A y), with A = 6000 d^2 and M >= 8A;
- step: g = A on [0, 1/(2A)] and g = 1 beyond, with A = 1000 d^2 and M >= 4A.

In both cases g(0) = A and g >= 1. The smooth g is analytic and strictly decreasing, so Phi is analytic. For the
step cost Phi is only Lipschitz, with a kink at mu_0 = 1/(2A); F is its mean-zero derivative away from that point.

The control problem. A planner moves a distribution mu(tau) on E with rates alpha_{kl}(tau) >= 0 (integrable, with
finite cost) from k to l, so that mu_k' = sum_{l != k} (mu_l alpha_{lk} - mu_k alpha_{kl}), pays

    integral_0^T (1/2) sum_k mu_k sum_l alpha_{kl}^2 dtau  +  Phi(mu(T)),

and u(x) denotes the least cost from a distribution with mu_0 = x. (See section 4.) Its derivative u'(x) is the difference between the value of state 0 and of any other state
in the mean field game solution that the control problem selects.

## 3. Theorem A

Notation. s = m (T - tau) is rescaled time to go, so s = 1 at the start and s = 0 at the end.
Z(s,v) = v/(1 + v s/2) solves dZ/ds = -Z^2/2, Z(0,v) = v.

THEOREM A. Let d >= 2 and let g, A, M be as in either line of section 2. Then:

(a) The N-player game has exactly one Markov perfect equilibrium (up to null sets of times).

(b) Values. For every joint state, a player with c other players in state 0 has, at the start, V_state0 - V_statej
>= 1.99 for every j = 1,...,m and every c = 0,...,M. (V_statek is the player's value when placed in state k, the
others unchanged.)

(c) Control problem. Let x be in [1/2,1] (smooth) or in [0.4,1] (step). From any initial distribution with mu_0 = x
there is exactly one minimising flow (the shares mu_k and the fluxes mu_k alpha_{kl}). Its share of state 0 ends at
least at 0.44 x (smooth), exactly at 4x/9 (step), and is never below its final value. u'(x) = 2/3 for the step cost,
and |u'(x) - 2/3| < e^(-97) for the smooth one; at x = 1 this is the left derivative.

(d) Paths. Start the game with k0 >= 1 players in state 0 and let x = k0/N. With probability at least
1 - exp(-k0/170) the share of players in state 0 is below 0.3 x at time T/2, hence throughout [T/2, T]. So for x as
in (c), on that event the minimiser's share exceeds the game's share by more than 0.14 x throughout [T/2, T].

So for all large N the equilibrium of the N-player game stays away from the minimiser, both in the value
differences and in the path of the empirical distribution.

## 4. The control problem (proof of (c))

Let out(tau) be the total rate out of state 0 and y the solution of y' = -y out, y(0) = x. Since mu_0' >=
-mu_0 out, we have y <= mu_0. By Cauchy-Schwarz over the m other states, the running cost is at least
(1/2) mu_0 out^2/m >= (1/2) y out^2/m. With r = sqrt y one has y out^2 = 4 r'^2, so the running cost is at least
integral (2/m) r'^2 >= (2/(mT)) (sqrt x - r(T))^2 = 2 (sqrt x - r(T))^2. Since G is strictly increasing,
Phi(mu(T)) = G(mu_0(T)) >= G(y(T)). Hence the total cost is at least f(r(T)), where

    f(r) = G(r^2) + 2 (sqrt x - r)^2,        r in [0, sqrt x].

For r_T > 0 the value f(r_T) is attained: let r be linear from sqrt x to r_T and move mass from 0 to each other
state at rate out/m, out = -2 r'/r. So u(x) = min f once the minimiser is positive, as shown below. In a minimising
flow all inequalities are equalities: nothing returns to state 0 (else mu_0(T) > y(T)), nothing leaves states
1,...,m (such moves cost something and were dropped), r is linear, and the rates to the m states are equal. So if f
has one minimiser, the minimising flow is unique. Its share of state 0 is r^2, decreasing.

Step cost, x in [0.4,1]. Here y0 = 1/(2A) and G(y) = A min(y,y0) + max(y - y0, 0). On r^2 <= y0,
f(r) = A r^2 + 2 (sqrt x - r)^2 >= A x/(1 + A/2), the minimum of this quadratic over all r. On r^2 >= y0,
f(r) = 3 (r - 2 sqrt x/3)^2 + 2x/3 + (A-1) y0, minimal at r = 2 sqrt x/3, which satisfies r^2 >= y0. The inequality
A x/(1 + A/2) > 2x/3 + (A-1) y0 is equivalent to x > 3/8 + 3/(4A), true for x >= 0.4 and A >= 4000. So the
minimiser is unique, the final share is 4x/9, and near x one has u(x) = 2x/3 + (A-1) y0, so u'(x) = 2/3.

Smooth cost, x in [1/2,1]. Now G(y) = y + k (1 - exp(-2Ay)) with k = (A-1)/(2A) < 1/2, and A >= 24000. With
r* = 2 sqrt x/3,

    f(r) = 2x/3 + 3 (r - r*)^2 + k (1 - exp(-2 A r^2)).

A minimiser has f(r) <= f(r*) <= 2x/3 + k, so 3 (r - r*)^2 <= k exp(-2Ar^2) <= exp(-2Ar^2)/2. If r <= 0.045, the
left side is at least 3 (0.471 - 0.045)^2 > 1/2, impossible. So r > 0.045, exp(-2Ar^2) <= e^(-97), and
|r - r*| <= e^(-48). Hence r > 0.47 and the final share r^2 is at least 0.44 x. For 0.4 <= r <= 1,

    f''(r) = 6 + k (4A - 16 A^2 r^2) exp(-2Ar^2) >= 6 - 8 A^2 exp(-0.32 A) > 0,

so the minimiser is unique. By the envelope theorem u'(x) = 2 (1 - r/sqrt x). The first order condition
r (2 + g(r^2)) = 2 sqrt x then gives

    u'(x) - 2/3 = (4/3) k A (r/sqrt x) exp(-2 A r^2),

which is far below e^(-97) because r > 0.47. This proves (c).

## 5. The equilibrium (proof of (a))

Fix the strategies of the others. Player i solves a finite state control problem with rates bounded in time, and its
value U^i(tau,z) is the absolutely continuous solution of the dynamic programming equation, which holds for almost
every tau. For any strategy alpha of player i, the cost from (tau0,z) exceeds U^i(tau0,z) by the expectation of

    integral sum_k [ (alpha_k - p_k)^2/2 + alpha_k q_k ] dtau,   p_k = (U^i(z) - U^i(z^{i to k}))_+,
                                                                q_k = (U^i(z^{i to k}) - U^i(z))_+,

taken along the path. So the optimal rates are p_k. Since all rates are bounded, a path started at (0,z) stays at z
up to any time tau <= T with positive probability. Hence optimality from every time and state forces alpha^i_k = p_k
for almost every tau at every z. So in a Markov perfect equilibrium the values solve one closed system, the Nash
system,

    m dU^i(z)/ds = sum_{j != i, k} a^j_k(z) (U^i(z^{j to k}) - U^i(z)) - (1/2) sum_k a^i_k(z)^2,
    a^j_k(z) = (U^j(z) - U^j(z^{j to k}))_+ ,        U^i(0,z) = F_{z^i}(mu^i(z)),

where mu^i is the empirical distribution of the others. Its right side is continuous in U, so the equations hold at
every time, and locally Lipschitz, so there is at most one solution. Conversely, by the identity above a solution
gives an equilibrium. So (a) follows once a solution exists on [0,1].

The ansatz. Let c be the number of OTHER players in state 0. Put U^i = V_c(s) if z^i = 0 and U^i = W_c(s)
otherwise, and let lam_c = V_c - W_c. Suppose lam_c >= 0. Then the only moves are from 0 to each of the m other
states, at rate lam_c. A player in state 0 with c others there sees each of those c players leave at rate
m lam_c. A player outside state 0 who counts c players in it sees each leave at rate m lam_{c-1}. So the Nash system
becomes, for c = 0,...,M, with ' = d/ds,

    V_c' = -lam_c^2/2 + c lam_c (V_{c-1} - V_c),        V_c(0) = g(c/M) (d-1)/d,
    W_c' = c lam_{c-1} (W_{c-1} - W_c),                 W_c(0) = - g(c/M)/d.

Here and below a term with the factor c or (c-1) equal to zero is absent. For c >= 1 put b_c = lam_{c-1} - lam_c,
w_c = W_c - W_{c-1}, J = (A-1)/d and pi_c = w_c/J. Subtracting the two equations gives

    lam_c' = -lam_c^2/2 + c b_c (lam_c + J pi_c),              lam_c(0) = g(c/M),                      (1)
    pi_c'  = (c-1) lam_{c-2} pi_{c-1} - c lam_{c-1} pi_c,      pi_c(0) = (g((c-1)/M) - g(c/M))/(A-1).  (2)

Existence and signs, by induction on c. lam_0 = Z(s,A). Given the functions of index below c with
0 <= lam <= A and pi >= 0: (2) is linear in pi_c with a nonnegative source, so pi_c exists for all s and is
nonnegative. Equation (1), with b_c = lam_{c-1} - lam_c, has a local solution. At lam_c = 0 its right side is
c lam_{c-1} J pi_c >= 0, and at lam_c = A it is -A^2/2 + c (lam_{c-1} - A)(A + J pi_c) <= 0. So lam_c stays in [0,A]
and exists for all s. Then W solves a linear system, and V = W + lam solves the V equations. So the solution exists,
which proves (a). Moreover b_c >= 0, again by induction, since

    b_c' = -(lam_{c-1} + lam_c) b_c/2 + (c-1) b_{c-1} (lam_{c-1} + J pi_{c-1}) - c b_c (lam_c + J pi_c)

and b_c(0) >= 0.

It remains to bound lam_c from below, since V_state0 - V_statej = lam_c.

## 6. The barrier

Put T_n = 1 - sum_{c=1}^n pi_c for n = 0,...,M. By (2), T_n' = n lam_{n-1} pi_n >= 0, and
T_n(0) = (g(n/M) - 1)/(A-1) >= 0. So T_n is nonnegative and nondecreasing in s, and T_n >= T_M. 

LEMMA 1. For all n <= M and s >= 0:     lam_n(s) >= Z(s, 1 + J T_n(s)).

Proof. Let v_n = 1 + J T_n, u_n = Z(s,v_n) and D_n = lam_n - u_n. Then D_0 = Z(s,A) - Z(s,1+J) >= 0, and
D_n(0) = (1 - 1/d)(g(n/M) - 1) >= 0. For n >= 1 let rho = (1 + v_n s/2)^(-2) <= 1 and Delta = u_{n-1} - u_n. Since
v_{n-1} = v_n + J pi_n, direct computation gives

    Delta = J pi_n / ((1 + v_n s/2)(1 + (v_n + J pi_n) s/2)) >= 0,
    rho J pi_n - Delta = Delta J pi_n s/(2 + v_n s).                                                    (3)

The derivatives of Z are dZ/ds = -Z^2/2 and dZ/dv = (1 + v s/2)^(-2), so u_n' = -u_n^2/2 + rho J n lam_{n-1} pi_n.
Insert lam_{n-1} = lam_n + b_n and b_n = D_{n-1} - D_n + Delta:

    D_n' = (u_n^2 - lam_n^2)/2 + n lam_n (b_n - rho J pi_n) + n pi_n b_n J (1 - rho).

Using (3), lam_n = u_n + D_n, and the identity rho + u_n s/(2 + v_n s) = 2/(2 + v_n s), this is

    D_n' = P D_{n-1} - Q D_n + R,
    P = n lam_n + n pi_n J (1 - rho) >= 0,
    R = n pi_n Delta J v_n s/(2 + v_n s) >= 0,
    Q = P + (lam_n + u_n)/2 + n pi_n Delta J s/(2 + v_n s).

If D_{n-1} >= 0 then D_n' >= -Q D_n, and D_n(0) >= 0 gives D_n >= 0. QED

## 7. The mass passes M

Fix 1 <= n1 < M. Let qi_n, n1 < n <= M, solve (2) with qi_{n1} = 0 and qi_n(0) = pi_n(0). Put mu = T_{n1}(0),
m1 = sum_{n1 < n <= M} qi_n, and S_n = mu - sum_{n1 < c <= n} qi_c. The difference pi - qi solves the same
cooperative system with nonnegative data, so 0 <= qi_n <= pi_n. Also S_n' = n lam_{n-1} qi_n >= 0 and S_n >= 0.
Finally (T_n - S_n)' = n lam_{n-1} (pi_n - qi_n) >= 0 and T_n(0) = S_n(0) for n >= n1, so S_n <= T_n.

LEMMA 2. Let Vbar(s) = integral_0^1 Z(s, 1 + J mu a) da. Then sum qi_n lam_{n-1} >= m1 Vbar (sums over
n1 < n <= M).

Proof. By Lemma 1 and S <= T, lam_{n-1} >= Z(s, 1 + J S_{n-1}), and S_{n-1} = S_n + qi_n. As Z increases in v,
qi_n Z(s, 1 + J S_{n-1}) >= integral from S_n to S_{n-1} of Z(s, 1 + J t) dt. Summing gives the integral over
[S_M, mu], an interval of length m1. The average of an increasing function over the upper part of [0,mu] is at least
its average over [0,mu], which is Vbar. QED

LEMMA 3. H = sum_{n1 < n <= M} qi_n/(n-1) satisfies H' <= -Vbar H.

Proof. Let h_n = 1/(n-1). Summation by parts in (2) gives

    H' = sum_{n < M} n lam_{n-1} qi_n (h_{n+1} - h_n) - M lam_{M-1} qi_M h_M.

Here n (h_{n+1} - h_n) = -h_n and M >= 1, so H' <= -sum lam_{n-1} qi_n h_n. Both lam_{n-1} and h_n are
nonincreasing in n (b >= 0). Chebyshev's sum inequality with weights qi_n gives
m1 sum qi lam h >= (sum qi lam)(sum qi h) >= m1 Vbar H. If m1 = 0 then H = 0. QED

Consequently H(s) <= H(0) exp(-L(s)),
L(s) = integral_0^s Vbar, and H(0) <= mu/n1. Exchanging the integrals,
L(s) = integral_0^1 2 ln(1 + (1 + J mu a) s/2) da, and 1 + (1 + J mu a) s/2 >= 1 + (J mu s/2) a. For c > 0 one has
integral_0^1 ln(1 + c a) da = ((1+c)/c) ln(1+c) - 1 >= ln c - 1. So, for mu > 0 and s > 0,
exp(-L(s)) <= (2e/(J mu s))^2. Since h_n >= 1/(M-1) on the range,

    (P)     m1(s) <= mu ((M-1)/n1) (2e/(J mu s))^2.

## 8. Values (proof of (b))

Let y1 = 1/(2A), mu* = 1 for the step cost, and y1 = 1/(4A), mu* = e^(-1/2) for the smooth cost. In both cases
mu* = (g(y1) - 1)/(A - 1). Take n1 = floor(y1 M). As M >= 2/y1, we have n1 >= y1 M/2 >= 1, (M-1)/n1 <= 2/y1, n1 < M,
and mu = T_{n1}(0) >= mu* because n1/M <= y1.

At s = 1/2 the condition (2e/(J mu /2))^2 <= y1/4 reads J mu >= 8e/sqrt(y1). It suffices that J mu* >= 8e/sqrt(y1).
Step: 8e/sqrt(y1) = 8 e sqrt(2A) <= 30.76 sqrt A, and J = (A-1)/d with A = 1000 d^2 exceeds it.
Smooth: 8e/sqrt(y1) = 16 e sqrt A <= 43.5 sqrt A, and J e^(-1/2) with A = 6000 d^2 exceeds it.

So by (P), m1(1/2) <= mu (2/y1)(y1/4) = mu/2. Hence T_M(1/2) >= S_M(1/2) = mu - m1 >= mu*/2. Since T_M is
nondecreasing and T_n >= T_M, Lemma 1 gives

    lam_n(s) >= Z(s, v)   for all n <= M and s >= 1/2,     v = 1 + J mu*/2.                              (4)

In both cases v >= 999. At s = 1, Z(1,v) = 2 - 4/(v+2) >= 1.99. This proves (b).

## 9. Paths (proof of (d))

In equilibrium the number K of players in state 0 is a Markov chain. In the elapsed variable t = 1 - s it falls from
K to K-1 at rate K r_K, r_K = lam_{K-1}(s). With P_k the probability that K = k, and P_{k0+1} = 0,

    dP_k/dt = (k+1) r_{k+1} P_{k+1} - k r_k P_k,        0 <= k <= k0.

For t in [0,1/2] let q(t) = exp(-integral_t^{1/2} Z(1-t', v) dt'), z = 5/4 and phi(t,k) = (1 + (z-1) q(t))^k. Then

    d/dt sum_k P_k phi(t,k) = sum_k P_k k (z-1) q phi(t,k-1) (Z(s,v) - r_k) <= 0

by (4). So the expectation of z^K at s = 1/2 is at most (1 + (z-1) p)^{k0}, where

    p = q(0) = ((1 + v/4)/(1 + v/2))^2 = (1/2 + 1/(v+2))^2 <= 0.2512.

By Markov's inequality the probability that K >= 0.3 k0 at s = 1/2 is at most
(1.25^(-0.3) (1 + 0.25 times 0.2512))^{k0} <= exp(-0.006 k0) <= exp(-k0/170). K never increases. This proves (d),
using (c) for the last sentence: on this event the minimiser's share is at least 0.44 x and the game's below 0.3 x.

### 9.1 What is verified in Lean

In Lean 4 the theorem MZ.main (file MZFINAL.lean) proves Theorem A for every m >= 1, both costs and all M in the
stated ranges, in this form.

(a) The Nash system has a solution on [0,T], and only one.
(b) As stated, for every joint state and every j = 1,...,m.
(c) The least cost is attained. Every minimising flow has the same final share of state 0 (4x/9 for the step cost, at
least 0.44 x for the smooth one) and is never below it. u is differentiable at x with the derivatives stated.
(d) For every joint state at the start: the forward equation of the Markov chain on the joint states has a solution
from it; every solution is a probability; and at each time in [T/2,T] it gives probability at most exp(-k0/170) to
having at least 0.3 k0 players in state 0. Whenever fewer than 0.3 k0 players are in state 0, the minimising flow from
x = k0/N is more than 0.14 x above their share at every time.

The flows in Lean have square integrable rates. On paper only: that an equilibrium in strategies is a solution of the
Nash system (section 5); that the forward equation gives the law of the players' states; that one event serves all of
[T/2,T], which holds because K never increases; and the uniqueness of the whole minimising flow. Also on paper only is the converse, that a solution of the Nash system
gives an equilibrium. No sorry; the only
axioms are propext, Classical.choice and Quot.sound. MZFINAL.lean uses EXIT, EXITD, GENG, COUNT (hashes in section 10)
and

    MZ.lean         a57856ff3ee4bca524af63eed77be93e9d43e833b6e8b57c7ec598a96734ff15
    MZPATH.lean     e91507251b571ffa7f26bedac1ddb3671af8780a0c0bfdeb583b5bd49487305b
    MZGAME.lean     3ac731ef55739f25bf30f54ad751cd8cadd8ca5681bd91fafd4d6fe4b55ddaf9
    MZPLAN.lean     5e63f6e17ae06d953faca90863492a0dbe725a0c78c1b982ef0ec4441cff9a37
    LAWG.lean       9ac30aef61b6c5801640d14820b263a02672cb0d9e3ddde522fa0ee00e65f0b2
    MZFINAL.lean    fff87e1ea9c82119ea740c0fa44bd08fd5c05980f8644689b6588b7e41be45bb

## 10. Theorem B: the other normalisation

The control problem does not see a term of F that is the same in all states. The finite game does, because the term
changes when another player moves. So one may ask whether Theorem A rests on the mean-zero choice. With F =
(g,0,...,0) and the g of Theorem A nothing is claimed. With another cost the same conclusion holds.

Let F = (h(mu_0), 0, ..., 0), where h = 14 on [0,1/24], h is linear from 14 down to 2/7 on [1/24,1/18], and h = 2/7
on [1/18,1]. Put H(y) = integral_0^y h and Phi(mu) = H(mu_0). Then Phi is C^1 with Lipschitz derivative, and F is
its derivative up to a multiple of (1,...,1). Let d = m+1 >= 2, N = M+1, T = 3/m; game and planner are otherwise as
in section 2. 

THEOREM B. Let M >= 10^6.

(i) The Nash system has a solution on [0,T], and only one; it gives a Markov perfect equilibrium.

(ii) Paths. Start from any joint state with at least 4N/5 players in state 0. With probability at least 0.999 at
least 0.37 N players are still in state 0 at time T, hence at all times before.

(iii) Planner. From a distribution with mu_0 = x in [4/5,1] there is exactly one minimising flow. It costs 7x/11 and
ends with share x/484 in state 0 (at most 0.0021).

(iv) Values. At the start, when a share x >= 4/5 of the other players are in state 0, V^0 - V^k lies between 0.2 and
0.201 for every k >= 1. The planner's value has derivative 7/11 = 0.636 there.

In Lean 4 the theorem COUNT.theoremB (file THMB.lean) proves, for every m >= 1 and M >= 10^6: existence and
uniqueness of the solution of the Nash system; (ii), for every solution of the forward equation of the Markov chain on
the joint states; the least planner's cost 7x/11 from the game's own initial share x, attained, and that every
minimiser ends with a share below 1/100, while every flow which ends with share at least 0.37 costs at least 27/200
more; and (iv), with the planner's derivative in COUNT.planner_value_deriv. The flows in Lean have square integrable
rates. On paper only: that an equilibrium in strategies is a solution of the Nash system and that a solution gives an
equilibrium (section 5), the uniqueness of
the minimising flow and its exact final share x/484. No sorry; the only axioms are propext, Classical.choice and
Quot.sound. Files and sha256:

    EXIT.lean       5d8467ddca6f24c87c5451c71d37e56a37e92dfd328b2fef3f655542ddf094fd
    EXITD.lean      23371586905d1bce203b4e4413f5cd351be9a85bd21fb9bdde1e518433cb2a63
    PATH.lean       4cad4bb68a6feb6860b16a555b8f04e7a2272709ec345d6527591f805b2ddf05
    BARRIER.lean    4212ae2b3b47b1079ac9e655c3f86916e98b8e37a6356c66cff97630a207a883
    COUNT.lean      430cf8931084ea0940c89f64e3024227c716e20972418ad4bca54b1e82de723f
    GENG.lean       6df261e90fedda98d578259fa8d8f8c77b68aba55423aed840ee9a7c8b472aae
    COUNTJOIN.lean  5a61057ef757d0e16793a2049fb80c9cdb9c71afcdf078ea205e2d66d244d3da
    THMB.lean       8f83ad330c64df97191f12019c2271e428cef4f2cdf122dc649225d622363292

### 10.1 Reduction

Let s = m (T - tau) run from 0 to 3 as time to go, p(s) = Z(s,14) and q(s) = Z(s,2/7). The ansatz of section 5 with
V_c = lam_c and W_c = 0 solves the Nash system if lam_c >= 0 and

    lam_n' = -lam_n^2/2 + n lam_n (lam_{n-1} - lam_n),      lam_n(0) = h(n/M),     0 <= n <= M.

By induction on n this has a global solution with 0 <= lam_n <= lam_{n-1} <= lam_0 = p: the argument of section 5
applies with J = 0. Also (lam_n - q)' >= -(lam_n + q)(lam_n - q)/2, so q <= lam_n. This gives (i), and
V^0 - V^k = lam_n(3) at the start, n the number of other players in state 0.

### 10.2 Planner

The argument of section 4 up to the function f, with mT = 3, gives u(x) = min over 0 <= r <= sqrt x of
f(r) = H(r^2) + (2/3)(sqrt x - r)^2. One has H(y) = 14 y for y <= 1/24 and H(y) = 2y/7 + 2/3 for y >= 1/18. On
r^2 <= 1/24, f = 14 r^2 + (2/3)(sqrt x - r)^2 has its only minimum at r = sqrt x/22, with value 7x/11. For
1/24 <= r^2 <= 1/4, H >= 7/12 and (2/3)(sqrt x - r)^2 >= (2/3)(sqrt 0.8 - 1/2)^2 > 0.1, so f > 0.68 > 7/11. For
r^2 >= 1/4, f >= H(1/4) > 0.73. So the minimiser is r = sqrt x/22, and the flow is unique as in section 4. This is
(iii).

### 10.3 The barrier

Here t stands for time to go in [0,3], a = p(t), b = q(t), R = ln(a/b). R decreases from R(0) = ln 49 to
R(3) = ln(35/11), b >= 1/5 and a - b <= 14. Put y1 = 1/18 + 1/1000 and

    f(t) = M y1 (R(0)/R(t))^(17/8),     th_n = exp(R (n - f)),     L_n = (a + b th_n)/(1 + th_n),
    delta = 9604 (M+1) 49^(-M/288),     rho = 14 * 49^(-M/1000) + 5 delta,     U_n = L_n + rho.

For M >= 10^4, rho < 10^(-15). We show lam_n <= U_n.

Comparison. If U_n >= 0, U_n(0) >= lam_n(0) and U_n' >= -U_n^2/2 + n U_n (U_{n-1} - U_n), then D_n = U_n - lam_n
satisfies D_n' >= [-(U_n + lam_n)/2 + n (lam_{n-1} - U_n - lam_n)] D_n + n U_n D_{n-1}. So D_n >= 0 by induction
on n.

Data. If n <= M/18, then th_n(0) <= 49^(-M/1000), so U_n(0) >= 14 - 14 th_n + rho >= 14 >= h. If n > M/18, then
h(n/M) = 2/7 <= L_n(0).

Identity. Since th_{n-1} = th_n b/a, one has Delta := L_{n-1} - L_n = th (a-b)^2/((a + b th)(1 + th)) >= 0 (th = th_n).
Differentiating L = b + (a-b)/(1+th) and using (fR)' = 9 f (a-b)/16,

    E_n := L_n' + L_n^2/2 - n L_n Delta = th (a-b)^2 (9f/8 - n - 1) / (2 (1+th)^2).

The inequality for U says E_n + rho L_n + rho^2/2 - n rho Delta >= 0.

If n + 1 <= 17f/16, then E_n >= th (a-b)^2 f/(32 (1+th)^2) and n rho Delta <= rho n th (a-b)^2/(b (1+th)^2). Since
rho <= b/34, E_n >= n rho Delta.

If n + 1 > 17f/16, then n - f > f/16 - 1. Also R f >= R(0) f(0), so th_n >= exp(f(0) R(0)/16 - R) >=
49^(M/288 - 1). Hence E_n >= -delta/2, n Delta <= n (a-b)^2/(b th) <= delta/b and L_n >= b. The left side is at
least -delta/2 + rho (b - delta/b) >= 0. QED

Consequence. If n/M >= f/M + 1/100, then th_n >= exp(R(3) M/100), so lam_n <= b + 14/th_n + rho <= b + 1/1000. At
t = 3 one has f/M < 0.745 and b = 1/5. With q <= lam_n this is (iv).

### 10.4 The count

Now s = m tau is elapsed time in [0,3], so the time to go is 3 - s. The number K of players in state 0 only falls,
by one at a time, at rate r_K(s) = K lam_{K-1}(3-s) per unit of s. Put

    qf(s) = 0.799 ((10-s)/10)^(17/8),     nu(s) = 2/(10-s) + 1/1000.

Here 2/(10-s) = q(3-s), and qf >= 0.37 on [0,3].

Rate. If (K-1)/M >= qf(s) - 10^(-5), then r_K <= K nu. It is enough that f(t)/M + 1/100 <= qf(s) - 10^(-5), t = 3-s.
The product (7+t) R(t) does not increase, its derivative being ln x + 1 - x <= 0 with x = a/b = 7(7+t)/(1+7t). So
(7+t) R(t) >= 10 R(3), whence R(0)/R(t) <= 3.39 (7+t)/10 and f/M <= 0.761 ((7+t)/10)^(17/8). Since
((7+t)/10)^(17/8) >= 0.46, the difference to qf is at least 0.038 * 0.46 > 0.0101.

One test function. Let N = M+1, lm = N exp(-N/6000), P(s,k) = exp(-(k - N qf(s))/64),
Phi = 1 - P - lm (3-s) and W = (max(Phi,0))^2. We show

    d_s W(s,k) + r_k(s) (W(s,k-1) - W(s,k)) >= 0,     0 <= k <= N.                                        (5)

The function y -> (max(y,0))^2 is convex and differentiable, so it suffices that d_s Phi + r_k (Phi(s,k-1) -
Phi(s,k)) >= 0 when Phi(s,k) > 0. With e = exp(1/64) - 1 <= 65/4096 this reads

    r_k P e <= P N (17/8) qf / (64 (10-s)) + lm.

For k = 0 it is clear. If Phi > 0, then P < 1, so k > N qf and (k-1)/M >= qf - 10^(-5); hence r_k <= k nu. If
k <= (33/32) N qf, then nu <= 2.01/(10-s) and k nu e <= (33/32)(2.01)(65/4096) N qf/(10-s) <= (17/8) N qf/(64 (10-s)).
If k > (33/32) N qf, then P <= exp(-N qf/2048) <= exp(-N/6000), while k nu e <= N. So the left side is at most lm.
This proves (5).

End. By (5), the expectation of W(s,K(s)) does not decrease. At s = 0, K >= 0.8 N gives P <= exp(-0.001 N/64) and
W >= 0.999. At s = 3, W <= 1, and W = 0 unless K > N qf(3) >= 0.37 N. So P(K(3) >= 0.37 N) >= 0.999. This is
(ii). QED

## 11. What the two theorems give together

For each of the two natural representatives of the derivative, and for every d >= 2, there is a potential cost for
which the finite game does not select the minimiser, in values and in paths. So neither choice, made once for all
costs, restores the principle. The two costs are different: no single cost is treated here under both
representatives, and nothing here is a statement about every representative.

## 12. Two states

The survey's "yes" follows a mention of results proved for particular examples and may be meant only for them.
Read as a statement about every potential two-state game, it is contradicted by Theorem A with d = 2. The theorems it rests on are not contradicted. The finite state ones each treat one linear, symmetric cost:

- Cecchin, Dai Pra, Fischer and Pelino, arXiv:1810.05492: terminal cost G(x,m) = -m x, x in {-1,1}, m the mean, no
  running state cost. Away from the share 1/2 the values converge (Theorem 8), and the limit is the minimiser (Theorem 15).
- Bayraktar and Zhang, arXiv:1908.06207: running cost f(0,theta) = 1 - theta, f(1,theta) = theta, theta the share
  in state 0, no terminal cost, no background jumps. The limit is given by the entropy solution.

The third work cited there is linear-quadratic, with diffusions.

## 13. What is not claimed

- The cost of Theorem A is steep at shares of order 1/A and depends on d; that of Theorem B is moderate and does
  not. For mean zero no moderate or d-free cost is claimed.
- Theorem B needs M >= 10^6 and 4/5 of the players in state 0 at the start. No limit of the share is claimed.
- No convergence to a particular mean field game solution is proved.
- The equilibria here are closed-loop. The conjecture of Daudin, Jackson and Seeger (arXiv:2612.15559), that open-loop
  equilibria of potential games with idiosyncratic noise select the minimiser, is not touched.
- Nothing is claimed about welfare, optimal constants, other initial shares, perturbed costs, open-loop
  equilibria, diffusions, common noise or priority.
