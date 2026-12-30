# Potential mean field games with d states: an open set of potentials where finite games avoid the minimiser

Status: written by AI agents, checked by no person, main statements proved in Lean 4. Section O7 says exactly what the
Lean theorems state and what is proved on paper only.

## The question

P. Cardaliaguet and F. Delarue, "Selected topics in mean field games", ICM 2022 (DOI 10.4171/ICM2022/17), section 4.3,
consider finite state mean field games that are potential, that is, derived from a mean field control problem, and ask
which equilibria the game with finitely many players selects. On p. 3691:

> Very interestingly, this principle is consistent with the results mentioned above when the state space E is of
> cardinality 2.

and, on whether solutions selected by the large-N finite game minimise the control problem:

> The answer is yes. The same result remains open when |E| >= 3.

Their condition (4.18), p. 3690, asks the costs to be derivatives of a potential in the measure variable, and they
remark that it suffices to identify the projections orthogonal to (1,...,1). So the control problem fixes the costs only
up to a term that is the same in all states. Section 1.1 (p. 3664) describes, for diffusions, the N-player game with
Markov closed-loop controls in which each player's cost is evaluated at the empirical measure of the other players. We
take the finite state analogue. This is our reading of the finite game.

A companion article, "Finite games need not select the minimiser in potential mean field games with d states" (below:
the first article), gives examples with d states. With the derivative whose mean over the states is zero, the
answer is no for some analytic potential costs, for every d >= 2. With the derivative that vanishes in all states but
one, it is also no, for a moderate cost which is the same for every d. Its main statements are proved in Lean 4.

The present article keeps the mean-zero choice and shows that the failure is not tied to one special potential. For
every number of states d >= 2 there is an open set of potentials for which the finite games stay away from every
minimiser, from a large set of initial states, with one threshold for the number of players for all of them. For d >= 3
the set contains potentials which do not depend on one share only. The price: they are extremely steep.

Read as a statement about every potential two-state game, the survey's "yes" is contradicted by the first article and by
Theorem O below with d = 2. The theorems it rests on are not contradicted. The finite state ones each treat one linear,
symmetric cost: Cecchin, Dai Pra, Fischer and Pelino (arXiv:1810.05492), and Bayraktar and Zhang (arXiv:1908.06207). The
third work cited there is linear-quadratic, with diffusions.

## O0. Setting

States E = {0, 1, ..., m}, d = m+1 >= 2. A player in any state may move to any other state. There are N = M+1 players.
The horizon is T = 1/m.

The finite game. A strategy of a player gives, for each time tau in [0,T] and each joint state z = (z^1,...,z^N), rates
alpha_k >= 0 (measurable and bounded in tau) of moving to the states k other than his own. He minimises the expectation
of

    integral_0^T sum_k alpha_k^2/2 dtau + F_i(mu),

where i is his state at time T and mu is the empirical distribution of the OTHER M players at time T. A Markov perfect
equilibrium is a profile of such strategies that is a Nash equilibrium from every initial time and joint state.

The cost. A C^k function on the simplex of distributions on E means here the restriction to the simplex of a C^k
function on R^d. Phi is a C^1 function on the simplex, and F is its mean-zero gradient: F_i = d Phi/d
mu_i minus the average over i of these, so sum_i F_i = 0. (Only derivatives along the simplex enter.)

The control problem. A planner moves a distribution mu(tau) on E with rates alpha_kl >= 0 (integrable, with finite cost)
from k to l, so that mu_k' = sum_{l != k} (mu_l alpha_lk - mu_k alpha_kl), and minimises

    integral_0^T sum_k mu_k sum_l alpha_kl^2/2 dtau + Phi(mu(T)).

u(mu) is the least cost from the initial distribution mu. A minimiser is a flow that attains it.

Notation. s = m (T - tau) is rescaled time to go, so s = 1 at the start and s = 0 at the end. Z(s,v) = v/(1 + v s/2)
solves dZ/ds = -Z^2/2, Z(0,v) = v. A share is a fraction of the players, or of the planner's mass, in one state. States
1,...,m are called targets.

The idea. The one-move differences of players' values are not controlled. Those of ONE quantity, X = the expected
final value of a function h which is 1 when state 0 is not emptied, have the right sign in a maximum principle.

## O1. Statement

Base cost. Let A >= e^(300 d) and J = (A-1)/d. Let g be smooth and nonincreasing on [0,1], g = A on [0, 1/(4A)], g = 1
on [1/(2A), 1], |g'| <= 8 A^2 (such g exist). Let Phi0(mu) = G(mu_0), G' = g, G(0) = 0. Its mean-zero gradient is F0_0 =
(1 - 1/d) g(mu_0) and F0_j = -g(mu_0)/d for j = 1,...,m.

The set O. All C^1 potentials Phi = Phi0 + psi on the simplex whose mean-zero gradient F satisfies

    max_i sup |F_i - F0_i| < eps = 1/200.

O is open in the C^1 topology of functions on the simplex (hence also in C^2 and C^k) and contains Phi0. For d >= 3 it
contains Phi0 + b mu_1 mu_2 for 0 < b < 1/200. There F_1 - F_2 = b (mu_2 - mu_1), so the costs do not depend on mu_0
alone and no reduction to mu_0 is available (for d = 3 they depend on the whole distribution). Polynomials are C^1
dense, so O also contains potentials that are polynomials.

THEOREM O. There is N0 = N0(d,A) such that for every Phi in O and every N >= N0:

(a) The game has exactly one Markov perfect equilibrium, up to null sets of times.

(b) Paths. Start from any joint state with at least N (ln A)/A players in each target. With probability at least 1 - 2
exp(-14 d M/A) the final share of state 0 is below M/(2AN) < 1/(2A).

(c) Values. For every configuration of the others with at least N (ln A)/A players in each target, and every target j =
1,...,m, V_state0 - V_statej >= 1.9 at the start. (V_statek is the player's value when placed in state k, the others
unchanged.)

(d) Control problem. For every initial distribution with x = mu_0 in [1/2,1] a minimising flow exists, and every
minimising flow ends with mu_0(T) >= 0.34 x >= 0.17.

(e) Values of the control problem. Let h = 1/20, mu_0 = x in [0.55,1] and j a target. Then (u(mu) - u(mu - h (e_0 -
e_j)))/h < 0.87, where e_k is the unit mass in state k. If moreover psi is C^2 and its second derivative D^2 psi[w,w] is
smaller than 1 in absolute value for every difference w of two probability vectors (an open condition in C^2 which holds
near psi = 0), then (d/dmu_0 - d/dmu_j) u(mu) < 0.9 at every such mu where u is differentiable (at the boundary of the
simplex: relative to the simplex).

Consequence. From every start with share at least 1/2 in state 0, and at least (ln A)/A in each target, the game ends
with a share of state 0 below 1/(2A) with probability tending to 1, while every minimiser ends with a share of at least
0.17. So no limit point of the empirical flows is a minimiser. (Proof: take initial states of this kind whose
distributions tend to mu; then mu_0 >= 1/2. A limit, in law and uniformly in time, of the empirical flows has final
share of state 0 at most 1/(2A) < 0.17, and every minimiser from mu has at least 0.17.) Among the starts with share at
least 1/2 in state 0, those left out have a share below (ln A)/A < e^(-590) in some target.

Such starts exist for all large N: put ceil(N (ln A)/A) players in each target and the rest in state 0; then at most m
(N (ln A)/A + 1) <= N/2 players are outside state 0 once N >= 4m, because m (ln A)/A < 1/4.

Parts (a) to (c) hold for every terminal cost vector F with max_i sup |F_i - F0_i| <= eps, a gradient or not.

## O2. Control side: proof of (d) and (e)

Oscillation. |mu - nu|_1 <= 2, and F - F0 is the mean-zero gradient of psi, so psi(nu) - psi(mu) = integral of (F -
F0).(nu - mu) along the segment, and |psi(nu) - psi(mu)| <= eps |nu - mu|_1 <= 2 eps. So osc psi <= 0.01.

Lower bound for Phi0. Let out(tau) be the total rate out of state 0 (weighted by the players there) and y the solution
of y' = -y out, y(0) = x. Since mu_0' >= -mu_0 out, y <= mu_0. By Cauchy-Schwarz over the m targets the running cost is
at least mu_0 out^2/(2m) >= y out^2/(2m) = 2 r'^2/m with r = sqrt y. Over T = 1/m this gives at least 2 (sqrt x -
r(T))^2. Also G(mu_0(T)) >= G(y(T)). So every flow has Phi0-cost at least

    f(r) = G(r^2) + 2 (sqrt x - r)^2,       r = sqrt(y(T)),   r^2 <= mu_0(T).

Put k = integral_0^1 (g - 1), so 0 < k < 1/2, y0 = 1/(2A), r* = 2 sqrt x/3. For r^2 >= y0, G(r^2) = r^2 + k and f =
2x/3 + k + 3 (r - r*)^2. For r^2 <= y0, f >= 2 (sqrt x - sqrt y0)^2 >= 2x - 4 sqrt y0, which for x >= 1/2 exceeds
2x/3 + k by at least 1/6 - 4 sqrt y0 > 0.15. Moreover r*^2 = 4x/9 > y0, and the value f(r*) is attained: let r be
linear from sqrt x to r* and move mass from 0 to each target at the same rate. So the least Phi0-cost is u0(x) =
2x/3 + k for x in [1/2,1].

Existence of a minimiser for Phi. Use the variables mu and the fluxes w_kl = mu_k alpha_kl. The running cost is the sum
of w_kl^2/(2 mu_k) (zero if w_kl = 0, infinite if mu_k = 0 < |w_kl|), which is jointly convex and lower semicontinuous,
and the constraint mu_k' = sum_l (w_lk - w_kl) is linear. Along a minimising sequence the integral of w^2 is at most
twice the cost (mu_k <= 1), so the fluxes converge weakly in L^2 along a subsequence and the mu converge uniformly. The
running cost is weakly lower semicontinuous and Phi is continuous. So a minimiser (mu*, w*) exists.

Its rates are bounded. Let (mu, w) be any flow and mu_th = (1-th) mu* + th mu. By convexity the running cost R satisfies
R(mu_th) <= (1-th) R(mu*) + th R(mu), and Phi(mu_th(T)) = Phi(mu*(T)) + th DPhi(mu*(T)).(mu(T) - mu*(T)) + o(th) since
Phi is C^1. Minimality gives R(mu) + c.mu(T) >= R(mu*) + c.mu*(T), c = DPhi(mu*(T)) (one may take c = F(mu*(T))). So the
minimiser also minimises the problem with the LINEAR final cost c. For that problem let V_k solve dV_k/ds = -(1/(2m))
sum_l ((V_k - V_l)+)^2, V_k = c_k at s = 0 (a bounded solution). For every flow

    d/dtau sum_k mu_k V_k + sum w_kl^2/(2 mu_k) = sum [ w_kl^2/(2 mu_k) + w_kl (V_l - V_k) + mu_k ((V_k - V_l)+)^2/2 ]
    >= 0,

with equality exactly when w_kl = mu_k (V_k - V_l)+. So the minimiser has w = mu* alpha with alpha_kl = (V_k - V_l)+,
which is bounded. Hence admissible minimising rates exist.

(d). The minimum u(mu) lies between u0(x) + inf psi and u0(x) + sup psi. So a minimising flow has Phi0-cost at most
u0(x) + sup psi - psi(mu(T)) <= u0(x) + 0.01. Its Phi0-cost is at least f(r). So r^2 > y0, then 3 (r - r*)^2 <= 0.01,
|r - r*| <= 0.0578 <= 0.0818 sqrt x, r >= (0.6666 - 0.0818) sqrt x, and mu_0(T) >= r^2 >= 0.34 x. QED

(e), difference quotient. Both mu and mu - h (e_0 - e_j) (which has share x - h >= 1/2) satisfy the two-sided bound u0 +
inf psi <= u <= u0 + sup psi. So the quotient is at most (u0(x) - u0(x-h) + osc psi)/h <= 2/3 + 0.01/h < 0.87.

(e), derivative. Put v = e_0 - e_j and phi(t) = u(mu - t v) - t^2/2 for t in [0,h]. We show that phi is concave on
(0,h]. Note that (mu - t v)_0 = x - t >= 0.5 and (mu - t v)_j = mu_j + t >= t, while all other coordinates do not depend
on t. Take t1, t2 in (0,h], t0 = lam t1 + (1-lam) t2, delta > 0, and rates alpha for the initial distribution mu - t0 v
with cost at most u(mu - t0 v) + delta. Use the SAME rates from mu - t v. There is C with mu - t v <= C (mu - t0 v)
coordinatewise for all t in [0,h], so the flows are bounded by C times the flow at t0 and the cost stays finite. With
the rates fixed, the flow is linear in the initial distribution: the running cost is affine in t, and the final
distribution is P - t w, where P is the final distribution from mu and w is the difference of the final distributions
from e_0 and e_j, a difference of two probability vectors. Phi0(P - t w) = G(P_0 - t w_0) is concave in t because g is
nonincreasing, and t -> psi(P - t w) - t^2/2 is concave by the hypothesis on D^2 psi. So J(t) = cost of these rates from
mu - t v satisfies: J(t) - t^2/2 is concave on [0,h]. Since J(t) >= u(mu - t v), with equality up to delta at t0,

    phi(t0) + delta >= J(t0) - t0^2/2 >= lam (J(t1) - t1^2/2) + (1-lam)(J(t2) - t2^2/2)
                    >= lam phi(t1) + (1-lam) phi(t2).

Let delta -> 0. So phi is concave on (0,h]. If u is differentiable at mu (relative to the simplex), then phi is
continuous at 0, hence concave on [0,h], and its right derivative at 0 is -(d/dmu_0 - d/dmu_j) u(mu). Concavity gives
phi'(0+) >= (phi(h) - phi(0))/h. Therefore

    (d/dmu_0 - d/dmu_j) u(mu) <= (u(mu) - u(mu - h v))/h + h/2 < 0.87 + 1/40 < 0.9.   QED

## O3. Game side: notation and first facts

U_i(s,eta): the value of a player in state i, eta the numbers of the M others in each state. zeta: the numbers of all N
players in each state, K = zeta_0, K_T its value at the end. zeta^{kl}: zeta after one move from k to l. e_k: one player
in k. The equilibrium rate from k to l at zeta is a_kl(zeta) = (U_k - U_l)_+ (s, zeta - e_k), per unit of real time.

(a): existence and uniqueness. First, equilibria are solutions of a system. Fix the strategies of the others. A player
then solves a finite state control problem with rates bounded in time, and his value U^i(tau,z) is the absolutely
continuous solution of the dynamic programming equation, which holds for almost every tau. For any strategy alpha of
his, the cost from (tau0,z) exceeds U^i(tau0,z) by the expectation of

    integral sum_k [ (alpha_k - p_k)^2/2 + alpha_k q_k ] dtau,   p_k = (U^i(z) - U^i(z^{i to k}))_+,
                                                                q_k = (U^i(z^{i to k}) - U^i(z))_+,

taken along the path, where z^{i to k} is z with player i moved to k. So the optimal rates are p_k. Since all rates are
bounded, a path started at (0,z) stays at z up to any time tau <= T with positive probability. Hence optimality from
every time and state forces alpha^i_k = p_k for almost every tau at every z. So in a Markov perfect equilibrium the
values solve the Nash system

    m dU^i(z)/ds = sum_{j != i, k} a^j_k(z) (U^i(z^{j to k}) - U^i(z)) - (1/2) sum_k a^i_k(z)^2,

with a^j_k(z) = (U^j(z) - U^j(z^{j to k}))_+ and U^i(0,z) = F_{z^i}(mu^i(z)), mu^i the distribution of the others. Its
right side is continuous in U, so the equations hold at every time. Conversely, by the identity above a solution gives
an equilibrium. The right side is also locally Lipschitz. At a smallest value over all (i,z) the transport terms are >=
0 and each a^i_k is 0; at a largest one the transport terms are <= 0 and the last term is <= 0. By the usual comparison
argument min F <= U <= max F. So the solution exists globally and is unique. By uniqueness and invariance under
permutations of the players, U^i(s,z) = U_{z^i}(s, eta^i(z)). This proves (a). From now on "expectation from zeta at s"
is for the equilibrium process with time to go s.

Let h(c) = (A - g(c/M))/(A-1) for c <= M and h(N) = h(M). (This h is a function; the number h of (e) is not used again.)
Then h is nondecreasing, h = 0 for c <= M/(4A), h = 1 for c >= M/(2A), and its increments are at most om =
8A^2/((A-1)M). Put

    X(s,zeta) = E h(K_T),       eps1 = eps + J om <= 1/100    if M >= 1600 A^2.

For a player in state i at zeta let c' be the final number of OTHERS in state 0, z(T) his final state, and

    Gam_i(s,zeta) = E[ integral |a|^2/2 dtau + 1_{z(T)=0} g(c'/M) ] >= 0        (a = his equilibrium rates).

(1) Crude rates. A player in a target may stay there, so U_j <= -1/d + eps for j >= 1 (as g >= 1); and U >= min F >=
-A/d - eps. So every equilibrium rate out of a target, to each destination, is at most J + 2 eps <= J + 1.

(2) Decomposition. | U_i(s, zeta - e_i) - ( -A/d + J X(s,zeta) + Gam_i(s,zeta) ) | <= eps1, and Gam_i <= A + 1.
Proof. F_i = 1_{i=0} g - g/d + (an error of at most eps). Here -g(c'/M)/d = -A/d + J h(c'), and c' is K_T or K_T - 1, so
h(c') differs from h(K_T) by at most om. Taking expectations gives the first claim. For the second, U <= max F <= A -
A/d + eps and X >= 0. QED

(3) Lower bound in state 0. For every B in [1,A]: Gam_0(s,zeta) >= Z(s,B) - B X(s,zeta). Also Gam_0 >= Z(s,1) >= 2/3.
Proof. g = A - (A-1) h >= B (1-h) since the difference is (A-B)(1-h) + h >= 0. Since c' <= K_T and h is nondecreasing,

    1_{z(T)=0} g(c'/M) >= B 1_{z(T)=0} - B h(K_T).

For ANY bounded adapted rates of one player, E[ integral |a|^2/2 + B 1_{z(T)=0} ] >= Z(s,B) from state 0: the function
equal to Z(s,B) in state 0 and 0 in the targets solves the dynamic programming equation of one player with final cost B
1_0 (in the targets a move to 0 costs at least nothing). The other players need not be independent of him. So Gam_0 >=
Z(s,B) - B E h(K_T). For the last claim use g >= 1, so that 1_{z(T)=0} g >= 1_{z(T)=0}, and the same bound with B = 1.
QED

(4) Rates out of 0. From (2) and (3): for every B in [1,A] and every target l, at the configuration zeta - e_0 of the
others,

    U_0 - U_l >= J [X(zeta) - X(zeta^{0l})] + Z(s,B) - B X(zeta) - Gam_l(zeta^{0l}) - 2 eps1.

Proof. Apply (2) to (0, zeta) and to (l, zeta^{0l}), which have the same others, and use Gam_0 from (3). QED

(5) Rates out of a target j. Apply (2) to (j, zeta) and (k, zeta^{jk}), use Gam_k >= 0 for a target k and Gam_0 >= 2/3:

    for k a target:   a_jk(zeta) <= ( J [X(zeta) - X(zeta^{jk})] + Gam_j(zeta) + 2 eps1 )_+ ;
    for k = 0:        a_j0(zeta) <= ( J [X(zeta) - X(zeta^{j0})] + Gam_j(zeta) + 2 eps1 - 2/3 )_+ .

(6) Energy. X along the process (with the time to go decreasing) is a martingale which ends at h(K_T), in [0,1], and
starts at a constant. So

    E integral sum over players and their moves of (rate) (jump of X)^2 dtau = Var h(K_T) <= 1/4.

The zeta_j players who start in the same state j have exchangeable whole paths. Hence for each one of them, over his
whole future and in whatever states he visits,

    E integral sum_k a_{.k} (Delta X)^2 dtau <= 1/(4 zeta_j),

Delta X the jump of X caused by his own move.

## O4. Lemma T: players in the targets hardly spend anything

LEMMA T. Let del0 > 0. There is N1(d,A,del0) such that for M >= 1600 A^2, N >= N1, all s in [0,1] and all zeta with
zeta_k >= del0 N for every target k: Gam_j(s,zeta) <= 1/16 for every target j.

Proof. Fix one player, number n. For a joint state z with counts zeta(z) and a function f of (s,z) put (gen f)(z) = sum
over players i and states k of a^i_k(z) (f(z^{i to k}) - f(z)). Put X(s,z) = X(s,zeta(z)), Gam(s,z) =
Gam_{z^n}(s,zeta(z)), and let W(s,z) be the energy of player n from z, the left side of the last display in (6). Then

    m dGam/ds = gen Gam + (1/2) sum_k (a^n_k)^2,    Gam(0,z) = 1_{z^n=0} g(c'/M),
    m dW/ds = gen W + En,    En = sum_k a^n_k (X(z^{n to k}) - X(z))^2,    W(0,z) = 0,

and by (6), zeta_{z^n} W <= 1/4. Put chi(s) = e^{-(J+2)s}/2 and chi0 = e^{-(J+2)}/2, so chi0 <= chi <= 1/2 on [0,1]. Put
del1 = del0 chi0, C = 16 J^2 (A+2), and for each target k

    Q_k(s,z) = 2^(del1 N) (1 - chi(s))^{zeta_k(z)},
    Bar(s,z) = (A+1) 1_{z^n=0} + 1/100 + s/30 + C W(s,z) + (A+2) sum_{targets k} Q_k(s,z).

Claim: Gam < Bar everywhere. At s = 0: Gam = 0 if z^n != 0, and Gam <= A if z^n = 0. Suppose s is the first time at
which Gam = Bar at some z (there are finitely many), so that Gam <= Bar at all joint states at time s.

1. z^n != 0, because Gam <= A+1 by (2) and Bar > A+1 when z^n = 0.
2. Every target has zeta_k > del1 N. Otherwise Q_k >= 1 (as 1 - chi >= 1/2), so Bar > A+2.
3. At the touching point gen Gam <= gen Bar, since rates are >= 0. So it is a contradiction if the difference
   (m dBar/ds - gen Bar) - (m dGam/ds - gen Gam) is positive. As z^n != 0, this difference equals
       m/30 + C En - (A+1) a^n_0 - (1/2) sum_k (a^n_k)^2 + (A+2) sum_{targets k} (m dQ_k/ds - gen Q_k).
4. Here m dQ_k/ds = m (J+2) zeta_k Q_k chi/(1-chi). A move of a player out of k raises Q_k by Q_k chi/(1-chi), its rate
   is at most J+1 by (1), and it has m destinations. Moves into k lower Q_k. Hence
       m dQ_k/ds - gen Q_k >= m zeta_k Q_k chi/(1-chi) >= m zeta_k Q_k chi0 >= 0.
5. Case Gam <= 1/16. Write D_k = X(z) - X(z^{n to k}). For a target k, (5) and Gam + 2 eps1 <= 1/16 + 1/50 < 1/12
   give a = a^n_k <= (J D_k + 1/12)_+. Then C a D_k^2 - a^2/2 >= -1/32: this holds for a <= 1/4; else J D_k >= a -
   1/12 >= (2/3) a, so C D_k^2 >= (64/9) a^2 and C a D_k^2 >= (16/9) a^2. For k = 0, (5) gives a <= (J D_0 + 1/12 -
   2/3)_+. If a > 0 then v = J D_0 >= 1/2, a <= v, and C D_0^2 = 16 (A+2) v^2 >= A+1 + a/2 (use v^2 >= v/2). So C a
   D_0^2 - (A+1) a - a^2/2 >= 0. Summing over the m states other than z^n, the difference in 3 is at least m/30 -
   m/32 > 0.
6. Case Gam > 1/16. By (6) and step 2, del1 N W <= zeta_{z^n} W <= 1/4, so C W <= 9/1000 for N large. Since 1/100 + s/30
   < 0.044, this leaves (A+2) sum Q_k = Bar - 1/100 - s/30 - C W >= 9/1000. By steps 2 and 4, (A+2) sum (m dQ_k/ds - gen
   Q_k) >= del1 N m chi0 (9/1000). The only negative terms in 3 are -(A+1) a^n_0 and -(1/2) sum_k (a^n_k)^2; by (1)
   their sum is at least -m ((J+1)^2/2 + (J+1)(A+1)). So for N large the difference in 3 is positive.

This proves the claim. Now let z^n != 0 and let every target hold at least del0 N players. By (6), W <= 1/(4 del0 N), so
C W <= 9/1000 for N large. With c1 = del0 chi0 (1 - ln 2) > 0, ln(1 - chi) <= -chi0 gives Q_k <= e^{-c1 N}. So for N
large (A+2) sum Q_k <= 9/1000 and Gam <= Bar <= 1/100 + 1/30 + 9/1000 + 9/1000 < 1/16. N1 is defined by what "N large"
used: C/(4 del1 N) <= 9/1000, del1 N chi0 (9/1000) > (J+1)^2/2 + (J+1)(A+1), (A+2) m e^{-c1 N} <= 9/1000. QED

## O5. The supersolution

Constants: s1 = 12/J < 1, z = 1 + s1^{-2/5}, n0 = floor(M/(4A)), L = n0 ln z, del0 = ln z/(4A). So L <= del0 N. (From
here z is this number, not a joint state.) Let q(s) = 1 for s <= s1 and q(s) = (s1/s)^{7/5} for s >= s1, and theta =
(z-1) q. For s >= s1, theta = s1 s^{-7/5}.

    Gb(s,c) = z^{-n0} (1 + theta(s))^c,        beta(s,c) = Gb(s,c) - Gb(s,c-1) = Gb theta/(1+theta),
    p(s) = e^{-s/12}/2,   P_k = e^L 2^{del0 N} (1 - p(s))^{zeta_k},   R(s,zeta) = 1 + sum_{targets k} P_k.

(7) For s >= s1: dGb/ds = -(7/(5s)) c beta, and J beta >= (6/s) Gb. For s < s1: dGb/ds = 0.
Proof. The first is direct differentiation: theta' = -(7/5) theta/s. If theta <= 1 then J theta/(1+theta) >= J theta/2 =
6 s^{-7/5} >= 6/s. If theta >= 1 then J theta/(1+theta) >= J/2 >= 6/s since s >= s1. QED

(8) dP_k/ds = zeta_k P_k p/(12 (1-p)), since dp/ds = -p/12. And P_k(zeta_k - 1) - P_k(zeta_k) = P_k p/(1-p), since one
player less divides P_k by 1-p.

LEMMA X. For M >= 1600 A^2 and N >= N1(d,A,del0): X(s,zeta) <= Gb(s,zeta_0) R(s,zeta) for all s in [0,1] and all
zeta.

Proof. Let 0 < kap <= 1/1000 and W = Gb R + kap (1+s). At s = 0, X = h(zeta_0), h(c) = 0 for c <= n0, and Gb >= 1 for
c >= n0; so X < W. Suppose X < W fails somewhere. There are finitely many zeta, so there is a first s > 0 with
X(s,zeta) = W(s,zeta) at some zeta, and X <= W everywhere up to s. There Gb R < 1 because X <= 1. If some target has
zeta_k <= del0 N, then P_k >= e^L (as 1-p >= 1/2), so Gb R >= z^{-n0} e^L = 1, impossible. So all targets have
zeta_k > del0 N, and Lemma T applies at zeta and at zeta^{0l}. Put c = zeta_0. By the backward equation of the chain,
dX/ds is (1/m) times the sum over moves of (number of players) (rate) (change of X). Look at the three kinds of moves
from zeta.

- From 0 to a target l. P_l decreases in zeta_l. So X(zeta) - X(zeta^{0l}) >= W(zeta) - W(zeta^{0l}) >= beta R >= 0. If
  s < s1 this is all we need: the contribution to dX/ds is <= 0. If s >= s1 take B = 6/s in (4); it lies in [1,A], and
  Z(s,B) = 3/(2s). Since X = W <= Gb R + 2 kap, and by (7) J beta R >= (6/s) Gb R,

      a_0l >= J beta R + 3/(2s) - (6/s)(Gb R + 2 kap) - 1/16 - 2 eps1 >= (1/s)(1.5 - 0.012 - 0.0825) >= 7/(5s).

  So the m kinds of moves out of 0 contribute at most -(1/m) . m . c (7/(5s)) beta R = (dGb/ds) R.
- From a target j to a target k. If X(zeta^{jk}) <= X(zeta) the contribution is <= 0. Otherwise a_jk <= 1/16 + 2 eps1 <
  1/12 by (5), and X(zeta^{jk}) - X(zeta) <= Gb [R(zeta^{jk}) - R(zeta)] <= Gb P_j p/(1-p). In total at most (1/m) sum_j
  zeta_j (m-1) (1/12) Gb P_j p/(1-p) <= Gb dR/ds by (8).
- From a target j to 0. By (5) the rate is positive only if X(zeta^{j0}) < X(zeta). The contribution is <= 0.

So dX/ds <= d(Gb R)/ds < d(Gb R)/ds + kap = dW/ds at the touching point, while a first touching requires dX/ds >= dW/ds.
(Derivatives are from the left; at s = s1 the left derivative of Gb is 0 and the case s < s1 applies.) Contradiction.
Let kap -> 0. QED

## O6. End of the proof

Let s = 1. Then (z-1) q(1) = s1 = 12/J, so Gb(1,c) <= exp(12 N/J - L) for all c <= N. Here ln z >= (2/5) ln(J/12) >=
(2/5) 297 d, because ln(J/12) = ln(A-1) - ln(12 d) and ln(12 d) <= 2d for d >= 2. As M >= 1600 A^2, n0 >= 0.99 M/(4A),
so L >= 29.4 d M/A, while 12 N/J <= 12.1 d M/A <= L/2. So Gb(1,.) <= e^{-L/2} with L/2 >= 14.7 d M/A. Also ln z <= ln A,
so zeta_k >= N (ln A)/A implies zeta_k >= 4 del0 N, and then, with 1 - p(1) = 0.53998,

    ln P_k <= L + del0 N ln 2 - 0.616 (4 del0 N) <= -0.7 del0 N.

For N large m e^{-0.7 del0 N} <= 1, so R <= 2. Hence

    X(1,zeta) <= 2 exp(-14.7 d M/A)      for all zeta with at least N (ln A)/A players in each target.           (9)

(b). The event K_T >= M/(2A) is contained in {h(K_T) = 1}, so its probability is at most X(1,zeta).

(c). Let eta be a configuration of the others with at least N (ln A)/A players in each target. Take zeta = eta + e_0 and
B = A in (4). Both eta + e_0 and eta + e_l satisfy the condition of (9), and Gam_l <= 1/16 by Lemma T. So

    V_state0 - V_statel >= Z(1,A) - (A + J) . 2 exp(-14.7 d M/A) - 1/16 - 1/50 >= 1.9

for N large, since Z(1,A) = 2 - 4/(A+2). QED

N0 is the least number such that every N >= N0 satisfies: M >= 1600 A^2; the three conditions at the end of O4; m
e^{-0.7 del0 N} <= 1; and 2 (A+J) exp(-14.7 d M/A) <= 0.01. All are explicit and depend on d and A only.

## O7. What is verified in Lean

The file OPENMAIN.lean (Lean 4.36.0, Mathlib) has four theorems in the namespace OPEN, for d = m+1 >= 2, N = M+1 and
A >= e^(300 d).

theoremO is Theorem O (a) to (e), with one M0 = M0(d,A) for all base costs g and psi as under "Differences" below.
In words: the Nash system has exactly one solution on [0,1/m]; (c) holds with 19/10 whenever every target holds at
least N (ln A)/A of the N players (Lean: Spread); from each such joint state the forward equation of the chain has a
solution, and every solution is a probability with the bound of (b); (d) holds; (e) holds, the derivative being any
right derivative -D of t -> u(mu - t(e_0 - e_j)) at 0, with D < 9/10 (hypotheses: psi C^2 and D^2 psi[w,w] <= 1).

theoremO_consequence. For M >= M0 and such joint states with at least N/2 players in state 0: solutions exist, the
game ends below share 1/(2A) with the stated probability, and every planner's minimiser (one exists) ends at 0.17 or
more. hypotheses_met: a base cost g exists, and psi = 0 meets all hypotheses on psi. pot_mul: for d >= 3 and
0 < b < 1/200, psi = b mu_1 mu_2 is admissible and F_1 - F_2 = b (mu_2 - mu_1).

The proof of Lemma T in O4 is the one in OPENT.lean. (1) to (6), Lemma X and O6 are proved in OPENA, OPENB and OPENC
with small changes: J+1 replaces J + 2 eps, eps1 is replaced by 1/100, (3) uses only the equilibrium rates, and (6)
comes from linear equations and symmetry, without martingales. The last line of O1 (any F) is theoremO_games in
OPENJOIN.lean.

Axioms: #print axioms of the four theorems gives propext, Classical.choice and Quot.sound only. No sorry, no
native_decide, no added axiom. In a clean rebuild by another AI agent, the 15 sources were copied into an empty
directory. Nine were compiled from source without errors (one deprecation warning). For EXIT, EXITD, GENG, COUNT, MZ and
MZPLAN the compiled files of an earlier rebuild of identical sources were reused. A sweep over every constant of all 15
modules found only the three axioms. Sources and sha256 (comment-cleaned publication copies with identical non-comment code to L10-NOTES.md):

| source | sha256 | source | sha256 |
|---|---|---|---|
| COUNT.lean | 430cf8931084ea0940c89f64e3024227c716e20972418ad4bca54b1e82de723f | EXIT.lean | 5d8467ddca6f24c87c5451c71d37e56a37e92dfd328b2fef3f655542ddf094fd |
| EXITD.lean | 23371586905d1bce203b4e4413f5cd351be9a85bd21fb9bdde1e518433cb2a63 | GENG.lean | 6df261e90fedda98d578259fa8d8f8c77b68aba55423aed840ee9a7c8b472aae |
| MZ.lean | cad78ac82a435b71321dcc04cde85ddb65b3eaa46511a958678f3f44877113a3 | MZPLAN.lean | 5e63f6e17ae06d953faca90863492a0dbe725a0c78c1b982ef0ec4441cff9a37 |
| OPENA.lean | 2396b81d4be191fee352274659268d45a8d1b69b24148d8bfbc7e2043a696d5b | OPENB.lean | c0137bacdc3d03ab2d1c3b2733cf4a1d06b5be7988e45555430d71a4e36b49b8 |
| OPENBRIDGE.lean | ed0b2b26e0bdc5ce0994288c6a6493599158f2bbe42084f31656cb550a997db1 | OPENC.lean | d96b29d2a42c419275e47a72a6a3dd81ccc731ce2e1aebbaddc5c795381ebbf0 |
| OPENCTRL.lean | 6969018c0641f16b2f932cbbe04eaad9fa63c984421cd40aa0905692adc76f64 | OPENJOIN.lean | f2c0f0e2e3f9f7c319977fda4d2db6f6e2fca7ae16eba851af3b2d7469d5ecb1 |
| OPENMAIN.lean | 5aedf6ffbface3dccd790b1ccfbce2c7682242906cb5b5d0552cd287fd8bc750 | OPENP.lean | 56effd71f0c0eef99f11ff2bc6566216346fb96b6dc4082778adef911082381e |
| OPENT.lean | b1c8284522f4b3f232d55d120619e0f63814d6280a6f2f4fc7cc308206f80555 |  |  |

On paper only:
- Lean proves (a) as uniqueness for the Nash system, not as a statement about equilibria in strategies (that step is
  argued in O3).
- That the solution of the forward equation is the law of the players' states.
- The sentence that no limit point of the flows is a minimiser.
- The existence of the starting configurations (hypotheses_met covers g and psi only).
- That O is open and contains polynomials, that the condition on D^2 psi is open, and that smooth g exist.
- The explicit conditions on N. In Lean M0 is only shown to exist.

Differences in hypotheses:
- In Lean psi is a C^1 function on R^d (C^2 in the derivative clause) with mean-zero gradient below 1/200 on the
  simplex. With the definition of O0 this is the same class: take any extension of psi. The mean-zero gradient on the
  simplex does not depend on the extension.
- The derivative in (e) is a one-sided derivative in the direction -(e_0 - e_j), if it exists.
- Lean assumes g only nonincreasing, with the two constant pieces and Lipschitz constant 8 A^2, not smooth.
- The planner's flows in Lean have square integrable rates. The minimisers of the class in O0 have bounded rates (O2),
  so they are among them.

## O8. What is not claimed

- A >= e^(300 d) is needed by this supersolution, not necessarily by the phenomenon: the profile Gb must keep a
  relative slope of 6/(sJ) down to c = 0. The constant is absurdly large, and the potentials are very steep. The base
  cost is flat near mu_0 = 0. The costs of the first article are not covered.
- Excluded starts: a share of state 0 below 1/2, or below (ln A)/A in some target (for instance everybody in state 0;
  there a lonely target player is not one of many equals and (6) gives nothing). (b) is about the final share, not
  about intermediate times. No explicit N beyond O4 and O6, whose conditions need astronomically large N.
- Only the mean-zero representative of the gradient. "Open" is in C^1 of potentials, around a base cost which depends
  on d and A. Only closed-loop (feedback) equilibria with quadratic cost of moving and no running cost. Nothing is
  claimed about diffusions, open-loop games, noise or priority.

## O9. Prior work

- Cecchin, Dai Pra, Fischer and Pelino (arXiv:1810.05492): two states, one linear symmetric cost. The values converge
  off the shock (where the limit jumps), and away from the symmetric start, for long horizons, the selected solution
  is the minimiser (Theorems 8 and 15). Bayraktar and Zhang (arXiv:1908.06207): convergence with a linear running
  cost. Theorem O contradicts neither.
- Cecchin and Delarue (arXiv:2005.12153): in potential finite state games, vanishing common noise selects the
  minimiser. Daudin, Jackson and Seeger (arXiv:2612.15559) conjecture that finite games select it and prove this for
  submodular potential games (diffusions, open-loop). Cecchin and Dianetti (arXiv:2602.14842) prove selection for
  open-loop linear-quadratic potential games. Theorem O does not touch these settings.
- Delarue and Tchuendom (arXiv:1808.09137) study selection in a linear-quadratic game. Hajek and Livesay
  (arXiv:1903.05788) state a conjecture, with numerics, on limits of two-state finite games. Pelino's thesis (Padua,
  2019) has a conditional convergence result. Gomes, Velho and Wolfram (arXiv:1403.4217, 1409.6220) study two-state
  shocks numerically.

To our knowledge (literature search of 29 December 2026), no earlier work proves, for any number of states, that
closed-loop finite games stay away from the planner's minimiser for every potential in an open set. For a single three-state potential,
Ji Ho Bae, manuscript of 10 October 2026, https://github.com/jbaelaw/finite-state-mfg-nonminimizing-selection , had already shown that the finite games need not
reach the minimiser; it states no result for an open set of potentials. "Not found" is not
proof of absence. The search was made for the claims of earlier drafts and was not aimed at open sets as such; its
citation lists were incomplete, and a 2018 thesis of M. Livesay on two-state games could not be read.
