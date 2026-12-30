# Which equilibrium do finite games select after a shock? Two-state potential games

Status. Written by AI agents, checked by no person. An AI referee read the whole of the single article from which this
one and its companion were split (MAIN9, sha256 8e7b2caf6e0c4a2de31c7b2778281f1af90c23039672c08ea9c311840609fc4c).
Nobody has read the split texts, or the changes made after that report (among them the local argument in Theorem 5 and
the restatement of the facts of section 2), apart from the agent which wrote them. No referee has checked the literature
attributions or the statement on novelty. PROVED means proved on paper, NUMERICS means computed, CONJECTURE neither.
The companion article is "When do finite games follow the planner?" (the text PROOF.md of Problem 254).

Abstract. Each of many players is in one of two states, pays at the end a cost whose difference between the states is
g(mu), positive and nonincreasing in the share mu of the others in the first state, and pays half the square of the rate
of switching. The game is potential, and after the characteristics of the planner have folded, the mean field game has
many equilibria. We determine which one the finite games select. Let g be C^2 with finitely many relevant oscillations
(every real analytic g qualifies) and let beta describe how the cost is split between the two states. Then for every beta
>= 0 the whole sequence of finite games converges. Its limit has finitely many fronts, born at folds, merging when they
meet, and leaving at the end of the share interval. Between events each front moves with the speed of a travelling wave of
a scalar lattice equation, which depends on the two states at the front and on a coefficient k fixed by beta and the two
final shares which meet there. The limit is the planner's solution exactly if k = 1/2 on every jump of the planner between
event times. It follows that the equivalence "the finite games follow the planner if and only if the planner has no
jump" needs, for 0 < beta < 1/2, an exclusion of some values of beta for smooth costs, and none for analytic costs with
one hump which continue to the half line.

## 1. The question and the answer

The cleanest example. Take g(y) = e^{-4y} and costs which add up to zero, g/2 and -g/2 (beta = 1/2). The planner's
solution is smooth up to the horizon e^{3/2} = 4.48..., where a shock is born at the share 27/32. The finite games, with
Markov feedback controls, converge for every horizon (Theorem 1), to mean field equilibria with a front which is born at
the same point and then moves strictly faster than the planner's front, as long as neither has reached the end of the
share interval (Consequence (e)). So from the shares between the two fronts the game selects an equilibrium which does
not minimise the planner's cost.

P. Cardaliaguet and F. Delarue, "Selected topics in mean field games", ICM 2022 (DOI 10.4171/ICM2022/17), section 4.3,
ask which equilibria of a potential finite state mean field game the game with finitely many players selects, and write on
p. 3691, on whether solutions selected by the large-N finite game minimise the control problem: "The answer is yes. The
same result remains open when |E| >= 3." Section 4.3 does not spell out the finite approximation it has in mind. We take
two states and Markov closed-loop controls, which is our reading. The cases on which that sentence rests treat linear
cost differences which are antisymmetric about 1/2 and change sign (among them Cecchin, Dai Pra, Fischer and Pelino,
arXiv:1810.05492, and Bayraktar and Zhang, arXiv:1908.06207); they are not covered here and nothing here contradicts
them. What the present results say concerns positive, nonincreasing cost differences only. That the finite games do not
follow the planner for some such costs is proved in the companion. Here we say what they do instead.

Related work on the waves, and on nonconservative limits. V. Polterovich and G. Henkin (Khenkin), "An evolutionary model
with interaction between development and adoption of new technologies", Matekon, Fall 1989, translated from Ekonomika i
matematicheskie metody 24 (1988) (https://mpra.ub.uni-muenchen.de/22555/1/MPRA_paper_22555.pdf), study dF_n/dt = -(alpha
+ gamma (1 - F_n))(F_n - F_{n-1}) for n >= 1 with F_0 = 0 (their equation (1); alpha and gamma are positive constants,
and gamma is what they call beta, not our beta). With rho_n = alpha + gamma (1 - F_n) this is the frozen lattice of 6.2
with k = 0, on a half line with the fixed left state alpha + gamma and the right state alpha. Their Theorems 1 and 2 say
that, if the initial data tend to 1 fast enough in n, the solution approaches a logistic travelling wave uniformly in n,
the second with an exponential rate under a stronger condition on the initial data. The wave moves with speed
gamma/ln((alpha + gamma)/alpha) (their (16)), which is our logarithmic mean. So for k = 0 the wave, its speed and the
attraction to it were known for a frozen equation with a fixed left state. Branches which vary, k > 0 and two coupled
fields are not treated there. Limits of nonconservative schemes can satisfy the equation with an extra measure on the
shocks: M. Castro, P. LeFloch, M. Muñoz-Ruiz and C. Parés, J. Comput. Phys. 227 (2008) 8107-8129, show this for formally
path-consistent schemes for systems, when the approximations have uniformly bounded total variation, extending a
property which they attribute to Hou and LeFloch for scalar laws, and show that the measure vanishes when the graphs
converge. This says why a limit can miss the conservative law. It does not give our speed. We have not opened T. Hou and
P. LeFloch, "Why nonconservative schemes converge to wrong solutions: error analysis", Math. Comp. 62 (1994) 497-530.

Novelty. To our knowledge (literature search of 29 December 2026), no earlier theorem gives the limit of finite
Markov-feedback games after a shock by a front speed which depends on both end shares. The search was limited.

## 2. Model, planner, labels, and the facts used from the companion

This section restates what is needed. Statements marked FACT are proved in the companion (CRITERION.md), under the number
given there; they are not proved again here.

### 2.1 Two times

- t is REMAINING time, the time to go. The final costs are paid at t = 0. The systems (N) and (1) to (3), the planner's
  value u(t,x), its derivative z(t,x), the map X(y,t), fields, fronts, births, mergers and event times are all functions
  of t. "After a birth" means larger t, that is longer horizons.
- s is ELAPSED time in a game with horizon t: s runs from 0 to t and the remaining time is t - s. Share paths are
  functions of s: an equilibrium path is s -> X(y,t-s), and the number of players in the first state falls as s grows.

      remaining time    t  ------------------------>  0
      elapsed time s    0  ------------------------>  t
      share on a path   x = X(y,t)  --------------->  y = X(y,0)

So a front "moves to larger x" means: as the horizon t grows. The letter s is used for elapsed time only; te is a
remaining time at which a birth or another event occurs. Symbols which
look alike: a_i = V_{i+1} - V_i is a lattice difference; yL < yR are the two labels of a front; spd is a wave speed; zeta =
x^{1/2} and varrho = y^{1/2} (called rho in the companion).

### 2.2 The game

There are N = M+1 players and two states, S and G. A player chooses, as a function of t and of the states of all
players, a rate a >= 0 of switching to the other state, pays the integral of a^2/2, and at the end pays (1 - beta) g(mu)
in state S and -beta g(mu) in state G, where mu is the share of the OTHER M players in S, and beta >= 0. MEAN ZERO costs
are beta = 1/2. Throughout, g is positive and nonincreasing on [0,1] and at least C^1. Put x_i = i/M, and let V_i(t),
W_i(t) be the values of a player in G, in S, who sees i others in S, and p = W - V. A Markov perfect equilibrium exists,
its values are unique and solve the Nash system (N) of the companion, section 2.1, and its rates are unique up to times of
measure zero (companion 2.1). Put p_N(t,x) = p_i(t) and V_N(t,x) = V_i(t) for x in [x_i, x_{i+1}).

FACT 1 (companion, Lemma 1). The equilibrium solves

    V_i' = i p_{i-1} (V_{i-1} - V_i),        W_i' = -p_i^2/2 + i p_i (W_{i-1} - W_i),                          (1)
    V_i(0) = -beta g(x_i),                   W_i(0) = (1 - beta) g(x_i),

and with v = g(0), a_i = V_{i+1} - V_i, delta_i = p_{i-1} - p_i: a_i >= 0, delta_i >= 0, g(1)/(1 + g(1) t/2) <= p_i <=
v, |V_i| <= beta v, and the sum of all a_i is at most beta v. So a player in S leaves at rate p_i and a player in G does
not move.

FACT 2 (companion 5.2). Put r_i = W_i - V_{i+1}, e_i = r_{i-1} - r_i, c_i = 2 a_i - e_i, pbar_i = (p_i + p_{i-1})/2.
Then p_i = r_i + a_i and

    r_i' = (i/2)(r_{i-1}^2 - r_i^2) + (i/2) c_i e_i + (a_i^2 - r_i^2)/2,                                        (2)
    e_i' = (i-1) p_{i-1} e_{i-1} - (i p_i + pbar_i) e_i + delta_i (a_{i-1} + a_i)/2.                            (3)

For large M one has 0 <= r_i <= p_i <= v, |e_i| <= v and 0 <= a_i <= beta v.

FACT 3 (companion, Lemmas 3 and 4). If y_i' = (i-1) p_{i-1} y_{i-1} - (i p_i + pbar_i) y_i + (a term >= 0) for 1 <= i <=
I, then the sum over i <= I of the negative parts of y_i does not increase. At t = 0, with D_i = g(x_i) - g(x_{i+1}), e_i
= (1-beta) D_{i-1} + beta D_i. If beta <= 1 then e_i >= 0 at all times.

### 2.3 The planner and the labels

A planner moves the share x of players in S and pays half of x a1^2 + (1-x) a0^2 for switching rates a1, a0, plus G(x) at
the end, G' = g, G(0) = 0. Its value is u(t,x) = min over 0 <= y <= x of F(t,x,y) = G(y) + 2 (sqrt x - sqrt y)^2/t
(companion 2.2), and z = du/dx. A minimising y is the share at the end. The LABEL y in [0,1] has the characteristic

    x = X(y,t) = y (1 + t g(y)/2)^2,     with value difference P(t,y) = g(y)/(1 + t g(y)/2),

and lambda(y) = -y g'(y) - g(y)/2 satisfies dX/dy = (1 + t g/2)(1 - t lambda). The mean field equilibrium paths from
(t,x) are s -> X(y,t-s) with X(y,t) = x (companion 3.6).

FACT 4 (companion 5.4 and Lemma 8). For 0 < x <= 1 every minimiser y lies in (0,x), satisfies X(y,t) = x and t lambda(y) <= 1, and
dF/dx = P(t,y), dF/dt = -x P^2/2 there; dF/dy = 0 there. In varrho = y^{1/2} the derivative of F is (4/t)(chi(t,varrho) -
zeta), where chi(t,varrho) = varrho (1 + t g(varrho^2)/2) = X^{1/2}. ORDER: for x1 < x2 every minimiser at x1 is smaller
than every minimiser at x2. The set of minimisers has closed graph. z = P(t,y) where the minimiser y is unique.

FACT 5 (companion, Lemma 6). If y is a minimiser at (t2,x) and 0 < t < t2, then y is the only minimiser at (t, X(y,t)).

FACT 6 (companion, Lemma 7; used in 6.7). Let y0 lie between the extreme minimisers at (t0,x0), 0 < x0 < 1. Then for t >=
t0, as long as it stays below 1, there is a locally Lipschitz sigma(t), sigma(t0) = x0, with y0 between the extreme
minimisers at (t,sigma(t)) and 0 <= sigma' <= v sigma.

A PREFIX BIRTH is a label y0 with lambda(y0) > 0, t0 = 1/lambda(y0), x0 = X(y0,t0) < 1, such that for some d > 0: t
lambda(y) < 1 whenever t < t0 and X(y,t) <= x0 + d. Its FIBRE is {y in [0,1] : X(y,t0) = x0}. (A second notion, the birth
point of a field, is defined in 6.5; the two are kept apart.)

FACT 7 (companion, Lemmas 9 and 10; g in C^2). If z has a jump in (0,T) x (0,1), that is, two minimisers at some point,
there is a prefix birth with t0 < T.

FACT 8 (companion, Lemma F; g in C^2). Between two labels of the fibre of a prefix birth there are only labels of the
fibre, and on the fibre lambda = 1/t0 and lambda' = 0. Every limit point of the minimiser y(t,x), t < t0, x <= x0 + d, as
(t,x) -> (t0,x0), lies in the fibre.

FACT 9 (companion, Lemma 11). At a prefix birth there is a curve sigma as in Fact 6 from (t0,x0), and for t > t0 there
are two minimisers y_- < y0 < y_+ at (t,sigma(t)).

### 2.4 Paths of a limit

FACT 10 (companion, Proposition P; g in C^1, beta >= 0). Every subsequence of N has a further one along which p_N(t,.) ->
pi(t,.) in L^1(0,1) for every t in [0,T], pi nonincreasing and right continuous in x (at x = 1 its left limit), 0 <= pi <=
v. Along it the following holds for every horizon t in (0,T]. S_x is the set of Lipschitz z from [0,t] to [0,1] with z(0)
= x and z' = -z pi(t-s,z) for almost every s.
(a) For almost every x in (0,1), S_x has exactly one element Phi_x.
(b) If z1 is in S_{x1}, z2 in S_{x2} and x1 < x2, then z2 - z1 >= (x2 - x1) e^{-vs}.
(c) For almost every x, with y = Phi_x(t): X(y,t) = x, Phi_x(s) = X(y,t-s), and pi(h,Phi_x(t-h)) = P(h,y) for almost
every h in (0,t).
(d) The identity at elapsed time zero: for almost every x, pi(t,x) = g(y) - (1/2) int_0^t pi(t-u,Phi_x(u))^2 du; hence by
(c) pi(t,x) = P(t,y).
(e) If K(0) = floor(N U), U uniform on (0,1) and the moves independent of U given K(0), then E sup_s |K(s)/N - Phi_U(s)|
-> 0, where K(s) is the number of players in S at elapsed time s.
(f) Let L' be a set of full measure of points as in (a), let x be in (0,1), and let f be a path with sup_s |Phi_y - f| ->
0 as y -> x in L'. Then for every initial number K(0), random or not, with K(0)/N -> x in probability, K(s)/N -> f(s) in
probability, uniformly on [0,t].

FACT 11 (companion, Theorems 3 and 4 (ii)). Let g be C^1, beta >= 0, and suppose no subsequence of p_N converges to z in
L^1((0,T) x (0,1)). Then there is no subsequence along which, for almost every (t,x) in (0,T) x (0,1), the share of the
game with horizon t started from x converges to the planner's path; and for every choice of selected paths as in Theorem 4
(i) of the companion, the set of (t,x) at which the selected path does not minimise the planner's cost has positive
measure. This is a set in the product of horizons and initial shares; nothing is claimed at each horizon separately.

### 2.5 Several states

In a game with d = d1 + d2 states, d1 "source" states and d2 "target" states, every source joined to every target, cost (1
- beta) g(mu) in a source and -beta g(mu) in a target, mu the share of the others in the sources, the equilibrium is that
of the two-state game at time d2 t, and so is the planner's value (companion 2.4). The mean-zero costs have beta = d1/d.

## 3. After the folds: which equilibrium

CONVENTIONS. All functions of x below are taken RIGHT CONTINUOUS in x (at x = 1 the left limit); this is the
representative used for pi, for fields of labels and for the planner's field. EXIT: a front which reaches x = 1 is gone,
and it does not come back; if at an event a front reaches 1 while others would merge there or continue, only the exit is
recorded.

This section says which paths the finite games select, and that the whole sequence converges.

Three words first. A FRONT is a share at which the limit of the value differences jumps: just left and just right of it
the players follow characteristics with two different labels yL < yR. A BIRTH is the moment at which a new front appears,
with no jump yet, where neighbouring characteristics which are still in use first cross. A MERGER is the moment at which
neighbouring fronts reach the same share; from then on they are one front, which keeps the two outer labels.

ASSUMPTION G(T). g is C^2, positive and nonincreasing on [0,1], and lambda' has finitely many zeros in {y in [0,1] :
lambda(y) >= 1/(2T)}.

Every g which is real analytic on a neighbourhood of [0,1] satisfies G(T) for every T: otherwise the zeros accumulate,
so lambda' = 0 identically, while lambda(0) = -g(0)/2 < 0 < 1/(2T) <= lambda at the zeros. So G(T) holds for e^{-4y},
for the costs A and B of section 7 and for the test cost there. What it excludes, at levels of lambda of at least
1/(2T): lambda constant on an interval, and infinitely many oscillations of lambda. Below that level g is free.

Put D_t = {y in [0,1] : t lambda(y) > 1}, the labels at which X(.,t) decreases. A FIELD y(t,x), 0 <= t <= T, 0 < x < 1,
assigns a label with X(y(t,x),t) = x, nondecreasing and right continuous in x; the left limit is written y(t,x-). The LIVING labels A_t are the closed essential range of y(t,.). The fronts are the jumps x_j
of y(t,.) in (0,1), with yL_j = y(t,x_j-) < yR_j = y(t,x_j); the open interval (yL_j,yR_j) is the GAP of the front. Nothing
below is claimed about values or paths at a front.

WAVES. Let p_l > p_r > 0, k >= 0 and J = p_l - p_r. A WAVE for (p_l,p_r,k) is a number S together with a nondecreasing f
on the line, f(-oo) = 0, f(+oo) = 1, such that

    S f'(xi) = [1 - (J/p_l) ((1-k) f(xi) + k f(xi-1))] (f(xi) - f(xi-1)).                                       (T)

Waves exist and all of them have the same S (Lemmas 3 and 4). The WAVE SPEED is spd(p_l,p_r,k) = p_l S. It lies between
p_r and p_l, does not decrease in p_l, p_r or k, and spd(c p_l, c p_r, k) = c spd(p_l,p_r,k). Moreover

    spd = (p_l + p_r)/2 + (2k - 1)(J/2) E,       E = integral of (f(xi) - f(xi-1))^2 d xi,   0 < E < 1,

so spd - (p_l+p_r)/2 has the sign of k - 1/2.

THE FRONT EQUATION. With k(t,yL,yR) = beta (1 + t g(yL)/2)(1 + t g(yR)/2), a front with labels yL and yR obeys

    x' = x spd( P(t,yL), P(t,yR), k(t,yL,yR) ).                                                                       (R)

THEOREM 1 (PROVED). Assume G(T) and beta >= 0.
(i) Limit. There is a field y with y(0,x) = x such that the whole sequence p_N(t,.) converges in L^1(0,1), uniformly in
t in [0,T], to pi(t,x) = P(t,y(t,x)). (The values V_i converge likewise to -beta g(y).)
(ii) Shape. Labels are only lost: A_t decreases with t. No living label lies in D_t. y(t,.) has finitely many fronts, at
most as many as lambda has local maxima c, the end y = 1 included, with t lambda(c) > 1, and is continuous elsewhere.
(iii) Motion. Outside finitely many EVENT TIMES each front position is C^1 and obeys (R), with yL_j nonincreasing and yR_j
nondecreasing. Front positions are nondecreasing and v-Lipschitz, also through events.
(iv) Events. At a time 0 < te < T new fronts appear exactly at the shares X(c,te), where c is an interior local maximum of
lambda with te lambda(c) = 1, c is living, c lies in no closed gap of time te, and X(c,te) < 1 (a BIRTH POINT, 6.5); both
labels of such a front tend to c as t decreases to te. Fronts which meet continue as one front with the outer labels. A front which reaches x =
1 is gone (the exit convention takes precedence). No front splits.
(v) Uniqueness. y is the only field with labels only lost, continuous in t as a map into L^1(0,1), whose fronts obey (R)
between event times.
(vi) Paths. Let 0 < t <= T and let x in (0,1) be a point at which y(t,.) is continuous. If K(0)/N -> x in probability,
then the empirical share of the game with horizon t converges in probability, uniformly in elapsed time s in [0,t], to
the path X(y(t,x),t-s).

So the finite game selects one equilibrium path from every initial share which is not on a front.

CONSEQUENCES for every front (PROVED, section 6.6).
(a) If beta >= 1/2, then k > 1/2: for t > 0 the front is strictly faster than x (p_l+p_r)/2, that is than the arithmetic
mean of the two states which it carries itself.
(b) If beta = 0, then k = 0 and spd = J/ln(p_l/p_r), the logarithmic mean.
(c) Since p_r < spd < p_l, characteristics enter a front from both sides.
(d) For the d-state game of section 2.5 with the mean-zero costs, beta = d1/d, the theorem holds under G(d2 T) for every
d and every grouping, in two-state time d2 t. In real time a front solves x' = d2 x spd.
(f) In distributions on (0,T) x (0,1), pi_t + (x pi^2/2)_x is the sum over the fronts of J (x_j' - x_j (p_l+p_r)/2)
times the unit mass at x_j(t). So the limit is in general not a weak solution of the planner's conservation law.
(g) If at some time t neither y(t,.) nor the planner's field y*(t,.) (section 4) has a front, then pi = z at time t, also
with several folds. (A front of the planner can remain after the game's last front has left.)

ASSUMPTION F (one fold). g is C^2, positive and nonincreasing on [0,1]. There is y0 in (0,1) with lambda(y0) > 0 such
that lambda' > 0 at every y < y0 with lambda(y) >= 0, and lambda' < 0 at every y > y0 with lambda(y) >= 0. With t0 =
1/lambda(y0) and x0 = X(y0,t0), one has x0 < 1.

Then y0 is the only local maximum of lambda at a nonnegative level; negative local maxima are not restricted. For t > t0
the equation t lambda = 1 has one root al(t) < y0 and at most one root ga(t) in (y0,1]. Let T1 be the first time at which
ga(t) exists and X(ga(t),t) = 1. It is finite, and ga exists for t0 < t <= T1 (6.7). So for t0 < t <= T1 the map X(.,t)
increases up to al(t), decreases from al(t) to ga(t), and increases again. This three-branch picture does not persist in
general: for g = e^{-4y}, lambda(1) = 3.5 e^{-4} > 0, and at t = 20 one has t lambda(1) > 1, so X decreases from al all
the way to 1 and ga does not exist. For t > T1 we use only al and the left branch. For t0 < t < T1 the CUSP is the set of
shares x with X(ga(t),t) <= x <= min(X(al(t),t), 1). The two OUTER BRANCHES are the roots of X(y,t) = x on their full
domains: y_-(t,x) in [0,al(t)], for 0 <= x <= min(X(al,t),1), and y_+(t,x) in [ga(t),1], for X(ga,t) <= x <= 1. For t <=
t0 there is only one root for each x.

COROLLARY (one fold; PROVED). Assume F and beta >= 0.
(i) There is exactly one absolutely continuous x(t), t0 <= t <= T*, with x(t0) = x0, which stays in the cusp and solves
x' = x spd with the states of the outer branches, up to the first time T* at which it equals 1; and T* <= T1.
(ii) For every t the whole sequence p_N(t,.) converges in L^1(0,1), uniformly on compact time intervals, to pi(t,.).
Here pi = z for t <= t0; for t0 < t < T*, pi(t,x) = P(t,y_-(t,x)) for x < x(t) and P(t,y_+(t,x)) for x > x(t); and pi =
P(t,y_-) for t >= T*. From T1 on pi = z again.
(iii) Theorem 1 (vi) holds for every t and every x in (0,1), except x = x(t) when t0 < t < T*.

(e) The planner's front (PROVED under F). Under F the planner has two minimisers, after t0, on a curve sigma(t) from
(t0,x0), with sigma' = sigma (p_l+p_r)/2, the states being taken at (t,sigma(t)), for as long as sigma is inside (0,1).
Compare the two fronts on their common open lifetime: t0 < t < t*, where t* is the first time at which one of them reaches
1 (t* <= T1). Let m0 = 1 + t0 g(y0)/2, and let k along the planner's front be computed with the two labels at
(t,sigma(t)). If beta m0^2 > 1/2, the game's front is strictly ahead of the planner's for as long as k - 1/2 stays
positive along the planner's front; for beta >= 1/2 that is the whole period, and for t > t0 and sigma(t) < x < x(t) the
game selects the label y_- although the planner's only minimiser is y_+. If beta m0^2 < 1/2, the game's front is behind,
for as long as k - 1/2 stays negative along the planner's front; for beta = 0 that is the whole period. So under F, when
beta m0^2 is not 1/2, p_N does not converge to z in L^1((0,T) x (0,1)) for T > t0, and here g is only C^2. For beta m0^2 =
1/2 see section 4.

The costs g(y) = e^{-4y} and the costs A and B of section 7 satisfy F.

## 4. Which shocks the finite game follows

THE PLANNER'S FIELD. y*(t,x) is the largest minimiser at (t,x), with y*(0,x) = x. It is right continuous in x, and under
G(T) it is admissible (6.8). Its event times (6.5) are called the EVENT TIMES OF z.

A jump of z has two extreme minimisers y_- < y_+ at a share x (the two one-sided limits of the labels) and its own value
of the coefficient, k = beta m1 m2 with m_i = 1 + t g(y_i)/2. Since X(y_i,t) = x, m_i = (x/y_i)^{1/2}, so k = beta
x/(y_- y_+)^{1/2}. At a merger there may be further minimisers; the criterion does not concern other pairs.

THEOREM 2 (PROVED). Assume G(T) and beta >= 0. Then p_N -> z in L^1((0,T) x (0,1)) if and only if k = 1/2 on every jump
of z at all times below T other than the event times of z. (This holds if z has no jump.)

The reason is that the planner's front moves with x (p_l+p_r)/2 and the game's with x spd, and spd = (p_l+p_r)/2 exactly
when k = 1/2.

THEOREM 3 (PROVED). Let g be real analytic and positive on a neighbourhood of [0,oo), nonincreasing on [0,1], and let
lambda have ONE HUMP: for every L > 0 the set {y >= 0 : lambda(y) > L} is an interval or empty. Then for every beta >= 0
and T > 0, p_N -> z in L^1((0,T) x (0,1)) if and only if z has no jump in (0,T) x (0,1).

This covers g = e^{-4y}, also at beta = 2/9, and the costs A and B of section 7. It is the values of g beyond 1, where no
game is defined, which carry the proof: they enter through analytic continuation.

THEOREM 4 (PROVED). For every beta in (0,1/2) there is a positive, nonincreasing g in C^oo[0,1], with one positive hump,
and a time t0, such that for every T > t0 the planner's z has a jump in (0,T) x (0,1), and nevertheless p_N -> z in
L^1((0,T) x (0,1)). The cost is explicit (6.8), and k = 1/2 during the whole life of its shock.

So the finite games do follow the planner through some shocks, and in the companion's criterion for 0 < beta < 1/2 some
exclusion is necessary.

THEOREM 5 (births; PROVED). Let g be positive, nonincreasing and C^4, let c be a local maximum of lambda with
lambda''(c) < 0, t0 = 1/lambda(c) and x0 = X(c,t0) < 1. Suppose that either (i) c is a prefix birth (2.3), or (ii) G(T)
holds, t0 < T, and c is a birth point of the planner's field y* (6.5). (Case (ii) does not ask for the prefix condition,
which an earlier fold elsewhere can violate.) Put m0 = 1 + t0 g(c)/2, varrho0 = c^{1/2}, w(varrho) = varrho
g(varrho^2), w3 = w'''(varrho0) and w4 = w''''(varrho0).
(a) There are d > 0 and a C^1 curve sigma on (t0,t0+d), sigma(t) -> x0, such that z has exactly two minimisers at
(t,sigma(t)); both labels tend to c as t decreases to t0.
(b) Along this jump k(t) -> beta m0^2 and w3 > 0. Let m1, m2 be its two values of 1 + t g/2, so that m1 m2 -> m0^2.
Extended by these limits to t0, ln(m1 m2) has at t0 the right derivative

    d ln(m1 m2)/dt (t0+) = g(c)/m0 + (12/(t0^2 w3 varrho0^2)) (1 + varrho0 w4/(5 w3))   =: R0.                    (FO)

So k, extended in the same way, has there the right derivative k'(t0+) = beta m0^2 R0, for every beta >= 0. (At beta =
0, k vanishes identically.)
(c) Suppose that some subsequence of p_N converges to z in L^1(U), where U is an open set of (t,x) which contains
(t,sigma(t)) for t0 < t < t0 + d. Then k = 1/2 on the jump for these t; in particular beta m0^2 = 1/2 and R0 = 0.

So a shock which the game follows from its birth needs beta m0^2 = 1/2 and a vanishing R0.

WHAT FOLLOWS. Under G(T) the equivalence "p_N -> z on (0,T) x (0,1) if and only if z has no jump there" holds in each of
these cases: beta = 0 or beta >= 1/2 (then k = 0, or k > 1/2 for t > 0); beta m0^2 is not 1/2 at some birth point of the
planner's field with t0 = 1/lambda(c) < T (with one fold this excludes one value of beta); g is C^4 and R0 is not 0 at
some nondegenerate birth point of the planner's field with t0 < T; g is as in Theorem 3. With d states in the grouped
form, beta = d1/d and two-state horizon d2 T, the same holds (2.5). For every d1 < d2 Theorem 4 gives a smooth cost for
which an exclusion is needed. In the cases listed, if z has a jump, no subsequence of p_N converges to z (by Theorem 1
the whole sequence has one limit), so Fact 11 applies: the selected paths fail to minimise on a set of positive measure in
the product of horizons and initial shares.

NUMERICS for the exception. For the cost of Theorem 4 with beta = 0.045, varrho0 = 0.216, t0 = 1 (not altered near 0), at
T = 1.4, the average of |p_i - z| is 4.5e-3, 1.1e-3, 2.8e-4 for M = 1000, 4000, 16000. With the same g and beta = 0.3 it
is 5.0e-2, 3.7e-2, 3.4e-2, and with beta = 0 it stays at 6.7e-3 to 6.8e-3.

## 5. The idea

In a limit every share is carried by a planner's characteristic, and labels are only lost. The measure of the set of
shares with a label at most u is then nondecreasing and v-Lipschitz in t for every u. With Assumption G(T) this alone
gives finitely many fronts, the description of births and mergers, and exit at x = 1. It leaves open only the speed of a
front. An energy identity for one combination of the two value functions, with a coefficient k fixed by the two labels at
the front, forces a_i - k e_i -> 0 near the front. Then r obeys one scalar lattice equation with a known coefficient, and
the travelling waves of that equation are barriers from below and from above. This fixes x'. The speed does not decrease
with the states, which gives uniqueness. Neither compactness on the scale of single sites nor a description of the layer
is used. The layer is seen in r, not in p. The speed is that of x after multiplication by x: a front obeys x' = x spd.
With the field known, to follow the planner means that every front moves with the mean of its two states, that is k = 1/2.

## 6. Proofs

### 6.1 The labels of a limit

LEMMA 1 (limits and labels; g in C^1, beta >= 0). Every subsequence of N has a further one along which p_N -> pi and V_N
-> Vb in L^1(0,1), uniformly in t in [0,T]. Along it, for every t and almost every x there is a label y(t,x) with X(y,t) =
x, pi = P(t,y) and Vb = -beta g(y); y(t,.) is nondecreasing; and the path Phi_x of Fact 10 is X(y,t-s). Labels are kept:
if t1 < t2, then y(t1, X(y,t1)) = y for y = y(t2,x), for almost every x.
Proof. Uniform convergence in time. By (1), V_i' = -i p_{i-1} a_{i-1}, and p_i' = i (p_i + a_{i-1}) delta_i - p_i^2/2.
Here i/M <= 1, p <= v, a <= beta v, the sum of a_i is at most beta v and the sum of delta_i at most v. So (1/M) sum
|V_i'| <= beta v^2 and (1/M) sum |p_i'| <= (1+beta) v^2 + v^2/2: p_N and V_N are uniformly Lipschitz in t as maps into
L^1(0,1). For each t they are bounded monotone functions of x, hence lie in a compact set of L^1. Arzela-Ascoli gives the
subsequence, and Fact 10 applies to it at every horizon.
Labels. Fix t. By Fact 10 (c), (d), for almost every x, Phi_x(s) = X(y,t-s) with y = Phi_x(t), X(y,t) = x and pi(t,x) =
P(t,y). The paths keep their order (Fact 10 (b)), so y is nondecreasing in x.
Values. By (1), V_{K(s)}(t-s) has drift zero. Start as in Fact 10 (e) with K(0) = floor(N U) <= M. Since the moves are
independent of U given K(0), E[V_{K(t)}(0) | U] = V_{floor(N U)}(t). Now K(t)/N -> Phi_U(t) = y(t,U) in probability,
V_K(0) = -beta g(K/M) and |K/M - K/N| <= 1/M. A conditional expectation does not increase an L^1 distance, so V_{floor(N
U)}(t) -> -beta g(y(t,U)) in L^1. For U in [x_i, x_{i+1}), floor(N U) is i or i+1. So V_{floor(N U)}(t) and V_N(t,U)
differ by at most a_i, whose average tends to 0.
Labels are kept. The share equation at horizon t1, z' = -z pi(t2-s,z) for s in [t2-t1, t2], is the restriction of the one
at horizon t2. When x is uniform, Phi_x(t2-t1) = X(y,t1) has a bounded density (Fact 10 (b)). So for almost every x it is
a point from which the equation at horizon t1 has one solution, and at which the formulas above hold. That solution is
the rest of Phi_x, whose end value is y. QED

ADMISSIBLE FIELDS. From here on T is fixed and G(T) holds. Call a field y(t,.), 0 <= t <= T, with values in [0,1],
nondecreasing and right continuous in x in (0,1), ADMISSIBLE if X(y(t,x),t) = x, A_{t2} is contained in A_{t1} for t1 <
t2, and t -> y(t,.) is continuous into L^1(0,1). The right continuous version of the field of Lemma 1 is admissible. The
identity X(y,t) = x survives by continuity of X, and pi = P(t,y) holds almost everywhere. Since 1 - t P(t,y)/2 = 1/(1 +
t g(y)/2), one has y = x (1 - t pi/2)^2, so y is continuous in t because pi is. Nesting: let U be open and disjoint from
A_{t1}, and x' = X(y(t2,x),t1). Then y(t2,x) = y(t1,x') for almost every x (labels are kept), and x' has a bounded
density when x is uniform. So the set of x with y(t2,x) in U has measure zero.

LEMMA 2 (positions, gaps). Let y be admissible and v = g(0). Put H_t(u) = measure of {x : y(t,x) <= u}, for u in [0,1],
and Y_t = y(t,1-).
(a) y(t,.) is strictly increasing, y(t,x) <= x, and X(Y_t,t) = 1. If y(t',.) is continuous at x, then y(t_n,x_n) ->
y(t',x) whenever t_n -> t' and x_n -> x. H_t(u) is continuous in (t,u). H_t(u) = X(u,t) for u in A_t.
(b) The bounded components (yL,yR) of [0,Y_t] minus A_t, the gaps, correspond to the jumps of y(t,.): y(t,.) jumps from yL
to yR at x = X(yL,t) = X(yR,t), which lies in (0,1), and H_t = x on [yL,yR].
(c) For every u and t1 < t2:   0 <= H_{t2}(u) - H_{t1}(u) <= v (t2 - t1).
(d) A_t and D_t are disjoint. Let C be the set of local maxima c of lambda on [0,1] with T lambda(c) > 1. C is finite,
and each gap contains a point c of C with t lambda(c) > 1. So there are finitely many gaps.
Proof. (a) X(y,t) = x is strictly increasing in x, and X(y,t) >= y. Monotone functions which converge in L^1 converge at
every point of continuity of the limit, also at moving points: squeeze between two fixed points of continuity on the two
sides. Since y(t,.) takes each value at most once, the indicator of {y(t_n,x) <= u_n} converges for almost every x when
(t_n,u_n) -> (t,u); so H is continuous. If u = y(t,x) at a point of continuity x, then {y(t,.) <= u} = (0,x] and H_t(u)
= x = X(u,t). Such u are dense in A_t, and both sides are continuous.
(b) A_t is the support of the distribution function H_t, and it contains 0 and Y_t. So H_t is constant on [yL,yR], and its
value x is X(yL,t) = X(yR,t) by (a). x > 0 since yR > 0, and x < 1 since there are labels above yL. Constancy says that y(t,.) <=
yL left of x and y(t,.) >= yR right of x, and yL and yR, being points of the support, are the one-sided limits. Conversely,
at a jump the values avoid the interval between the two limits, which lie in A_t.
(c) If u is in A_{t2}, it is in A_{t1}, so H_{ti}(u) = X(u,ti). Here X(u,t2) <= 1, X increases in t, and X_t = X P <= v
while X <= 1. If u is in a gap (yL,yR) of time t2, then H_{t2} has one value x at yL, u, yR. By the first case at yL and yR and
monotonicity in u, x - v (t2-t1) <= H_{t1}(yL) <= H_{t1}(u) <= H_{t1}(yR) <= x. If u >= Y_{t2}, then H_{t2}(u) = 1 >=
H_{t1}(u) >= H_{t1}(Y_{t2}) >= 1 - v (t2-t1), by the first case.
(d) If A_t met the open set D_t of [0,1], some point of continuity x would have y(t,x) in D_t, and so would the points
near it; y is strictly increasing there while X(.,t) decreases: impossible. Next, lambda(0) < 0. A component of {lambda >
1/(2T)} which does not reach 1 has lambda = 1/(2T) at both ends, so it contains a zero of lambda'. By G(T) there are
finitely many components, each cut by the zeros into finitely many intervals of strict monotonicity. Hence C is finite,
and so is every set {lambda = 1/t}, t <= T. Now let (yL,yR) be a gap. If it missed D_t, X(.,t) would be nondecreasing on
[yL,yR] with equal ends, hence constant, and t lambda = 1 on an interval. So (yL,yR) meets a component of D_t. That component
contains no point of A_t, so it lies in (yL,yR). The maximum of lambda over its closure exceeds 1/t and is attained inside
it or at 1, hence at a point of C. QED

### 6.2 The waves

The FROZEN LATTICE is, on all integers i,

    rho_i' = q_i (rho_{i-1} - rho_i),        q_i = (1-k) rho_i + k rho_{i-1} = rho_i + k (rho_{i-1} - rho_i).

A wave (S,f) for (p_l,p_r,k) gives its solution rho_i(t) = p_l - J f(i - spd t), spd = p_l S, which does not increase in i.
For every wave, (1-k) f(xi) + k f(xi-1) = f(xi) - k (f(xi) - f(xi-1)) <= 1, so q_i >= p_r; and S > 0, since otherwise f
could not increase from 0 to 1.

COMPARISON. For c > 0 put Psi(u,w) = max(w + k (u-w)^+, c) (u-w). For every k >= 0 it does not decrease in u, for all u,
w: for u >= w both factors are nonnegative and do not decrease in u, and for u < w the first factor does not
depend on u. It equals the right side of the frozen lattice when u >= w >= c. (Without the positive part and the floor
this is false: for k = 1, w = 1 the expression u (u-1) decreases near u = 1/4.) More generally, let Psi_i(t,u,w) not decrease in u and be Lipschitz on bounded sets, uniformly in i and t, in the form
|Psi_i(t,u,w) - Psi_i(t,u',w')| <= L(|u-u'| + |w-w'|). Let u_i, w_i be absolutely continuous and h_i integrable, with
u_i' <= Psi_i(t,u_{i-1},u_i) + h_i(t) and w_i' >= Psi_i(t,w_{i-1},w_i) + h_i(t), and u, w bounded, on all integers, or on
the sites i0 < i <= i1 with u <= w at i0 at all times (all of these hold in 6.4). If u <= w at the start, then u <= w. Proof: with d_i = u_i - w_i one has d/dt d_i^+ <= L (d_{i-1}^+ + d_i^+),
since replacing u_{i-1} by w_{i-1} costs at most L d_{i-1}^+. Integrate and apply Gronwall to sup_i d_i^+. QED

LEMMA 3 (existence). For every J' = J/p_l in (0,1) and every k >= 0 there is a wave with S in (1-J', 1).
Proof. Write d(xi) = f(xi) - f(xi-1) and q = 1 - J' f + J' k d, so that (T) is S f' = q d.
The wave at -oo. For S in (0,1) let mu > 0 be the root of S mu = 1 - e^{-mu}, and h_n = 1 - e^{-n mu}, so h_1 = S mu. Put
z = e^{mu xi} and look for f = F(z) = sum b_n z^n with b_1 = 1. Comparing coefficients in (T) gives, for n >= 2,

    (n h_1 - h_n) b_n = J' sum_{a+c=n} (k h_a - 1) b_a b_c h_c.

The numbers n h_1 - h_n increase with n and equal h_1^2 at n = 2. Let S run over a compact interval in (0,1). There h_1
>= eta > 0, so |b_n| <= C sum_{a+c=n} |b_a| |b_c| with C = J'(1+k)/eta^2. The solution of B_1 = 1, B_n = C sum B_a B_c
has the generating function (1 - sqrt(1 - 4 C z))/(2C). So the series and its derivatives converge uniformly, for all
these S, in |z| <= r0 = 1/(8C), they are continuous in S, and F(z) = z + O(z^2). Take f(xi) = F(r e^{mu xi}) for xi <= 0
with a fixed small r <= r0: then f > 0, f' > 0 and f -> 0 at -oo. Another r is a translate, and nothing below depends on
translation.
Continuation. (T) is an ordinary differential equation for f(xi) on each unit interval, given the previous one; solve it
step by step while f < 1. There d > 0: at a first zero of d, d = integral of f' over (xi-1,xi) > 0, because f' = q d/S > 0
before (q >= 1 - J' f > 0). So f increases while f < 1, and it can be continued as long as f < 1. Let A be the set of S in
[1-J',1) for which f reaches 1, B those with f < 1 everywhere and sup f < 1, and C the rest (f < 1 everywhere, sup f = 1).
A is relatively open: at the point where f = 1 one has d > 0 and q >= 1 - J' + J' k d > 0, so f crosses 1 with positive
slope, and f depends continuously on S.
B is open. Let S be in B and L = sup f. Then f' is uniformly continuous and integrable, so f' -> 0 and d -> 0. Suppose 1 -
J' L >= S. Then q/S > 1 everywhere, since f < L. So d(xi) = integral over (xi-1,xi) of (q/S) d exceeds the average of d
there. Let m > 0 be the minimum of d on [0,1] and m' < m. A first point beyond 1 with d <= m' would have d > m' on the unit
interval before it, hence d > m'. So d >= m everywhere beyond 0, against d -> 0. Therefore 1 - J' L < S. Choose L' in
(L,1), lam < 1, sig > 0 and eta > 0 such that q/S' <= lam when S' is near S, L - sig <= f <= L' and 0 <= d <= eta. Take xi1
so late that for S itself f(xi1-1) > L - sig and d is very small on [xi1-1,xi1]; this persists for S' near S, say with d <=
eta1. While f <= L' and d <= eta after xi1, the increase D = f(Xi) - f(xi1) satisfies

    D = integral_{xi1}^{Xi} (q/S') d <= lam integral_{xi1}^{Xi} d <= lam (D + eta1),

since the integral of d over (xi1,Xi) is at most f(Xi) - f(xi1-1). So D <= lam eta1/(1-lam). Choosing eta1 < eta keeps d <= eta1 < eta on [xi1-1,xi1], so a first point xi > xi1 with d(xi) = eta would satisfy d(xi) <= lam eta < eta (impossible), and for eta1 small f =
L' cannot be reached either. So S' is in B. S near 1 is in B. Put h = 1 - S. Then mu = 2h + O(h^2). Put th = 4h. Then
d < th f everywhere. Near -oo, d/f -> h_1 = S mu, about 2h. At a first point with d = th f one has before it, with k th
<= 1/2, q <= 1 - J' f (1 - k th) <= 1 - J' f/2 <= 1, so f' <= d/S <= th f/S and hence d(xi) <= f(xi)(1 - e^{-th/S}). But
1 - e^{-th/S} = 4h - 4h^2 + O(h^3) < th: contradiction. So q <= 1 - J' f/2 everywhere. If f reaches alp = 8h/J' < 1, at
xi1, then afterwards q/S <= (1 - 4h)/S = 1 - 3h/S, and d <= 4 h alp on [xi1-1,xi1]. The computation just made gives D <=
4 h alp (S/(3h)) <= 4 alp/3. So sup f <= (7/3) alp < 1 for small h. If f never reaches alp, this is clear. S = 1 - J' is
in A. If it were in B, then 1 - J' L < S = 1 - J' would give L > 1. If it were in C, then q/S > 1 everywhere and d could
not tend to 0, as above. So A and B are nonempty, disjoint and relatively open in the interval [1-J',1). Hence C is not
empty, and it does not contain 1 - J'. For S in C, f is a wave. QED

LEMMA 4 (one speed, and its dependence on the states). All waves for (p_l,p_r,k) have the same speed spd. It does not
decrease in p_l, p_r, k. It is homogeneous: spd(c p_l, c p_r, k) = c spd(p_l,p_r,k). If the left states are at most v, the
right states at least m > 0 and D is the largest difference of the two pairs, then |spd - spd*| <= v D/m at equal k. For h
>= 0, 0 <= spd(p_l,p_r,k+h) - spd(p_l,p_r,k) <= spd h J/p_r. Finally p_r < spd < p_l, and the identity for spd of section 3 holds.
Proof. SLIDING. Let u_i(t) = U(i - c t) be a subsolution and w_i(t) = W(i - c' t) a supersolution of the frozen lattice
with Psi, where U and W are continuous and nonincreasing, with limits u_l > u_r and w_l > w_r at -oo and +oo, u_l < w_l,
u_r < w_r and u_l > w_r. Then c <= c'. Indeed choose i1 with w_i >= u_l for i <= i1, and shift U so far to the left that
U(i) <= w_r for i > i1. Then u <= w at time 0, hence always. If c > c', follow sites i with i - c t in [L, L+1]. There i
- c' t -> oo, so w_i -> w_r, and u_i >= U(L+1). So U(L+1) <= w_r for every L, and L -> -oo gives u_l <= w_r.
Contradiction. Monotonicity and uniqueness. Let (p_l,p_r,k) <= (p_l*,p_r*,k*) with p_l > p_r*, with waves of speeds spd,
spd*. Let 0 < eps < spd, drop = eps p_r/spd, and let u be the first wave moved at speed spd - eps and lowered by drop. With D_i
= rho_{i-1} - rho_i >= 0 and q = q_i(rho) >= p_r,

    u_i' = (1 - eps/spd) q D_i <= (q - drop) D_i <= (u_i + k* D_i) D_i,

so u is a subsolution of the lattice with k*. By sliding against the second wave, spd - eps <= spd*. So spd <= spd*. Equal
parameters give uniqueness. For any two ordered pairs join them by a segment; on it p_l - p_r stays at least the smaller
of the two jumps. Apply the above in steps shorter than that. Homogeneity: (T) contains only J/p_l. The bound in the
states: each pair is at most (1 + D/m) times the other, so monotonicity and homogeneity give spd* <= (1 + D/m) spd and
conversely; use spd < p_l <= v. The bound in k. Let w be the wave for k run at speed (1+th) spd, th = h J/p_r. Then w_i' =
(1+th) q D_i with D_i <= J, and (1+th) q >= q + h J >= q + h D_i. So w is a supersolution of the lattice with k + h. Let
u be a wave for k + h with both states multiplied by 1 - eps. By sliding, (1-eps) spd(k+h) <= (1+th) spd. Let eps -> 0. p_r
< spd < p_l: Lemma 3 and uniqueness. The identity: with d = f(xi) - f(xi-1), integrating translates of f and of f^2 over
(-R,R) gives integral d = 1 and integral (f(xi) + f(xi-1)) d = 1. So I1 = integral f(xi) d and I2 = integral f(xi-1) d
satisfy I1 + I2 = 1 and I1 - I2 = integral d^2 = E. Integrating (T), S = 1 - (J/p_l)((1-k) I1 + k I2), which is the
formula. Here E > 0, and E < 1 since d is continuous, lies in [0,1], tends to 0 at both ends and has integral 1. QED

There is no rule for adding one constant to both states, and spd is not 1-Lipschitz in them: for k = 0 the speeds for
(2,1) and (3,2) are 1/ln 2 and 1/ln(3/2), which differ by more than 1.

### 6.3 One isolated front: the affine relation

THE LOCAL SETTING. g is positive, nonincreasing and C^2, and beta >= 0. I = [t1,t2] is an interval of times and O =
(x_a,x_b) with 0 < x_a < x_b < 1. Take a subsequence as in Lemma 1, so that X(y,t) = x, pi = P(t,y) and Vb = -beta g(y)
with y = y(t,x). There is a Lipschitz nondecreasing x(t) in O, t in I, such that: on each of the two sides x < x(t) and x > x(t)
of I x O, y is continuous and extends continuously to the closure of the side; X_y(y,t) >= 0 at the labels of each side;
and the one-sided labels yL(t) = y(t,x(t)-), yR(t) = y(t,x(t)+) are absolutely continuous, with yL < yR. Put

    k(t) = beta (1 + t g(yL)/2)(1 + t g(yR)/2),     p_l = P(t,yL),     p_r = P(t,yR),     J = p_l - p_r.

Since X(yL,t) = X(yR,t) with yL < yR, g(yL) > g(yR) and J > 0.

LEMMA 5 (one isolated front). In the local setting:
(a) for every compact [c1,c2] in O, the integral over I of the maximum of |a_i(t) - k(t) e_i(t)| over c1 <= x_i <= c2
tends to 0;
(b) x is C^1 and x' = x spd(p_l,p_r,k) on I. Part (a) is proved here and part (b) in 6.4. No assumption is made that k <= 1 or that e_i
has an exact sign; the proof of (b) uses the quantitative bound (6).

Uniform convergence off the front. Let c1 < c2 be points of O and rho > 0. The functions p_N and V_N converge to pi and
Vb uniformly on the compact set of (t,x), t in I, x in [c1,c2], |x - x(t)| >= rho: they are monotone in x and converge in
L^1 uniformly in t, and the limits are continuous on a neighbourhood of this set on each side, so squeeze a value between
averages over short intervals on its two sides, inside O. (Near the ends of (0,1) or at the front nothing uniform is
claimed.) Hence a_i -> 0 and r_i = p_i - a_i -> pi uniformly there.

Proof of (a). Put gam(t) = beta t g(yL) g(yR)/2. A direct computation gives gam = -beta g(yL) + k p_l = -beta g(yR) + k p_r.
It and k are absolutely continuous. Let Q_i = k W_i + (1-k) V_{i+1} - gam = V_{i+1} + k r_i - gam. Then exactly

    Q_{i-1} - Q_i = k e_i - a_i.

Along the subsequence Q_N -> Qb = Vb + k pi - gam in L^1(O), uniformly in t, and Qb is continuous on I x O and vanishes
at the front from both sides. By (2) and (1), Q_i' = i p_i (Q_{i-1} - Q_i) + Sr_i with Sr_i = -(1-k) p_i a_i - k p_i^2/2
+ k' r_i - gam'. Let phi >= 0 be C^1 with compact support in O. Multiply by 2 Q_i phi(x_i)/M, use 2 Q_i (Q_{i-1} - Q_i)
= Q_{i-1}^2 - Q_i^2 - (Q_{i-1} - Q_i)^2, sum by parts, and write phi_i = phi(x_i):

    d/dt (1/M) sum phi_i Q_i^2 = (1/M) sum_j Q_j^2 p_{j+1} ((j+1) phi_{j+1} - j phi_j)
                                 - sum_j Q_j^2 x_j phi_j (p_j - p_{j+1})
                                 - sum_i x_i p_i phi_i (Q_{i-1} - Q_i)^2 + (2/M) sum phi_i Q_i Sr_i.             (4)

The two middle sums are nonnegative before their signs, since p_j >= p_{j+1} >= 0. All other terms converge, also at the ends of I (in (2/M) sum phi_i Q_i Sr_i, the -(1-k) p_i a_i term vanishes in the limit
because sum a_i <= beta v by Fact 1 while phi_i, Q_i, p_i are uniformly bounded), and |Sr_i| is bounded by a constant times
1 + |k'| + |gam'|. With Sg = -k pi^2/2 + k' pi - gam',

    lim integral_I [ sum Q_j^2 x_j phi_j (p_j - p_{j+1}) + sum x_i p_i phi_i (Q_{i-1} - Q_i)^2 ] dt
        = - [ integral phi Qb^2 dx ]_{t1}^{t2} + double integral [ (x phi)' pi Qb^2 + 2 phi Qb Sg ].            (5)

Next, differentiate the integral of phi Qb^2. This is done on short time intervals, because a label which lies left of the
support of phi at one time need not do so later. Take t* in I and points c1, c2 of O with c1 < x(t*) < c2, c1 left and c2
right of the support of phi. Put al0 = y(t*,c1). For t near t*, X(al0,t) lies left of the support, and al0 is still a
left label: with c' < c1 < c'' close to c1, y(t,c') < al0 < y(t,c'') and y(t,.) is continuous between them. So the labels
[al0, yL(t)] are those of the points from X(al0,t) to x(t). There x = X(y,t) and Qb = qe(t,y) = -beta g(y) + k P(t,y) -
gam, with qe(t,yL(t)) = 0. So the left part of the integral is the integral of phi(X) qe^2 X_y dy over (al0,yL(t)). The
moving end costs nothing since qe vanishes there, and the other end nothing since phi vanishes. We have dX/dt = X P, d(X_y)/dt = X_y P + X P_y
and d qe/dt = k' P - k P^2/2 - gam' = Sg. So the derivative of the left part is

    integral_{x < x(t)} [ (x phi)' pi Qb^2 + 2 phi Qb Sg ] dx + integral phi(X) X qe^2 P_y dy.

The right side of the front is the same, with the label y(t*,c2). Here P_y <= 0 since g' <= 0, and pi = P(t,y) where x =
X(y,t) is continuous and increasing on the labels. So the last terms are -integral x phi Qb^2 d nu_t over x != x(t), where
nu_t = -d_x pi >= 0 off the front. Finitely many such time intervals cover I; inserting the result in (5) gives

    lim integral_I [ ... ] dt = integral_I integral_{x != x(t)} x phi Qb^2 d nu_t dt.

Now fix t and h > 0 and let chi_h be continuous, between 0 and 1, equal to 0 for |x - x(t)| <= h and to 1 for |x - x(t)|
>= 2h. Where chi_h > 0, Q_N -> Qb uniformly and the measures with weights p_j - p_{j+1} at x_j converge weakly to nu_t. So
the liminf of the first sum in (5) is at least the integral of chi_h x phi Qb^2 d nu_t. Apply Fatou in t and then let h
-> 0. Hence the liminf of the time integral of the first sum is at least the right side above, and therefore

    integral_I sum_i x_i phi(x_i) p_i (k e_i - a_i)^2 dt -> 0.

Take phi = 1 on [c1,c2]. There x_i p_i is bounded below (Fact 1), so the time integral of the sum of (a_i - k e_i)^2
over c1 <= x_i <= c2 tends to 0. Cauchy-Schwarz in t gives (a). QED

This is a statement about differences of neighbouring sites. No statement about the fields themselves is drawn from it.

### 6.4 One isolated front: the speed

Negative part of e. For beta <= 1, e >= 0 (Fact 3). For beta > 1 put D_i = g(x_i) - g(x_{i+1}); then e_i(0) = D_i +
(beta - 1)(D_i - D_{i-1}), so e_i(0)^- <= C/M^2 since g is C^2, and the sum of e_i(0)^- is at most C/M. By (3) and Fact 3 this sum does not increase. So for every beta >= 0, at all times,

    sum_i e_i^- <= C/M,      i e_i^- <= C,      r_i - r_j >= -C/M for i <= j.                                  (6)

Proof of Lemma 5 (b). Let t* be an interior time of I, x* = x(t*), and k0, p_l, p_r, J the values at t*. Let f be a
wave for (p_l,p_r,k0), spd its speed, and rho_i = p_l - J f(i - ph(t)) with a PHASE ph(t) still to be chosen. Let Lip be a
Lipschitz constant of x, B > Lip + v + 1, tau > 0 small, eps = B tau. The window is x* - eps <= x_i <= x* + eps, with
first and last sites i0 and i1, and t runs over [t*, t*+tau]. By (2),

    r_i' = i p_i e_i + R_i,     R_i = p_i a_i - p_i^2/2 bounded,     p_i = r_i + a_i = r_i + k0 e_i + eta_i,

where |eta_i| <= eta(t), the maximum of |a_i - k0 e_i| over the window. By (a), since |e_i| <= v and k is continuous, the
integral of eta over [t*,t*+tau] is at most o_N(1) + o(tau).
Comparison. Let c > 0 be a lower bound of p (Fact 1), c < p_r/2, and

    Psi_-(u,w) = i max(w + k0 (u-w)^+ - eta, c)(u-w),      Psi_+(u,w) = i max(w + k0 (u-w)^+ + eta, c)(u-w).

Both do not decrease in u, for all u, w and all k0 >= 0. For r there is a constant C such that r_i' >=
Psi_-(r_{i-1},r_i) - C and r_i' <= Psi_+(r_{i-1},r_i) + C. If e_i = r_{i-1} - r_i >= 0 this follows from the formula for
p_i and p_i >= c. If e_i < 0, then i p_i e_i and Psi both equal i e_i times a bounded factor, and i |e_i| <= C by (6).
The barriers. Put H(t) = eps + drop + tau + eta(t), where drop > 0 is chosen below, and let A >= spd (1 + (1+C)/p_r), a
constant which does not depend on tau or N. Lower barrier: u_i = rho_i - drop - C (t - t*), with ph' = M (x* spd - A H).
Upper barrier: u_i = rho_i + drop + C (t - t*), with ph' = M (x* spd + A H). Write D = rho_{i-1} - rho_i >= 0 and q =
rho_i + k0 D >= p_r. By (T), J f' (i - ph) = q D/spd, so for the lower barrier

    u_i' = q D ph'/spd - C = M q D (x* - A H/spd) - C.

This is at most Psi_-(u_{i-1},u_i) - C if (i/M)(q - drop - C (t-t*) - eta) >= q (x* - A H/spd). As x* - eps <= i/M <= 1, it
suffices that A H q/spd >= eps q + drop + C tau + eta, which holds by the choice of A. For the upper barrier u_i' = M q D (x*
+ A H/spd) + C, and i/M <= x* + eps leads to the same condition. So the lower barrier is a subsolution of the comparison for
r and the upper one a supersolution. The large factor M stands in front of eta and also in the phase, so nothing is lost.
Data. Let om(h) be h plus the largest of |pi(t,x) - p_l| on the left of the front and |pi(t,x) - p_r| on the right, over
t* <= t <= t*+h and |x - x*| <= h. By continuity on each closed side, om(h) -> 0. Put drop = 3 om(eps). Take 0 < e0 < eps/2
and a number L with J f(-L) < drop/2 and J (1 - f(L)) < drop/2. Start the lower phase at ph(t*) = M (x* - e0) - L and the
upper one at M (x* + e0) + L.
Lower barrier. At the left edge, x(t) - x_{i0} >= eps - 1/M, so r_{i0} >= p_l - om(eps) - o(1) >= p_l - drop >= u_{i0} for
all t. At t = t*: for x_i <= x* - e0, r_i >= p_l - om(eps) - o(1) >= u_i. For x_i > x* - e0, (6) gives r_i >= r_{i1} - C/M
>= p_r - om(eps) - o(1) >= p_r - drop/2, while i - ph >= L, so u_i <= p_l - J f(L) - drop <= p_r - drop/2. Hence u <= r on
the window for large N.
Upper barrier. At the left edge r_{i0} <= p_l + drop/2. The upper phase does not decrease and starts at least L sites to the
right of the edge, so u_{i0} >= p_l - J f(-L) + drop >= p_l + drop/2. At t = t*: for x_i >= x* + e0, r_i <= p_r + om(eps) +
o(1) <= u_i. For x_i < x* + e0, (6) gives r_i <= r_{i0} + C/M <= p_l + drop/2 for large N, while i - ph <= -L, so u_i >=
p_l + drop/2. Hence r <= u on the window.
Conclusion. At time t* + tau the lower barrier gives r_i >= p_l - 2 drop - C tau for i <= ph - L. Let M -> oo along the
subsequence. The lower phase divided by M has a liminf at least

    z = x* - e0 + x* spd tau - A (eps + drop + tau) tau - o(tau),

where A int_{t*}^{t*+tau} eta(s) ds is absorbed into o(tau). Suppose x(t*+tau) < z. There are sites in the window between
x(t*+tau) and z, away from the front, where r_i tends to pi <= p_r + om(eps), and also r_i >= p_l - 2 drop - C tau. So J <=
om(eps) + 2 drop + C tau, false for small tau. Hence x(t*+tau) >= z. Now let e0 -> 0 and then tau -> 0: the liminf of
(x(t*+tau) - x*)/tau is at least x* spd. The upper barrier gives r_i <= p_r + 2 drop + C tau for i >= ph + L, and in the
same way x(t*+tau) <= x* + e0 + x* spd tau + A (eps + drop + tau) tau + o(tau) (the window check z_+ < x* + eps uses
drop = 3 om(eps) = o(1) so A drop tau = o(tau), and letting e0 -> 0 before tau -> 0), so the limsup is at most x* spd.
The order of limits is: M first, then e0, then tau.
So the right derivative of x at every interior t* is x* spd. Since x is Lipschitz, x' = x spd almost everywhere. The right
side is continuous in t (Lemma 4), so x is C^1 and the equation holds on all of I. QED

### 6.5 Births, mergers, uniqueness

Let y be admissible. A point c of C is MARKED at times t > 1/lambda(c). Then c is in D_t, so by Lemma 2 (d) c lies in a
gap of time t or above Y_t. By nesting a gap at t1 lies, at t2 > t1, in one gap or above Y_{t2}, and Y_t does not
increase. So two marked points which share a gap stay together, in a gap or above Y_t, and a mark above Y_t stays there.
Hence there is a finite set of EVENT TIMES, a list of candidates some of which may bring no visible change (the times
1/lambda(c); and, for marked points and pairs of them, the infima of the times at which a mark is above Y_t, or two marks
share a gap, which includes the case that this happens already when the mark is activated), outside of which the number of gaps and the marked points in each are locally constant. Every
gap contains a marked point (Lemma 2 (d)).

A BIRTH POINT at time te in (0,T) is a local maximum c of lambda with te lambda(c) = 1, c in A_te, c in no closed gap of
time te, and X(c,te) < 1. Such a c is in C and is not 0 or 1.

LEMMA 6 (events).
(a) After te, 0 < te < T. For t > te close, the gaps of time t correspond one to one to the gaps (yL0,yR0) of time te and the
birth points c of time te. Their ends tend to yL0, yR0, respectively to c, c, as t decreases to te, and their positions to
X(yL0,te), respectively X(c,te).
(b) Before te, 0 < te <= T. Let (yL,yR) be a gap of time te at position x. For t < te close, the gaps of time t which lie in
(yL,yR) are at least one; their positions tend to x, and the limits of their closures tile [yL,yR]. So fronts which meet
continue as one front with the outer labels, and no gap arises at te except from earlier ones.
(c) On a compact interval of times without events each gap (yL(t),yR(t)) has yL nonincreasing and yR nondecreasing, both
absolutely continuous; its position x(t) is in (0,1), nondecreasing and v-Lipschitz; and y(t,.) is continuous between the
fronts and extends continuously to them from each side.
At x = 1 only the exit is recorded, even if several positions arrive there at the same time: H_te(u) = 1 forces H_t(u) = 1
for t > te (Lemma 2 (c)), so no interior gap continues there.
Proof. (a) Let (yL0,yR0) be a gap of te, at x0 < 1. For u in it and t > te close, u is not in A_t (nesting) and H_t(u) <= x0
+ v (t-te) < 1 (Lemma 2 (c)); so (yL0,yR0) lies in a gap of t. Different gaps of te have different positions, so by (c) of
Lemma 2 they lie in different gaps. A birth point c is in D_t for t > te and H_t(c) <= X(c,te) + v (t-te) < 1, so it lies
in a gap of t. Now take any gap (yL(t),yR(t)) on an interval (te,te+w) free of events, and a marked point c in it. As t
decreases to te, yL(t) increases and yR(t) decreases, to limits yL+ <= c <= yR+. Each later end lies in A_t, hence in A_te
by nesting, and A_te is closed, so yL+ and yR+ are in A_te. Since H_t(yL(t)) = H_t(c) = H_t(yR(t)),
continuity of H gives H_te(yL+) = H_te(c) = H_te(yR+) =: x+. Here x+ > 0 since c > 0, and x+ < 1 since H_te(c) <= H_t(c) < 1.
Suppose yL+ < yR+. Then H_te is constant on [yL+,yR+], so (yL+,yR+) misses A_te: it is a gap of te, with position x+, and the gap
of t is the one which contains it.
Suppose yL+ = yR+. Then both equal c, which is in A_te, so te lambda(c) <= 1; and c was marked on (te,te+w), so te lambda(c) >=
1. X(c,te) = x+ < 1. If c lay in the closure of a gap (yL0,yR0) of te, the gap of t which contains c would meet (yL0,yR0),
hence contain it, and could not shrink to c. So c is a birth point.
Finally the gap of t which contains a birth point c cannot be of the first kind, since c is in no closed gap of te.
(b) Take t in an interval (te-w,te) free of events and the gaps (yL_j(t),yR_j(t)) of time t inside (yL,yR). Their positions
H_t(c_j), c_j a marked point, tend to H_te(c_j) = x. As t increases to te they increase; let [yL_j,yR_j] be the limits of
their closures, inside [yL,yR] with disjoint interiors. Suppose a nonempty open interval of (yL,yR) meets none of them, and
let J = (j1,j2) be a largest one. The ends yL, yR are living at time te, hence at t, so no gap of time t contains yL or yR, and yR <= Y_te <= Y_t. So a gap of
time t which meets (yL,yR) lies in (yL,yR) and is one of the above, inside its limit interval; every other gap of time t lies,
by nesting, in another gap of te or above Y_te. So J is contained in A_t for t < te close. Then t lambda <= 1 on J, hence te lambda <= 1, and X(.,te) is nondecreasing on [j1,j2].
Each end of J is yL, yR, or an end of a limit interval, and X(.,te) = x at all of these: X(yR_j,te) = lim X(yR_j(t),t) = x, and
the same for yL_j. So X(.,te) is constant on J and te lambda = 1 there, which G(T) excludes. Hence there is no such J; in
particular there is at least one incoming gap, and the limits tile [yL,yR].
(c) Monotonicity is nesting. At a time te inside, there is no birth point (1/lambda(c) = te is an event time), so (a) gives
continuity from the right; (b), with exactly one incoming gap, gives it from the left. The position is H_t(c), so Lemma 2 (c) applies. Absolute continuity of yL: where t lambda(yL(t)) < 1, yL(t) is the inverse of X(.,t) at x(t), locally
Lipschitz. On the set where t lambda(yL(t)) = 1, yL(t) is a zero of lambda' or lies on one of finitely many intervals on
which lambda has a C^1 inverse, yL(t) = lambda^{-1}(1/t). So yL maps sets of measure zero to sets of measure zero, and a
continuous monotone function which does so is absolutely continuous. The same for yR. Finally y(t,.) has no other jumps
(Lemma 2 (b)). Left of x(t) it is monotone with limit yL(t) there, which is continuous in t; with Lemma 2 (a) this gives
continuity up to the front. The same on the right. QED

LEMMA 7 (uniqueness). Two admissible fields y^A, y^B whose fronts solve (R) almost everywhere between their event times
are equal on [0,T].
Proof. Call them A and B. For small t > 0, t lambda < 1 everywhere, so X(.,t) is strictly increasing and both fields are
its inverse. Let te be the supremum of the times up to which A and B agree; then te > 0 and they agree at te. Suppose te <
T. By Lemma 6 (a) both have, just after te, one front for each gap of te and one for each birth point of te. Let (yL*,yR*)
with yL* = yR* = c for a birth point, and x* = X(yL*,te). The finitely many x* are different, since two living labels with
the same position bound a gap.

The labels beside a front. Here yL* and yR* are living, so lambda <= 1/te there. Take rho > 0 so small that on [yL*-rho,yL*]
either te lambda < 1 everywhere, or lambda(yL*) = 1/te and lambda is strictly monotone; in the second case it increases,
since the labels on that side are living. For t > te close, the set [yL*-rho,yL*] minus D_t is then an interval
[yL*-rho,al(t)], al(t) <= yL*, on which X(.,t) strictly increases. Let x_A(t) be the front of A. Take w > 0 small, with x* -
w a point of continuity of y(te,.). For x in [x*-w, x_A(t)) the label y^A(t,x) is at most its left label yL_A(t) <= yL*, is
at least yL*-rho (Lemma 2 (a) at x*-w), and is living, so not in D_t. So it is the root Y_l(t,x) of X = x in
[yL*-rho,al(t)]. On the right, in the same way, it is the root Y_r(t,x) in an interval [ga(t), yR*+rho], ga(t) >= yR*. The
same holds for B with x_B(t). The domain common to both roots,

    I(t) = [ max(X(yL*-rho,t), X(ga(t),t)),  min(X(al(t),t), X(yR*+rho,t)) ],

is an interval which contains x_A(t) and x_B(t), because each front is X of its own left label and of its own right
label. So both positions solve x' = x spd(t,x), where spd(t,x) = spd(P(t,Y_l), P(t,Y_r), k(t,Y_l,Y_r)) on I(t). Here Y_l < Y_r
have the same X, so P(t,Y_l) > P(t,Y_r).

Comparison. Y_l and Y_r increase with x, so both states and k do not increase with x, and by Lemma 4 nor does spd(t,x). So
where x_A > x_B,

    (x_A - x_B)' = (x_A - x_B) spd(t,x_A) + x_B (spd(t,x_A) - spd(t,x_B)) <= v (x_A - x_B),

and (x_A - x_B)^+ is Lipschitz and tends to 0 as t decreases to te. So it vanishes, and by symmetry x_A = x_B. Hence y^A =
y^B on [x*-w, x*+w] for t > te close.

Away from the x*. Choose w so small that these intervals are disjoint. Near x = 0: take h > 0 with lambda < 0 on [0,h].
For x <= h both labels are at most x (Lemma 2 (a)), where X(.,t) strictly increases, so they agree, for all t. Near x =
1: put yL* = Y_te and choose rho as above (A_te accumulates at Y_te from the left: if Y_te were isolated in A_te, it would
be the right end of a gap with position x = X(Y_te,te) = 1, contradicting Lemma 2 (b)), then a point of continuity x1 < 1 to
the right of all the intervals, with y(te,x1) > yL*-rho. For t > te close and x >= x1 both labels are at least yL*-rho, at most Y_t <= yL*, and living, so they are
the one root as above. (This covers fronts which have just left.) On the compact rest of [h,x1], y(te,.) is continuous and
the common label y* = y(te,x) has te lambda(y*) <= 1. If equality held, then, the labels near y* on both sides being living,
y* would be a local maximum of lambda, living, in no closed gap, with X(y*,te) = x < 1: a birth point, and x one of the
x*. So te lambda(y*) < 1, X(.,t) increases near y* for t near te, and by Lemma 2 (a) both labels are near y* for x' near
x. So they agree there. Finitely many such neighbourhoods give one time step for all x. So A and B agree for t > te close,
against the choice of te. QED

Births and mergers need not be matched in advance: the comparison starts again from any common time.

### 6.6 Proof of Theorem 1

Every subsequence of N has a further one as in Lemma 1, which gives an admissible field. Let [t1,t2] be free of events
and x(t) one of its fronts. About any time of the interval there are I and O, with O containing x(t), t in I, and no
other front. By Lemma 6 (c) the local setting of 6.3 holds: the labels are living, so X_y >= 0, and yL < yR. By Lemma 5,
x is C^1 and solves (R). So by Lemma 7 the field is the same for every subsequence, and the whole sequence converges,
uniformly in t. This gives (i) and (v). (ii) is Lemma 2 (b) and (d): each gap contains its own component of D_t, hence
its own maximum of lambda with t lambda > 1. (iii) is what was just shown, with Lemma 6 (c); through events the position
is H_t(c) for a marked point c in the gap. (iv): Lemma 6 (a), (b), nesting, and Lemma 2 (c) (a mark above Y_t stays
there).
(vi) Now pi does not depend on a subsequence, so Fact 10 holds along the whole sequence, with the same paths Phi_x. By
Lemma 1, for x' in a set L' of full measure one has Phi_x'(s) = X(y(t,x'),t-s). Let x be a point of continuity of y(t,.)
and f(s) = X(y(t,x),t-s). As x' -> x in L', y(t,x') -> y(t,x), so Phi_x' -> f uniformly. Fact 10 (f) gives the
convergence of the share for every K(0) with K(0)/N -> x. QED

Consequences. (a) For t > 0 and beta > 0, k = beta (1 + t g(yL)/2)(1 + t g(yR)/2) > beta, so beta >= 1/2 gives k > 1/2; use the identity of Lemma 4 with E > 0. (b) For k = 0, rho = p_l - J f satisfies spd (ln rho)'(xi) = -J (f(xi) - f(xi-1)) by (T), and integrating
over the line gives spd ln(p_r/p_l) = -J. (c) Lemma 4. (d) Section 2.5: the d-state system is solved by the two-state one
with the same beta = d1/d at time d2 t.
(f) Take phi in C^1 with compact support in (0,T) x (0,1) and t in a compact interval inside one free of events. Between two neighbouring
fronts, x = X(y,t) with y running from the right label al of the one to the left label be of the other, and the integral
of pi phi is that of P phi(t,X) X_y dy. (At the two ends of (0,1) take fixed labels where phi vanishes, on short time
intervals, as in 6.3.) Since P_t = -P^2/2, X_t = X P and X_y >= 0,

    d/dt int_al^be P phi X_y dy = int (pi phi_t + x pi^2 phi_x/2) dx + [ phi (x P^2/2 + P X_y y') ]  (y = al to be),

the middle integral over the same shares. A front is x_j = X(yL_j,t), so X_y yL_j' = x_j' - x_j p_l, and similarly X_y yR_j'
= x_j' - x_j p_r. Adding over the sheets, the two ends at x_j give phi(t,x_j) J (x_j' - x_j (p_l+p_r)/2). Integrate over
the compact intervals and let them exhaust the event-free ones: the speeds are bounded, there are finitely many fronts and
the integral of pi phi is continuous in t at event times, so no atom in time arises there. QED
(g) Each of the two fields is admissible (6.8 for y*). If y(t,.) has no front, it is continuous and strictly increasing
(Lemma 2 (a)) from 0 to Y_t, its image is A_t = [0,Y_t], and t lambda <= 1 there (Lemma 2 (d)); so X(.,t) is
nondecreasing on [0,Y_t], and strictly increasing since G(T) excludes constant intervals, with X(Y_t,t) = 1. The same for
y*, with Y*_t. If Y_t < Y*_t, then X(Y_t,t) < X(Y*_t,t) = 1, which is false; so the two ends agree and both fields are the
inverse of X(.,t). QED

### 6.7 One fold

PROOF OF THE COROLLARY. F implies G(T) for every T: the only zero of lambda' where lambda >= 0 is y0. Shape of X. Let z <
y0 with lambda(z) >= c >= 0. Then lambda >= c on [z,y0]: if lambda(u) < c for some u in (z,y0), take the last point w of
[z,u] with lambda >= c; there lambda(w) = c and lambda'(w) <= 0, against F. The same holds to the right of y0. So {lambda
>= 0} is an interval around y0, on which lambda increases strictly up to y0 and then decreases strictly. Also lambda(0) <
0. Hence for t > t0 the equation t lambda = 1 has exactly one root al in (0,y0) and at most one root ga in (y0,1], the
latter exactly when t lambda(1) <= 1, and dX/dy has the sign of 1 - t lambda. Both roots are C^1, al decreases, ga
increases, and d X(al(t),t)/dt = X P > 0, likewise for ga. If lambda(1) > 0, then ga reaches 1 at t = 1/lambda(1), where
X(1,t) > 1, so X(ga,t) passes 1 earlier; if lambda(1) <= 0, then X(ga,t) >= y0 (1 + t g(1)/2)^2 -> oo. So T1 is finite, and ga exists up to T1.
One front. The only point of C is y0, if any, so there is at most one front at a time, and no merger. By Lemma 6 the only
birth is at time t0: y0 is living then, there being no gap before, and X(y0,t0) = x0 < 1. So there is no front up to t0,
where pi = z since X(.,t) is increasing, and one front from t0 until it reaches 1, at a time T*. Its labels are living and
on the two sides of y0, so yL <= al and yR >= ga: the field consists of the outer branches, and the front is in the cusp.
Hence T* <= T1. This gives existence in (i), by Theorem 1 (iii) on [0,T] with any T.
Uniqueness in (i). Let x solve the equation in the cusp. The speed, put equal to p where both states are p, is continuous
on the closed cusp since p_r <= spd <= p_l, so x is C^1. At a
time in (t0,T*) with x = X(al,t) the nonpositive function x - X(al(t),t) would have derivative x (spd - p_l) < 0 at an
interior maximum: impossible. So x < X(al,t), and likewise x > X(ga,t). Then yL = y_-(t,x) < al has X_y yL' = x (spd - p_l) <
0, and yR = y_+(t,x) has yR' > 0. So the field with labels y_- left of x and y_+ right of it, continued by y_- after x has
reached 1, has decreasing living sets and is admissible on every [0,T]; its front solves (R). By Lemma 7 it is the
field of the game.
(ii), (iii). After T* there is no front and the living labels lie below al, so y = y_-. For t >= T1 the middle and right
parts of X(.,t) have values at least 1, so for x < 1 the only root is y_-, and pi = P(t,y_-) = z. The rest is Theorem 1
(i) and (vi). QED

(e) The planner. y0 is a prefix birth (2.3), so Facts 6 and 9 give a curve sigma from (t0,x0) with two minimisers. What
follows holds while sigma is interior. For
t0 < t < T1 a minimiser is an outer root: at a middle root the cost F has a local maximum in varrho, and at a fold
x = X(al,t) or X(ga,t) its derivative in varrho keeps one sign on both sides. So the two minimisers are y_- and y_+, with
sigma strictly inside the cusp. Let Dl(t,x) = F(y_+) - F(y_-). Since dF/dx = P and dF/dt = -x P^2/2 at every critical
point, Dl_x = p_r - p_l < 0 and Dl_t = x (p_l^2 - p_r^2)/2. So there is at most one such x for each t, exactly one while the curve is interior, and sigma' = sigma
(p_l+p_r)/2. Put w = ln x(t) - ln sigma(t), which tends to 0 as t -> t0, and suppose that k - 1/2 > 0 along sigma on
(t0,t') (it tends to beta m0^2 - 1/2 as t -> t0). Where w <= 0, the monotonicity of spd in x and then the identity of Lemma 4 give spd(t,x(t)) >= spd(t,sigma(t)) > (p_l+p_r)/2 at sigma. So w' > 0 wherever w <= 0. If w(t) < 0 somewhere, let tau0 be the
last earlier time with w >= 0, or t0; on (tau0,t] w increases from 0 at tau0, a contradiction. So w >= 0, and then w = 0 at an
interior time would have w' > 0, which is impossible at a minimum. Hence x > sigma. The other sign is the same with
inequalities reversed. For sigma(t) < x the difference Dl is negative, so the planner's minimiser is y_+. QED

### 6.8 Which shocks are followed

THE PLANNER'S FIELD. Let y*(t,x) be the largest minimiser at (t,x), with y*(0,x) = x. Under G(T) it is admissible
(6.1): X(y*,t) = x; it is nondecreasing and right continuous by order and closed graph; labels are
only lost, since by Fact 5 a minimiser y at (t2,x) is the only one at (t1,X(y,t1)), where X(y,t1) <= x (the bounded-density
property of x -> X(y*(t2,x),t1) follows from d/dt [X(y2,t) - X(y1,t)] <= v [X(y2,t) - X(y1,t)] using P(t,y2) <= P(t,y1)
<= v and order from Facts 4 and 5); and it is
continuous in t into L^1, since all but countably many x have one minimiser. Here z = P(t,y*). On a compact interval
without events let x(t) be a front, with labels yL < yR. Both are minimisers at (t,x(t)) (closed graph), so F(t,x,yL) =
F(t,x,yR). Differentiate, using Lemma 6 (c), dF/dy = 0 at a minimiser, dF/dx = P and dF/dt = -x P^2/2:

    p_l x' - x p_l^2/2 = p_r x' - x p_r^2/2,       so   x' = x (p_l+p_r)/2   almost everywhere.

PROOF OF THEOREM 2. Only if. By Theorem 1, p_N -> P(t,y), so P(t,y) = z. Since y = x (1 - t pi/2)^2, the game's field y
is y*. So on each front x' = x spd and x' = x (p_l+p_r)/2, hence spd = (p_l+p_r)/2 almost everywhere. In the identity of
Lemma 4, J > 0 and E > 0, so k = 1/2, and by continuity at every time between events. If. With k = 1/2, spd =
(p_l+p_r)/2. So the planner's field is admissible and its fronts solve (R). By Lemma 7 it is the field of the game. QED

PROOF OF THEOREM 3. If z has no jump, the condition of Theorem 2 is empty. Suppose z has a jump in (0,T) x (0,1). G(T)
holds, g being analytic. For beta = 0, k = 0 and Theorem 2 applies. Let beta > 0. By Fact 7 there is a prefix birth y0
with t0 < T; here y0 < 1, and y0 is a local maximum of lambda at a positive level (Fact 8 and the condition before t0).
The one hump condition only restricts the positive levels: between two points u < w at which lambda > 0, lambda is at
least min(lambda(u), lambda(w)). With analyticity, and g not constant since lambda(y0) > 0, this shows that there is only
one positive local maximum, y0, and that lambda is strictly monotone on either side of it within the region lambda > 0,
even if lambda' vanishes at isolated points. Negative local maxima are not restricted and play no part.

Look at the planner on all shares x > 0: the minimum of F(t,x,y) over 0 <= y <= x. Inside (0,1) nothing changes. Fact 4
(order, closed graph, t lambda <= 1, minimisers in (0,x)) and Fact 5 hold as before, since their proofs use only g > 0.
We continue the jump born at y0. Take t1 > t0 close to t0 and x1 = sigma(t1), sigma the curve of Fact 9, and put varrho_0
= y0^{1/2}. For t >= t1 let S(t) be the supremum of the zeta > 0 at which all minimisers have varrho < varrho_0. It is
finite, since chi(t,varrho) is bounded for varrho <= varrho_0, and by order and closed graph varrho_0 lies between the
extreme minimisers varrho_- , varrho_+ at (t,S(t)); there is only one such zeta. As in the companion's proof of its Lemma
7: by Fact 5 the minimiser varrho_- at (t+h, S(t+h)) is the only one at (t, chi(t,varrho_-)), so chi(t,varrho_-) <= S(t),
and similarly chi(t,varrho_+) at (t+h, S(t+h)) is at least S(t). Since chi is affine in t, S is locally Lipschitz with t S'
in [S - varrho_+, S - varrho_-]. So 0 <= S' <= S/t, because 0 < varrho < zeta at minimisers, and S cannot escape in finite
time. Neither monotonicity of g beyond 1 nor a positive lower bound of g there is needed. Put sigma = S^2; S(t1) =
x1^{1/2} by the uniqueness of S.

For t >= t1, t lambda(y0) > 1, so y0 is not a minimiser, and there are minimisers y_- < y0 < y_+ at (t,sigma(t)). Since
{t lambda > 1} is an interval, there are no more than these two. At a minimiser t lambda(y) < 1: if t lambda(y) = 1, then
y is not y0, so by the one hump condition and t lambda(y0) > 1 (so y is neither a local maximum nor a local minimum of
lambda), 1 - t lambda changes sign at y, X(.,t) - x does not, and y is no minimum of the cost. Hence by the
implicit function theorem the two labels depend analytically on (t,x), and the curve on which their costs are equal is
analytic, since the x-derivative of the difference of the costs, P(t,y_+) - P(t,y_-), is not 0 (equal X and y_- < y_+
give g(y_-) > g(y_+)). t1 being arbitrary, k(t) is analytic on (t0,oo). Now y_- < y0 < 1, so g(y_-) >= g(y0) > 0, and 1 +
t g(y_+)/2 >= 1. Therefore

    k(t) >= beta (1 + t g(y0)/2) -> oo.

So k is not identically 1/2 on any interval: there are times t in (t0,T), arbitrarily close to t0, which are not event
times, at which sigma(t) < 1 and k(t) is not 1/2. Theorem 2. QED

The costs A and B and e^{-4y} of section 7 qualify: they are analytic and positive on a neighbourhood of [0,oo), and
lambda is a concave quadratic for A, has one critical point for e^{-4y}, and for B is increasing and then decreasing on
the whole half line by the formula for lambda' in section 7.

PROOF OF THEOREM 4. Put c = (2 beta)^{1/2}, which lies in (0,1). Fix t0 > 0 and varrho0 = q c, with q < 1 close to 1.
For l in (0,1/c) define g by

    y(l) = varrho0^2 ((1 + l^2)/2)^2 e^{-c (l + 1/l - 2)},        g(y(l)) = (4/t0) (1/c - l) / (1 + l^2).

(1) The cost. d ln y/dl = D = (c + l^3 (4 - c l)) / (l^2 (1 + l^2)) > 0 and -d ln g/dl = Nl = c/(1 - c l) + 2 l/(1 +
l^2) > 0, so y increases and g decreases. As l -> 0, y -> 0 and g -> 4/(c t0). At l = 1/c, g = 0 and y^{1/2} = q f(c)
with f(c) = ((1+c^2)/(2c)) e^{-(1-c)^2/2}. Here (ln f)'(c) = -(1-c)^2 (1+c+c^2)/(c (1+c^2)) < 0 and f(1) = 1, so f(c) >
1. So q can be chosen with y(1/c) > 1, and then g > 0 on [0,1].
(2) One fold. lambda = g (Nl/D - 1/2), which works out to

    lambda = (2/t0) (-c l^3 + 3 l^2 + c l - 1) / (-c l^4 + 4 l^3 + c),

and the numerator of its derivative in l is (1 - l^2)(c^2 l^4 - 6 c l^3 + (12 - 2 c^2) l^2 + 6 c l + c^2). The second
factor is l^2 ((cl)^2 - 6 cl + 12 - 2 c^2) + 6 c l + c^2 > 0. So lambda increases up to l = 1 and then decreases: one
maximum, nondegenerate, of value 1/t0, at y0 = varrho0^2. Here t0 g(y0)/2 = (1-c)/c, so x0 = X(y0,t0) = varrho0^2/c^2 =
q^2 < 1.
(3) The cut near 0. There l is about c/ln(1/y), and g is continuous but not C^1, so it must be altered. Take del > 0
small (below every label used in (4)), a smooth chi1 with values in [0,1] which is 0 near 0 and 1 near del and beyond,
and replace g on [0,del] by g(del) + the integral from y to del of chi1 (-g'). The new cost, still called g, is in
C^oo[0,1], positive and nonincreasing, and on [0,del] one has -y g'/g <= (Nl/D) (old g)/g(del), which is small, so lambda
< 0 there. So it has one positive hump, the one of (2) (the cut may change the negative part of lambda), and satisfies
G(T) for every T, and the planner's potential G changes by a constant above del.
(4) The jump. The formulas continue beyond x = 1, where neither the game nor the altered cost on [0,1] has a meaning, so
they are used only up to the first time at which the share reaches 1. For Q in (0, ln(1/c)) put t = t0 cosh Q, varrho1 =
y(e^{-Q})^{1/2}, varrho2 = y(e^{Q})^{1/2} and zeta = (varrho0/c) cosh Q e^{-c (cosh Q - 1)}. The formulas give varrho1 =
zeta c e^{-Q}, varrho2 = zeta c e^{Q}, g(varrho1^2) = 2 (e^{Q}/c - 1)/t and g(varrho2^2) = 2 (e^{-Q}/c - 1)/t. Hence
varrho_i (1 + t g(varrho_i^2)/2) = zeta for both: both labels reach the share x = zeta^2. zeta increases with Q, since
cosh Q < 1/c, and zeta > varrho2, where varrho2^2 tends to y(1/c) > 1. So there is a first Q* at which zeta = 1, and for
Q < Q* one has varrho1 < varrho2 < zeta <= 1. From now on Q < Q*.
Both are strict local minima of the planner's cost in varrho = y^{1/2}, whose derivative is (4/t)(chi(t,varrho) - zeta).
Indeed put varrho(Q) = y(e^Q)^{1/2}, which increases, so that varrho2 = varrho(Q), varrho1 = varrho(-Q), and
chi(t,varrho(Q)) = zeta with t, zeta even in Q. Differentiating along Q gives (d chi/d varrho) varrho'(Q) = zeta c sinh^2
Q/cosh Q > 0 for Q != 0, at either of the two.
Their costs are equal: the derivative along Q, with t and zeta both varying, of the cost at varrho2 minus the cost at
varrho1 is -(2 (varrho2-varrho1)/t) (2 zeta' - (t'/t)(2 zeta - varrho1 - varrho2)), and zeta' = zeta (tanh Q - c sinh Q) =
(t'/t)(zeta - (varrho1+varrho2)/2). At Q = 0 they coincide.
Since there is one positive hump, chi(t,.) has one decreasing stretch, so the cost has no other local minimum than these
two, with at most a maximum between them; and neither end of the interval 0 <= varrho <= zeta competes (the derivative is
negative at 0 and positive at zeta). So varrho1, varrho2 give the two minimisers at (t,zeta^2): z jumps there. The jump
starts at x0 = q^2 at time t0 and reaches x = 1 at the finite time t0 cosh Q*. The labels varrho1^2 used up to then are
bounded below, which fixes del in (3).
(5) On this jump k = beta (zeta/varrho1)(zeta/varrho2) = beta/c^2 = 1/2. The planner's field is admissible, has one fold,
and labels are only lost, so there is no later second shock. Theorem 2. QED

PROOF OF THEOREM 5. (a) Case (i): by Fact 8 the fibre is {c}, since on a fibre with more than one point lambda is
constant on an interval containing c, against lambda''(c) < 0. So by closed graph every minimiser at a point (t,x) near
(t0,x0) is near c, and Fact 9 gives the curve. Case (ii): since c is living, H_{t0}(c) = x0 (Lemma 2). Two minimisers at
(t0,x0) would make x0 the position of a gap of y*(t0,.), and then H_{t0}(u) = x0 exactly for u in the closed gap, which
would contain c. So the minimiser at (t0,x0) is c alone, and again every minimiser at a nearby (t,x) is near c. By Lemma
6 (a) there is for t > t0 close a front of y* born from c, whose two labels tend to c and whose position tends to x0; they
are minimisers there.
In both cases: lambda is strictly concave near c, so for t > t0 close the labels near c with t lambda > 1 form an interval
around c, on which X(.,t) decreases, and X(.,t) increases to its left and right. A minimiser cannot lie inside that
interval, nor at an end of it (there chi - zeta keeps one sign on both sides). So near (t0,x0) there are at most two
minimisers, on the outer branches, with t lambda < 1; the difference of their costs has x-derivative P(t,y_+) - P(t,y_-)
< 0, so for each t it vanishes at one x at most. So the jump born is one, with exactly two minimisers on it, and by the
implicit function theorem it is a C^1 curve sigma with C^1 labels y_- < y_+, both tending to c, and sigma' = sigma
(p_l+p_r)/2.
(b) Put varrho_1 = y_-^{1/2}, varrho_2 = y_+^{1/2}, zeta = sigma^{1/2}. Then chi(t,varrho) = varrho + t w(varrho)/2, and
w'(varrho) = -2 lambda(varrho^2). Hence w'(varrho0) = -2/t0, w''(varrho0) = 0 and w3 = -8 c lambda''(c) > 0. The costs at
varrho_1 and varrho_2 are equal, so the integral of chi - zeta over (varrho_1,varrho_2) is 0; with chi(t,varrho_1) =
chi(t,varrho_2) = zeta this says that the integral of w equals (varrho_2-varrho_1)(w(varrho_1)+w(varrho_2))/2, that is,
that the integral of w''(varrho)(varrho-varrho_1)(varrho_2-varrho) is 0. Put varrho_1 = varrho0 + Mid - eta, varrho_2 =
varrho0 + Mid + eta. Since w''(varrho) = w3 (varrho-varrho0) + (w4/2)(varrho-varrho0)^2 + o((varrho-varrho0)^2), the
weighted average is

    w3 Mid + (w4/2)(Mid^2 + eta^2/5) = o((|Mid| + eta)^2).
Since w3 > 0 this first gives Mid = o(eta), and substituting back yields Mid = - w4 eta^2/(10 w3) + o(eta^2).

Next, chi(t,varrho_2) = chi(t,varrho_1) says (w(varrho_2)-w(varrho_1))/(varrho_2-varrho_1) = -2/t. Expanding w' about
varrho0 and averaging, the left side is w'(varrho0) + w3 eta^2/6 + o(eta^2), and the right side is -2/t0 + 2 (t-t0)/t0^2 +
O((t-t0)^2). So eta^2 = 12 (t-t0)/(t0^2 w3) + o(t-t0). Since sigma' = sigma (p_l+p_r)/2 and p_l, p_r tend to g(c)/m0, 2
d ln zeta/dt = d ln sigma/dt -> g(c)/m0. Finally 1 + t g(y_i)/2 = zeta/varrho_i, so ln(m1 m2) = 2 ln zeta - ln varrho_1 -
ln varrho_2, and ln varrho_1 + ln varrho_2 = 2 ln varrho0 + 2 Mid/varrho0 - eta^2/varrho0^2 + o(t-t0). Inserting Mid and
eta^2 gives the limit of the increment quotient of ln(m1 m2) at t0, which is R0; m_i -> m0, so k -> beta m0^2 and k'(t0+)
= beta m0^2 R0.
(c) Take the further subsequence of Lemma 1. On U, pi = z almost everywhere. Since y = x (1 - t pi/2)^2 for the game's
field and y* = x (1 - t z/2)^2 for the planner's, the two fields agree almost everywhere on U. Both are continuous in t as
maps into L^1 in x (applied locally around (t1,sigma(t1)), where sigma is the unique jump, so it holds without global
G(T)), so about each point (t1,sigma(t1)), t0 < t1 < t0+d (d small), they agree at every time near t1 and almost every x
near sigma(t1), hence everywhere there as right continuous functions. So the hypotheses of the local
setting of 6.3 hold near this point: sigma is Lipschitz and nondecreasing, the labels are the two outer branches, on which
X_y >= 0, and the one-sided labels y_-, y_+ are C^1. By Lemma 5, sigma' = sigma spd(p_l,p_r,k). Comparing with sigma' =
sigma (p_l+p_r)/2 and using the identity of Lemma 4, with J > 0 and E > 0, gives k = 1/2 at t1. Hence k = 1/2 on (t0,t0+d).
So its limit beta m0^2 is 1/2, and its right derivative beta m0^2 R0 = R0/2 is 0. No assumption G(T) is used in case (i).
QED

The statements under WHAT FOLLOWS: by Theorem 2 it is enough that k is not 1/2 at some time between events. At a birth
point of the planner's field the labels of the new front tend to c (Lemma 6 (a)), so k tends to beta m0^2; if that is 1/2,
the hypotheses of Theorem 5 (ii) hold, and if R0 is not 0, k leaves 1/2 at once. For beta = 0 and beta >= 1/2, k is never
1/2 on a jump.

## 7. Examples and numerics

g(y) = e^{-4y}: lambda = e^{-4y}(4y - 1/2), one critical point, its maximum, at y0 = 3/8, lambda(y0) = e^{-3/2}. So there
is one birth, at t0 = e^{3/2} = 4.4817, x0 = 27/32 = 0.84375, with g(y0) = e^{-3/2} and m0 = 3/2, and beta m0^2 = 1/2 at
beta = 2/9. By Theorem 3, for this g and every beta >= 0, 2/9 included, p_N -> z on (0,T) x (0,1) if and only if T <=
e^{3/2}. For the d-state game with d2 target states the threshold in real time is e^{3/2}/d2. By Theorem 1, for every beta
>= 0 and every horizon the whole sequence converges. Here the time T1 of section 3 is below 6.5, so from t = 6.5 on the
limit is z again.

Assumption F holds for this g and for two more costs. lambda' = e^{-4y}(6 - 16y) here. For cost A, g = 2.6 (1-y)^2 +
0.08, lambda = -6.5 y^2 + 7.8 y - 1.34, a concave quadratic: y0 = 0.6 and x0 = 0.9345. For cost B, g = 0.2 + 2/(1 +
exp((y - 0.25)/0.05)), put w = 1/(1 + exp(20 (y - 0.25))). Then lambda' = 40 w (1-w) (1.5 - 20 y tanh(10 (y - 0.25))). The
last factor is positive up to y = 0.25 and then decreases strictly, with its zero y0 between 0.277 and 0.279. There lambda
>= lambda(0.25) = 1.9 and g <= 1.2, so x0 < 0.49.

NUMERICS for one fold. Position of the lattice front (where p crosses the mean of the two branch values) minus x(t) of
(R), and minus the planner's front at M = 16000. Cost A at t = 1.14, cost B at t = 1.0.

    cost  beta    M=1000     M=4000     M=16000    minus planner
    A     0      -1.4e-4    -2.7e-5    -8.2e-6     -4.5e-3
    A     0.25    1.2e-3     2.9e-4     7.3e-5     -5.4e-4
    A     0.5     2.7e-3     6.9e-4     1.7e-4      2.7e-3
    A     1       not kept   1.6e-3     4.0e-4      7.3e-3
    B     0.25    5.0e-4     1.25e-4    3.0e-5     -8.1e-4
    B     0.5     1.5e-3     3.7e-4     9.4e-5      1.6e-2
    B     1       4.0e-3     1.0e-3     2.6e-4      3.9e-2

At M = 16000 the gap to the planner is in every row at least seven times the gap to the rule. For cost B, beta = 1, the
maximum of |a_i - k e_i| within 0.03 of the front is 1.1e-3, 2.8e-4, 7.0e-5 at these three M (compare Lemma 5 (a)). An AI
referee of an earlier version reproduced the front of (R) and a gap of order 1/M with independent code, for beta = 0.5 and
1 in another case.

NUMERICS for two births and a merger. g = 0.15 + 1/(1 + e^{(y-0.07)/0.01}) + 0.7/(1 + e^{(y-0.17)/0.02}). lambda has two
local maxima: a birth at t = 0.779 (label 0.177, the right front) and at t = 0.850 (label 0.074, the left front). Rule
(R) was integrated (midpoint rule, step 0.001; wave speed by shooting on (T), the arithmetic mean when J/p_l < 0.012) and
compared with system (1) (Runge-Kutta, step 1/(M g(0))). "L1" is (1/M) sum over i < M of |p_i - pi(t,x_i)|; "gap" is
lattice front minus rule front, the larger one when there are two. For beta = 0.1 and 1.5 the merger times and the
positions at t = 3 agree within 0.000002 with an independent computation by an AI referee.

    beta   t     fronts of (R)                  L1: M=1000   4000     16000      gap: M=1000   4000     16000
    0.5    1.2   two, x = 0.226, 0.283              2.7e-3   7.3e-4   1.8e-4          3.3e-3   9.6e-4   2.3e-4
    0.5    3.0   merged at t = 1.963195, x = 0.572    1.1e-3   2.5e-4   5.2e-5          2.4e-3   5.2e-4   1.3e-4
    1.5    3.0   merged at t = 2.10727,  x = 0.636    5.9e-3   1.3e-3   3.2e-4          1.6e-2   3.5e-3   8.7e-4
    0.1    3.0   merged at t = 1.872685, x = 0.503    5.0e-4   1.2e-4   3.1e-5          3.9e-4   9.7e-5   2.4e-5

Errors and gaps fall roughly like 1/M. No e_i < 0 occurred, also for beta = 1.5, so these runs do not test the estimate
(6).

## 8. What is still open

WHICH SHOCKS ARE FOLLOWED, in the cases section 4 leaves: g analytic on [0,1] with no positive analytic continuation to
[0,oo) (the example of Theorem 4 is analytic on (0,1] before it is altered, and fails only at 0; the proof of Theorem 3
uses large times, when the jump has left (0,1), so it needs the continuation); analytic g with several folds, where after
a merger the continuation of one jump is not available, so that an exception would need beta m0^2 = 1/2 and R0 = 0 at
every nondegenerate birth; and g outside G(T).

COSTS OUTSIDE G(T). If lambda is constant on an interval at a level of at least 1/(2T), a whole interval of labels can
reach one point at one time, and a front may appear with a positive jump. With infinitely many oscillations there,
infinitely many events may accumulate. For such g, and for g which is only C^1, we conjecture (CONJECTURE) that the whole
sequence still converges and that fronts obey (R), in a sense which has a meaning at accumulated events. beta < 0 is not
treated here.

THE LAYER (CONJECTURE). Theorem 1 locates a front up to o(M) sites. It does not describe the transition. We conjecture
that between events the wave of (T) is unique up to a shift and that near each front r_i(t) = p_l - J f(i - theta_N(t)) +
o(1) for some shift theta_N(t). One fact supports this (PROVED). The frozen system for both fields is W_i' = p_i (W_{i-1} -
W_i), U_i' = p_i (U_{i-1} - U_i), p_i = W_i - U_{i-1}, with U_i = V_{i+1}. Let it have a travelling wave W_i = w(i - c t),
U_i = u(i - c t), with C^1 profiles, c > 0, p > 0, end states (U_l,W_l), (U_r,W_r), and J = p_l - p_r > 0. Then, with k =
(U_r - U_l)/J, both fields are affine images of one profile: U = U_l + k J f and W = W_l + (k-1) J f, where f goes from 0
to 1, is nondecreasing and solves (T).
Proof. w and u solve c h'(xi) = p(xi)(h(xi) - h(xi-1)). Since (k-1) J and k J are not both zero, one of the two fields has
different end values; let f be its normalisation from 0 to 1, and subtract from the other the affine function of f which
agrees with it at both ends. The difference h solves the same equation and tends to 0 at both ends. At a positive maximum
h' = 0, so h takes the same value one unit to the left, and so on to -oo: impossible. The same at a negative minimum. So
both are affine in f, and p = p_l - J ((1-k) f + k f(.-1)), which gives (T) with S = c/p_l. Monotonicity: f >= 0, since
at the leftmost point of a negative minimum f' = 0 would give the same value one unit to the left. Now let f(xi1) = L > 0
with f < L before xi1. There f(xi1) > f(xi1-1), so f'(xi1) > 0, and f keeps increasing: at a first point xi2 > xi1 with
f'(xi2) = 0, f would be strictly larger than at every earlier point, in particular than at xi2 - 1, so f'(xi2) > 0. Since this holds for every L in (0,1), xi1(L) = inf {xi : f(xi) >= L} lies to the left of any point where f > 0 once L is
chosen small enough. Either f = 0 on (-oo, a] and strictly increasing on (a, oo), or f > 0 everywhere so xi1(L) -> -oo as
L -> 0+; in either case f is nondecreasing. QED
Classification of all entire solutions of the frozen system is not attempted.

RATES (CONJECTURE). Define the lattice front as the share where p crosses the mean of p_l and p_r. Away from births,
mergers and exits its distance from x_j(t) is of order 1/M. The numbers above suggest this; Theorem 1 gives no rate.

## 9. What is not claimed

Convergence means p_N -> z, or pi, in L^1(0,1) for value differences, and in probability, uniformly in elapsed time, for
shares. The smoothness is C^2 in Theorem 1, which also assumes G(T), and C^4 in Theorem 5.

- g not positive or not monotone: not treated here (the companion shows that with a sign change the finite games can fail
  to follow the planner, and that they can follow it through a jump under a symmetry).
- beta < 0; splits which depend on the share other than through a multiple of g: not treated.
- For g in C^1 only, no selection after shocks is claimed.
- Paths and values exactly at a front: nothing is claimed, and no statement conditions on an initial share which lies on a
  front.
- Costs outside G(T), rates, the transition layer, explicit N (section 8).
- Potentials of several variables, running costs, noise, other costs of switching, diffusions, open-loop equilibria.
- Priority: nothing beyond the sentence on novelty in section 1, which rests on a limited search.
