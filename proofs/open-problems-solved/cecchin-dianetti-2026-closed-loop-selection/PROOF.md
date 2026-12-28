# Closed-loop N-player equilibria need not select the minimiser of the potential

Written by AI agents. No human referee has examined it. Lean (Main.lean) checks Theorem 1 as one statement (pair_of_games_full) for alpha = 2, T = 1, one smooth g and every n0 in (.32, .60), with deterministic initial states of share near n0 and convergence of the share in probability at each time, and Theorem 2 below. A value there is the solution of the backward equation and a law is the solution of the forward equation; neither is shown to equal an expectation over a Markov chain. The general data of Theorem 1, i.i.d. initial states and uniform convergence in time are proved below on paper only.

## 1. Setting

Two states 0 and 1, horizon [0,T], N >= 2 players. Player i chooses a feedback a_i(t,x) >= 0, bounded and measurable, x in {0,1}^N, flips its state at rate a_i and pays E[ int_0^T a_i^2/2 dt + G(X_i(T), n_i(T)) ], where n_i is the share of the other N-1 players in state 1. A Markov perfect equilibrium is a profile of feedbacks that is a Nash equilibrium from every initial time and state. Uniqueness is claimed among these only; from one fixed initial state there are other Nash equilibria that are not perfect. Below eta is a flip rate added to every a_i; all statements of this file have eta = 0.

The mean field game depends on G only through g(n) = G(1,n) - G(0,n). With Phi' = g it is a potential game, with the control problem

    minimise  int_0^T [n a1^2 + (1-n) a0^2]/2 dt + Phi(n(T)),    n' = (1-n) a0 - n a1,  n(0) = n0.

Notation used throughout: k = number of other players in state 1, n_k = k/(N-1), V_k and W_k = values of a player in state 0 and 1, Z_k = W_k - V_k, tau = T - t the time to go, ' = d/dtau (except where a time t is named), D_k = V_k - V_{k-1}, E_k = W_k - W_{k-1}, F_k = Z_{k-1} - Z_k = D_k - E_k, H_k = Z_k + D_k.

Nash system. Let u_i(t,x) be the cost of player i under a profile; it solves a linear backward equation for almost every t. If the profile is perfect, u_i is, for every (t,x), the least cost of player i against the feedbacks of the others. That value function is the solution of the dynamic programming equation, in which the minimum over a_i >= 0 is attained only at (u_i(x) - u_i(x with x_i flipped))_+. So the u_i solve a system of N 2^N ordinary differential equations with locally Lipschitz right side, and a_i equals that best response for almost every t. A bounded solution of the system is unique, so perfect equilibria are unique up to null sets of times. Hence a solution that depends on (i, x) only through (x_i, k) gives the unique Markov perfect equilibrium. In that form, with j the number of other players in state 1 that a player sees, a state-0 player moves at rate eta + (-Z_j)_+ and a state-1 player at rate eta + (Z_j)_+. If eta = 0 and all Z_k >= 0, state-1 players move at rate Z_j, state-0 players never use their control, and the system is

    V_k' = -k Z_{k-1} D_k,      W_k' = -Z_k^2/2 - k Z_k E_k,      V_k(0) = G(0,n_k),  W_k(0) = G(1,n_k).     (T)

It can be solved for k = 0, 1, 2, ... in turn. From (T) and E = D - F,

    Z_k' = -Z_k^2/2 + k F_k H_k,
    F_k' = -F_k [ (Z_{k-1}+Z_k)/2 + k H_k ] + (k-1) H_{k-1} F_{k-1}.                                        (I)

## 2. A short example, and two games with the same potential

Let alpha > 0, T > 0, c = alpha T/2, 0 < theta0 < theta1 < min{1, theta0 (1+c)}, and phi : [0,1] -> [0,1] nondecreasing (it may be smooth), 0 on [0,theta0], 1 on [theta1,1]. Let g = alpha (1 - phi). Take eta = 0 and two games:

    game A:  G(0,n) = 0,               G(1,n) = g(n);
    game B:  G(0,n) = alpha phi(n),    G(1,n) = alpha.

Both have G(1,.) - G(0,.) = g, so they have the same mean field game and the same potential problem.

Theorem 1. Let n0 be in (theta1, min{1, theta0 (1+c)}), let the initial states have share tending to n0, or be i.i.d. Bernoulli(n0), and put m(t) = n0 [ (1 + alpha (T-t)/2)/(1+c) ]^2.
1. m is a mean field equilibrium of both games and the unique minimiser of the potential problem. So the constant path is not a minimiser.
2. Game A: in the unique Markov perfect equilibrium, for every N, nobody ever moves from any state with at least 1 + theta1 (N-1) players in state 1. So the share stays near n0.
3. Game B: in the unique Markov perfect equilibrium the share converges uniformly in probability to m.

So two games with the same mean field game and the same potential have different N-player limits: game B ends at the minimiser and game A does not.

Proof of 1. Let y(tau) = alpha/(1 + alpha tau/2). Since m(T) = n0/(1+c)^2 < theta0, g(m(T)) = alpha = y(0); state-1 players moving at rate y(T-t) and state-0 players not moving solve the mean field game, with path m. For the problem with terminal cost alpha n put u(t,n) = y(T-t) n. Since y' = -y^2/2 in tau = T - t, every admissible control satisfies

    du/dt + [n a1^2 + (1-n) a0^2]/2 = (1-n) (a0^2/2 + y a0) + n (a1 - y)^2/2 >= 0,

so its cost is at least u(0,n0) = n0 y(T) = alpha n0/(1+c), with equality only for a0 = 0 and a1 = y, that is for the path m. Now Phi(n) = int_0^n g is at most alpha n, with equality for n <= theta0. So m costs alpha n0/(1+c) in the potential problem; a path ending below theta0 costs what it costs with terminal cost alpha n, which is more unless it is m; and a path ending at or above theta0 costs at least alpha theta0 > alpha n0/(1+c). (The constant path ends at n0 > theta0.)

Proof of 2. In game A, V = 0 solves its equation and W_k' = -W_k^2/2 - k W_k (W_k - W_{k-1}), W_k(0) = g(n_k) >= 0. So Z = W >= 0, and (T) solves the full system. For n_k >= theta1 we have W_k(0) = 0, hence W_k = 0 for all tau. A state-1 player who sees n_k >= theta1 therefore has rate 0, and a state-0 player never moves since Z >= 0.

Proof of 3.

Lemma 1. In game B, for all k and tau: V_0 = 0 and Z_0 = y; D_k >= 0 and 0 <= V_k <= alpha; 0 <= Z_k <= y with Z nonincreasing in k; and Z_k/y + V_k/alpha >= 1.

Proof. Solve (T) with Z_{k-1}, Z_k replaced by their positive parts, by induction on k; k = 0 is immediate. First, D_k' = -k (Z_{k-1})_+ D_k + (k-1) Z_{k-2} D_{k-1} with D_k(0) >= 0, so D_k >= 0, and V_k relaxes towards V_{k-1}. Second, Z_k' = -(Z_k)_+^2/2 - k (Z_k)_+ E_k + k Z_{k-1} D_k is nonnegative where Z_k <= 0, and Z_k(0) = alpha (1 - phi(n_k)) >= 0. So Z_k >= 0 and the positive parts can be dropped. Third, F_k(0) = alpha (phi(n_k) - phi(n_{k-1})) >= 0, and (I), where now H >= 0, gives F_k >= 0; so Z_k <= Z_0 = y. Fourth, put z = Z/y, v = V/alpha, d_k = v_k - v_{k-1}, f_k = z_{k-1} - z_k, h_k = z_k + v_k - 1. Then h_k(0) = 0 and, using y' = -y^2/2,

    h_k' = y z_k (1 - z_k)/2 + k [ f_k (y z_k + alpha d_k) - y z_{k-1} d_k ]
         = y z_k (1 - z_k)/2 + k y z_k (f_k - d_k) + k f_k d_k (alpha - y).

Since f_k - d_k = h_{k-1} - h_k, 0 <= z_k <= 1, y <= alpha and h_{k-1} >= 0 (induction, h_0 = 0), we get h_k' >= -k y z_k h_k. QED

By Lemma 1, (T) solves the full system. Now let kappa = floor(theta0 (N-1)) + 1, so that V_k(0) = 0 for k < kappa, use the clock s = int_0^tau y = 2 ln(1 + alpha tau/2), and let

    d omega_k/ds = k omega_{k-1} (omega_{k-1} - omega_k),     omega_k(0) = 1 if k < kappa, else 0.

By induction 0 <= omega_k <= omega_{k-1} <= 1.

Lemma 2. Z_k >= y omega_k.

Proof. Let w_k = 1 - v_k. From (T), dw_k/ds = k z_{k-1} (w_{k-1} - w_k). By Lemma 1, z_{k-1} >= w_{k-1} >= 0 and w_{k-1} - w_k = d_k >= 0, so dw_k/ds >= k w_{k-1} (w_{k-1} - w_k). Initially w_k >= omega_k. Induction on k: let a = w_{k-1} >= b = omega_{k-1} and e = w_k - omega_k. Then de/ds >= k [a(a - w_k) - b(b - omega_k)] = k [(a-b)(a+b-w_k) - b e] >= -k b e since w_k <= a. So e >= 0, and z_k >= w_k >= omega_k. QED

Lemma 3. For S > 0 and delta > 0, omega_k(s) -> 1 as kappa -> infinity, uniformly over s in [0,S] and k <= (1-delta) kappa e^{s/2}.

Proof. omega_k(s) = P(J(s) > k), where J is the pure birth process started at kappa with rate j r(j) from j, r(j) = omega_{j-1} = P(J' >= j), J' an independent copy. J is dominated by a Yule process. Let h(j) = sum_{i<j} 1/i and X = h(J). Then dE X/ds = E r(J) = P(J' >= J) >= 1/2. The generator applied to h^2 gives d Var X/ds = E[r(J)/J] + 2 Cov(X, r(J)) <= 1/kappa, because r is nonincreasing and X increasing in J. So Var X <= s/kappa, and by Chebyshev h(J(s)) >= h(kappa) + s/2 - o(1) with probability tending to 1. Hence J(s) >= (1-delta) kappa e^{s/2}. Uniformity in s follows since omega_k increases in s. QED

Conclusion. By Lemmas 2 and 3, for N large, Z_k(tau) >= (1-delta) y(tau) for all tau in [0,T] and k <= b(tau) = (1-delta) theta0 (N-1)(1 + alpha tau/2). The number M of players in state 1 only decreases, and each of them moves at rate Z_{M-1}(T-t) <= y(T-t). Since n0 < theta0 (1+c),

    m(t) <= n0 (1 + alpha (T-t)/2)/(1+c) < theta0 (1 + alpha (T-t)/2)

with a uniform relative margin. So while M - 1 <= b(T-t), M lies between pure death processes with rates (1-delta) y(T-t) and y(T-t) per player. By the law of large numbers these stay near N m(t), up to an error vanishing with delta, so M - 1 does not reach b before T. QED

Note on initial states. In parts 2 and 3 the equilibrium does not depend on the initial state. For i.i.d. Bernoulli(n0) states the share tends to n0 in probability, so conditioning on the initial state gives the statement from the one for deterministic states with share near n0.

## 3. Centred costs (Theorem 2, proof in Lean only here)

Take G(x,n) = (x - n) g(n), alpha = 2, T = 1, theta = 10^-5, eps = 3 theta, and g continuous, nonincreasing, equal to 2 up to 0.99 theta and to eps from theta on. For every n0 in (1.8 theta, 1.95 theta): the potential problem has one minimiser, the path n0 (1 - t/2)^2; for N large there is exactly one Markov perfect equilibrium; and its share converges in probability at each time to n0 ((1 + eps (1-t)/2)/(1 + eps/2))^2, a mean field equilibrium that is not the minimiser. Lean: theoremA_gen.
