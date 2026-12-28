# A two-state potential game with cost a^2/2 - x f(mean) whose N-player limit is not the minimiser

Status: written by AI agents and checked by AI readers; no person has checked it. Lean checks a version of the theorem (MainFurtherGame.lean): one solution of the equilibrium equations, an expected final share below 0.10 for all large N, and part (a). The convergence in (b) is not in Lean.

## 0. Idea

The values of the players in state +1 are exactly the distribution function of a pure birth chain I. The switch of Z = W - V satisfies, up to an error that obeys an exact linear equation, Z_k = y1 - (D-J) P(I <= k) - J P(I < k). The error is small because a second chain spends a time O(1/N) near the front. Then the mean of Z at I, which is the logarithmic speed of the front, exceeds the potential's speed by (J - D/2) P(I = I'), I' an independent copy, and P(I = I') stays away from 0 because I has bounded width in a logarithmic coordinate. So the front at time to go T lies above the starting share by a distance of order N. Then a player in +1 expects the full reward g = 2 at the end, and completing the square in the average cost forces the players onto the mean field path. No front law, travelling wave or limit of the lattice is used.

## 1. Game and theorem

N >= 2 players, states +1 and -1, feedback rates a_i >= 0 of changing state, player i pays E[ int_0^T a_i^2/2 dt - x_i(T) f(mbar_i(T)) ], mbar_i the mean state of the other N-1 players. n is the share in -1 (among the others, in a player's view), g(n) = 2 f(1-2n).

Data: alpha = 2, eps = 1/5, T = 4/5, theta = 3/20, n1 = 97/100. lambda is smooth, nonincreasing, 1 on (-inf,-1], 0 on [0,inf), lambda(s) + lambda(-1-s) = 1, and L1 = max |lambda'|. For 0 < w <= 1/100,

    g(n) = eps + (alpha-eps) lambda((n-theta)/w)                     (n <= n1),
    g(n) = -alpha + (eps+alpha) lambda((n - n1 - 1/100)/(1/100))     (n >= n1).

So f is smooth, nondecreasing, of both signs. There is no other cost term. The potential problem, Phi' = g, Phi(0) = 0: minimise int_0^T [n a1^2 + (1-n) a0^2]/2 dt + Phi(n(T)), n' = (1-n) a0 - n a1, n(0) = n0.

Notation (tau = time to go, ' = d/dtau):

    y1 = alpha/(1+alpha tau/2),  y0 = eps/(1+eps tau/2),  D = y1 - y0,  J = (alpha-eps)/2 = 0.9,  M = N-1,
    x_p(tau) = theta (1+alpha tau/2)(1+eps tau/2),   x_p(T) = 0.2916.

y1' = -y1^2/2, y0' = -y0^2/2, D decreases from 1.8 to D(T) = 0.92593, so beta := D(T) - J = 0.02592... > 0 and 0 <= D - J <= J on [0,T]. Note int_0^tau (y0+y1)/2 = ln(x_p(tau)/theta).

Theorem. There is a number w0 > 0 with the following property. Take the reward with any fixed w in (0, w0]. Let n0 in (x_p(T), x_p(T)(1 + 10^-7)], let the initial states (deterministic, or random and independent of the play) have share of -1 tending to n0 (in probability if random), and put m1(t) = n0 [(1+alpha(T-t)/2)/(1+alpha T/2)]^2.

(a) The potential problem has exactly one minimiser. It ends at n0/(1+eps T/2)^2, about 0.2500.
(b) For every N the game has exactly one Markov perfect equilibrium. As N -> infinity, the share of -1 converges to m1 uniformly on [0,T], in probability. m1 is a solution of the mean field game, and m1(T) is about 0.0900.

So for one fixed game the N-player equilibria converge to a mean field equilibrium that ends near 0.09, while the unique minimiser of the potential ends near 0.25.

Fix lambda and a positive w: the game does not change with N. Bounded measurable Markov feedbacks that agree almost everywhere in time at every configuration are identified (or one uses continuous representatives); population controls are identified up to time-null sets. The margin 10^-7 in n0 is what the crude constants below give.

The question. Cardaliaguet and Delarue, Selected topics in mean field games, Proc. ICM 2022, Section 4.3, pages 3690 to 3691, write for two states: "a natural question is to ask whether the solutions to the mean field game that are selected by taking the large-N limit in the finite game associated with (4.8)-(4.9) are also minimizers of the corresponding mean field control problem. The answer is yes." The sentence follows a mention of results proved for particular games and may be meant only for those. Read for every two-state game, it does not hold for the reward above. Dai Pra, Sartori and Tolotti, arXiv:2107.06667, report numerically, in a model with two private types, that the N-player selection need not minimise the cost.

## 2. The comparison game G_w

Let g(n) = eps + (alpha-eps) lambda((n-theta)/w) for all n. A player in -1 is coded as state 1. V_k, W_k are the values of a player in +1 and in -1 who sees k others in -1 (0 <= k <= M), Z_k = W_k - V_k. Put Z^+ = max(Z,0) and consider

    V_k' = -k Z_{k-1}^+ (V_k - V_{k-1}),   W_k' = -(Z_k^+)^2/2 - k Z_k^+ (W_k - W_{k-1}),
    V_k(0) = -g(k/M)/2,   W_k(0) = g(k/M)/2.

It is solved for k = 0, 1, ... in turn (the bounds of Lemma A hold on every interval of existence, so the solutions are global). Put E_k = V_k - V_{k-1}, F_k = Z_{k-1} - Z_k.

Lemma A. y0 <= Z_k <= y1, E_k >= 0, F_k >= 0 on [0,T]. Hence Z^+ = Z and

    Z_k' = -Z_k^2/2 + k (E_k + Z_k) F_k.                                             (Z)

Proof. E_k' = -k Z_{k-1}^+ E_k + (k-1) Z_{k-2}^+ E_{k-1} and E_k(0) >= 0, so E_k >= 0 by induction on k. Next, Z_k' = -(Z_k^+)^2/2 + k E_k (Z_{k-1}^+ - Z_k^+) + k Z_k^+ (Z_{k-1} - Z_k). Z_0 = y1. If y0 <= Z_{k-1} <= y1, then at z = y0 the right side is -y0^2/2 + k(E_k+y0)(Z_{k-1}-y0) >= y0', at z = y1 it is <= y1', and Z_k(0) = g(k/M) lies in [eps, alpha]. So y0 <= Z_k <= y1. Then F_k' = -(Z_{k-1}+Z_k) F_k/2 + (k-1)(E_{k-1}+Z_{k-1}) F_{k-1} - k(E_k+Z_k) F_k, with F_k(0) >= 0, so F_k >= 0 by induction. QED

## 3. The chain I and the error equation

Let Psi_k(0) = 1 - lambda((k/M - theta)/w) for all integers k >= 0, z_i = Z_{min(i,M)}, and Psi_k' = -k z_{k-1} (Psi_k - Psi_{k-1}). These are the forward equations of the distribution function Psi_k(tau) = P(I(tau) < k) of the pure birth chain I with rate (i+1) z_i(tau) from i to i+1, here run forward in tau. Its initial law is delta_k(0) = Psi_{k+1}(0) - Psi_k(0) <= L1/(wM), and floor((theta-w)M) <= I(0) <= floor(theta M). Write delta_k = Psi_{k+1} - Psi_k = P(I = k).

Lemma B. For k <= M, V_k = -alpha/2 + J Psi_k, hence E_k = J delta_{k-1}.

Proof. g = eps + 2J lambda, so V_k(0) = -alpha/2 + J Psi_k(0), and the V equations are the Psi equations. QED

Define for all k

    Ahat_k = y1 - (D-J) Psi_{k+1} - J Psi_k  =  y1 - D Psi_k - (D-J) delta_k,        e_k = Z_k - Ahat_k  (k <= M).

Ahat is nonincreasing in k: for lo < hi, Ahat_lo - Ahat_hi = (D-J) P(lo < I <= hi) + J P(lo <= I < hi).

Lemma C. For k <= M, with Psi = Psi_{k+1} and delta = delta_k,

    e_k' = k Z_k (e_{k-1} - e_k) - c_k e_k - R_k,
    c_k = (Z_k + Ahat_k)/2 + (D-J) delta >= 0,
    R_k = D delta (y1 - D Psi) + J (D - J/2) delta^2 - D^2 Psi (1-Psi)/2,
    e_k(0) = J delta_k(0).

Proof. Since J is constant, D' = -(y1^2-y0^2)/2, Psi_{k+1}' = -(k+1) Z_k delta_k and Psi_k' = -k Z_{k-1} delta_{k-1},

    Ahat_k' = -y1^2/2 - D' Psi + (D-J)(k+1) Z_k delta_k + J k Z_{k-1} delta_{k-1}.

In (Z), E_k = J delta_{k-1}, Z_{k-1} = Z_k + F_k and F_k = (D-J) delta_k + J delta_{k-1} + e_{k-1} - e_k. Subtracting the formula for Ahat_k' from (Z), the term k J delta_{k-1} F_k from (Z) cancels the part J k delta_{k-1} F_k of J k Z_{k-1} delta_{k-1} = J k (Z_k + F_k) delta_{k-1}, what remains of the terms with factor k is k Z_k [F_k - (D-J) delta_k - J delta_{k-1}] = k Z_k (e_{k-1} - e_k), and

    e_k' = (y1^2 - Z_k^2)/2 + D' Psi - (D-J) Z_k delta + k Z_k (e_{k-1} - e_k).

Now put Z = Ahat + e in the first and third term: (y1^2 - Z^2)/2 = (y1^2 - Ahat^2)/2 - e (Z+Ahat)/2. So e' has the stated form with R = -(y1^2-Ahat^2)/2 - D' Psi + (D-J) Ahat delta, and inserting Ahat = y1 - D Psi + J delta and D' = -D(2 y1 - D)/2 gives R_k. Finally e_k(0) = g(k/M) - alpha + 2J Psi_k(0) + J delta_k(0) = J delta_k(0), because g(k/M) = alpha - 2J Psi_k(0). (Ahat >= y1 - D = y0 > 0, so c >= 0.) QED

Let Y be the pure death chain with rate k Z_k(tau - t) from k to k-1 at its own time t, Y_0 = k. Lemma C gives

    e_k(tau) = E[ exp(-int_0^tau c) e_{Y_tau}(0) - int_0^tau exp(-int_0^t c) R_{Y_t}(tau - t) dt ].      (FK)

Also |R_k| <= 7 always, and |R_k| <= 7 h if delta_k <= h and either Psi_{k+1} <= h or Psi_k >= 1-h. (Use D <= 1.8, |y1 - D Psi| <= 2.)

## 4. The bootstrap property and the width of I

From here on

    eta = 10^-8,    beta = D(T) - J = 0.02592...,    l = beta/(24 alpha) = 0.00054,

and beta <= min(J, D(tau) - J) on [0,T]. Let [0,s] be an interval on which

    |e_k(tau)| <= eta   for all k <= M.                                                (P)

Sections 4 and 5 assume (P) on [0,s].

Constants: theta' = 0.13, M0 = ceil(0.9 M), phi(i) = theta' M sum_{j=1}^{i} 1/j, X = phi(min(I, M0)), mu(tau) = E X. Since I >= I(0) >= floor((theta-w)M), I+1 >= theta' M, so the increments h_i = phi(i+1) - phi(i) = theta' M/(i+1) are at most 1, and at least theta' for i < M0.

Tail. I(tau)+1 is dominated by a Yule process with rate alpha from floor(theta M)+1 individuals, so P(I(tau) >= M0) <= P(Bin(M0, e^{-alpha tau}) <= theta M) <= exp(-M/500) =: pi_M for large M, by Hoeffding (e^{-alpha T} = 0.2019, 0.9 x 0.2019 - 0.15 = 0.0317).

Lemma D (width). Let I' be an independent copy, Delta = X - X', G = E cosh(l Delta) - 1. Then for M and wM large enough (wM >= 13 serves the bound on G(0)) and tau in [tau1, s], tau1 = 24 w/(theta' beta): G <= 2.1.

Proof. A jump of the first copy from i < M0 changes Delta by h = h_i and has rate (i+1) z_i = theta' M z_i / h. Its contribution to G' is

    theta' M z_i [ cosh(l Delta) (cosh lh - 1)/h + sinh(l Delta) (sinh lh)/h ]
    <= theta' M [ alpha (e^l - 1 - l) cosh(l Delta) + l z_i sinh(l Delta) ],

because (cosh lh - 1)/h <= cosh l - 1 and (sinh lh - lh)/h <= sinh l - l for h in (0,1], and z <= y1 <= alpha. The second copy is the same with Delta replaced by -Delta. Writing zt = z_I 1{I < M0},

    G' <= theta' M { 2 alpha (e^l-1-l) E cosh(l Delta) + l E[(zt - zt') sinh(l Delta)] }.

If I, I' < M0, then by (P) and the monotonicity of Ahat and phi, (zt - zt') sinh(l Delta) <= (-|Ahat_I - Ahat_I'| + 2 eta) sinh(l|Delta|). If one of them is >= M0, the same holds after adding at most (alpha+2) sinh(l|Delta|). Here |Delta| <= phi(M0) - phi(floor(theta' M)) <= 0.26 M, and 0.26 l <= 0.00015 < 1/500. So the added terms are at most eps_M = 8 e^{0.00015 M} pi_M times l, which tends to 0.

Median inequality. For lo < hi and any integer j with lo <= j <= hi, (D-J) 1{lo < j <= hi} + J 1{lo <= j < hi} >= beta: at an endpoint exactly one indicator is 1, inside both are, and both D-J and J are at least beta. Averaging over j = J' with the law of I gives Ahat_lo - Ahat_hi >= beta P(lo <= J' <= hi). Let I1, I2, I3 be independent copies, x = phi(min(.,M0)) and f12 = sinh(l |x(I1) - x(I2)|), which vanishes when I1 = I2. Then E[ |Ahat_{I1} - Ahat_{I2}| f12 ] >= beta E[ 1{I3 between I1 and I2} f12 ]. Of three values at least one lies between the other two, and then the other two span the whole range, where f is largest because x is monotone. By exchangeability E[1{I3 between I1 and I2} f12] >= E f12/3. Hence, with S = E sinh(l|Delta|), E[ |Ahat_I - Ahat_I'| sinh(l|Delta|) ] >= (beta/3) S.

Now e^l - 1 - l <= l^2, cosh <= 1 + sinh, and beta/3 - 2 eta >= beta/6. So

    G' <= theta' M l [ (beta/12)(1 + S) - (beta/6) S + eps_M ] = theta' M l (beta/12) (1 + eps' - S),

eps' = 12 eps_M/beta. Since cosh x - 1 <= sinh x, G <= S, so G' <= kappa0 M (1 + eps' - G) with kappa0 = theta' l beta/12. At tau = 0 the spread of X is at most phi(floor(theta M)) - phi(floor((theta-w)M)) <= (0.13/0.14)(wM+1) <= wM, so G(0) <= e^{l w M}. Hence G(tau) <= 1 + eps' + exp(l w M - kappa0 M tau) <= 2.1 for tau >= tau1 = 2 l w/kappa0. QED

Consequences, for tau in [tau1, s] and M, wM large. Here h(L) = 7 e^{-lL}; below M is also so large that 8 pi_M <= eta and pi_M <= h(L) for the fixed L used.

1. Tail: E exp(l |X - mu|) <= E exp(l |X - X'|) <= 2 E cosh(l Delta) <= 6.2, so P(|X - mu| >= L) <= 7 e^{-l L} =: h(L).
2. Atoms: E cosh(l Delta) <= 3.1, so P(cosh(l Delta) >= 7) < 0.45 and P(|Delta| <= 2.64/l, I < M0, I' < M0) >= 1/3. On that event |I - I'| <= K := 2.64/(l theta'). By Cauchy-Schwarz P(I - I' = d) <= P(I = I') = q for every d. So q >= 1/(3 (2K+1)).

## 5. Speed of the front

mu' = E[(I+1) z_I h_I 1{I < M0}] = theta' M E[zt]. By Lemma A, mu' >= theta' M y0 (1 - pi_M). By (P),

    E zt >= E Ahat_I - eta - 4 pi_M  >=  (y0+y1)/2 + (J - D/2) q - eta - 8 pi_M,                  (S)

because sum_k delta_k Psi_{k+1} = (1+q)/2 and sum_k delta_k Psi_k = (1-q)/2 give E Ahat_I = y1 - (D-J)(1+q)/2 - J(1-q)/2 = (y0+y1)/2 + (J - D/2) q, and J - D/2 >= 0. On [0, tau1], where Lemma D does not yet apply, (S) holds with q >= 0.

## 6. The second chain leaves the front quickly, and (P) holds

The window at time to go tau is Win = {k <= M0 : |phi(k) - mu(tau)| <= L}. Outside it delta_k <= h(L) and either Psi_{k+1} <= h(L) (below) or Psi_k >= 1 - h(L) (above, including all k > M0). So |R_k| <= 7 h(L) outside.

Lemma E. For s >= tau >= tau1 and M large, E int_0^{tau - tau1} 1{Y_t in Win(tau - t)} dt <= r/p, where r = 4L/(theta' M y0(T)) and p = (1/2) exp(-4 L alpha/(theta' y0(T))), provided (P) holds on [0,s], L >= 70, 1.8 h(L) <= eta, pi_M <= h(L), 8 pi_M <= eta, and eta is small as in section 4.

Proof. Let Rt = phi(Y_t) - mu(tau - t). Without jumps Rt increases at rate mu' >= 0.99 theta' M y0(T). Start in the window, Rt >= -L. With probability at least exp(-M alpha r) = 2p there is no jump for a time r, and then Rt >= -L + 3.9 L >= 2L. While Rt >= L we have Y >= floor((theta-w)M), so a jump lowers Rt by h = theta' M/Y <= 1, and Psi_Y >= 1 - h(L), so by (P) Z_Y <= Ahat_Y + eta <= y0 + D h(L) + eta <= y0 + 2 eta (take D h(L) <= eta). With kappa = 0.1 the generator of exp(-kappa Rt) is

    exp(-kappa Rt) [ Y Z_Y (e^{kappa h} - 1) - kappa mu' ] <= theta' M kappa exp(-kappa Rt) [ Z_Y (1+kappa) - E zt ] <= 0,

since Z_Y (1+kappa) <= (y0 + 2 eta)(1.1) < y0 + D/2 - 2 eta <= E zt. Hence from Rt >= 2L the probability of ever having Rt <= L again is at most e^{-kappa L} <= 1/2 (up to time tau - tau1). A visit of the window may begin at time zero, by continuous motion from below, or by a jump from above; in each case Rt >= -L at that moment, which is all that was used. Cut blocks as follows. The first block starts at the first time in the window and lasts r. After a block, the next one starts at the first time, from the block's endpoint on (the endpoint included), at which Y is in the window; the last block is truncated at tau - tau1. All time in the window lies in the blocks. By the strong Markov property at the start of a block, with conditional probability at least p there is no jump during the block and no visit after it. So the number of blocks is at most geometric with mean 1/p, and each has length at most r. QED

Proposition. There is w0 > 0 such that for every fixed w in (0, w0] and all large N, (P) holds on all of [0,T].

Proof. Choose L >= 70 with 7 T h(L) <= eta/5 and 1.8 h(L) <= eta. Then choose w0 <= 10^-9 with 7 x 24 w0/(theta' beta) <= eta/5. Fix w in (0, w0] and take N so large that J L1/(wM) <= eta/5, 7 r/p <= eta/5 (r is of order 1/M) and the "M large" conditions hold. Let s be the largest time in [0,T] up to which (P) holds. For tau <= tau1, (FK) gives |e_k(tau)| <= max_j e_j(0) + 7 tau <= eta/2, so s >= tau1. For tau1 <= tau <= s, split the integral in (FK) into time to go below tau1 (at most 7 tau1), outside the window (at most 7 h(L) T) and inside (at most 7 r/p by Lemma E). With e_j(0) = J delta_j(0) <= J L1/(wM) each of the four terms is at most eta/5. So |e_k(s)| <= 4 eta/5 < eta, and by continuity s = T. QED

## 7. The end of the proof

Fix w in (0, w0] and let N -> infinity. By section 6, (P) holds on [0,T] for large N. Write K(t) for the number of players in -1 in G_w, x = K/N, x0 = x(0), so x0 -> n0. Work first with deterministic starts converging to n0. Set z = 0 at K = 0 and use left limits for intensities. In G_w all Z > 0 (Lemma A), so players in +1 never move and a player in -1 who sees K-1 others there leaves at rate z_t = Z_{K(t)-1}(T-t).

1. The front at time to go T is far above the start. Put i_- = floor((theta-w)M). Then mu(0) >= phi(i_-), mu' = theta' M E zt, and by (S), E zt >= (y0+y1)/2 + (J - D/2) q - 2 eta for large M, with q >= 0 always. On [0.2, T] Lemma D applies: its consequence 2 gives q >= 1/(3 (2K0+1)) with K0 = 2.64/(l theta'), so q >= 4.4x10^-6, and J - D/2 >= J - D(0.2)/2 = 0.1647. So (J-D/2) q >= 7x10^-7 there, and integrating over [0,T],

    mu(T) >= phi(i_-) + theta' M [ ln(x_p(T)/theta) + 4x10^-7 - 2 eta T ].

Let k = K(0) or K(0)-1. Then phi(k) - phi(i_-) <= theta' M ln(K(0)/i_-), with K(0)/M -> n0 <= x_p(T)(1+10^-7) and i_-/(theta M) >= 1 - w/theta - 1/(theta M). Hence

    mu(T) - phi(k) >= theta' M [ 4x10^-7 - 10^-7 - 2 eta T + ln(1 - w/theta - 1/(theta M)) - o(1) ] >= theta' M x 2x10^-7.

Here w <= 10^-9. By consequence 1 of Lemma D, which holds for every L (with the same l) once M is large, Psi_k(T) = P(X < phi(k)) <= 7 exp(-l theta' M x 2x10^-7) -> 0. (k < M0 because K(0)/M -> n0 < 0.9.) By Lemma B, which is exact,

    V_k(T) = -alpha/2 + J Psi_k(T) = -1 + o(1)    for k = K(0) and k = K(0)-1.          (V)

2. Everybody is paid as if g = 2. Take a player who starts in +1. That player never moves, and sees at time T the K(T) players in -1, so V_{K(0)}(T) = -E[g(K(T)/M)]/2, the expectation being under the equilibrium play from the given initial state. By anonymity the law of K depends only on K(0). With (V), E[g(K(T)/M)] -> 2. Since g <= 2, E|2 - g(K(T)/M)| -> 0. At time T a player sees K(T)/M if that player is in +1 and (K(T)-1)/M if in -1, and g is nonincreasing, so in both cases |2 - g(seen)| <= 2 - g(K(T)/M). Averaging the terminal costs -g/2 in +1 and +g/2 in -1 over the players therefore gives, in expectation,

    E[average terminal cost] = E[-1 + 2 x(T)] + o(1).

No statement about the path of K is used, and no lower bound on K.

3. The average equilibrium cost. It is (1-x0) V_{K(0)}(T) + x0 W_{K(0)-1}(T) by the verification theorem, and W_{K-1} = V_{K-1} + Z_{K-1} <= V_{K-1} + y1(T) by Lemma A. By (V) it is at most -1 + x0 y1(T) + o(1).

4. Completing the square. The average running cost of the same play is E int_0^T x z^2/2 dt. With steps 2 and 3,

    E int_0^T x z^2/2 dt + E[-1 + 2 x(T)] <= -1 + x0 y1(T) + o(1).

x is a pure jump process with x(t) = x0 - int_0^t x z ds + M_t, M a martingale with E[M]_T <= alpha T/N. Let p(t) = y1(T-t), so dp/dt = p^2/2, p(0) = y1(T), p(T) = alpha = 2. Then

    2 E x(T) = y1(T) x0 + E int_0^T x (p^2/2 - p z) dt,

and inserting this above leaves

    E int_0^T x (z - p)^2/2 dt <= o(1).                                                 (Q)

5. Convergence. x(t) = x0 - int_0^t x p ds + int_0^t x (p - z) ds + M_t. By Cauchy-Schwarz and x <= 1, sup_t |int_0^t x (p-z) ds| <= (T int_0^T x (z-p)^2 ds)^{1/2}, which tends to 0 in L^1 by (Q). By Doob, E sup M^2 <= 4 alpha T/N. And m1(t) = n0 - int_0^t m1 p ds. Gronwall's inequality gives

    sup_t |x(t) - m1(t)| <= e^{alpha T} (|x0 - n0| + sup |int x(p-z)| + sup |M|) -> 0 in probability.

6. m1 is a mean field equilibrium. Against the population m1, which ends at about 0.0900 < theta - w, the terminal cost is -1 in +1 and +1 in -1. The best response is to stay in +1 and to leave -1 at rate y1(T-t). The population following it is m1. QED

Remark. The bound in step 1 holds in the same way at other times and locates the front of the players. It is not needed.

Order of the constants. The data give beta and l; eta = 10^-8 is a number. Then L (from eta and l), then w0 (from eta and beta), then any fixed w in (0, w0], which fixes the game. Only then N -> infinity: all conditions "M large" depend on w and L, and every o(1) is as N -> infinity at fixed w.

## 8. Back to the two-way game, and the potential problem

Let Gamma be the game of section 1 and b = ceil(0.8 (N-1)).

Markov perfect equilibrium. The Nash system for N players with feedback rates is a finite system of ordinary differential equations (one value per player and state vector) with a locally Lipschitz right side, since the minimising rate is the positive part of the player's own value difference. All values lie in [-alpha/2, alpha/2] (never move, or bound the terminal cost below). So there is exactly one solution and, by the verification theorem for finite state control, exactly one Markov perfect equilibrium. In detail: on each local solution interval, Dynkin's formula for cost plus remaining value gives the excess drift a^2/2 - a d + (d^+)^2/2, where d is the own value minus the switched value; it vanishes only at a = d^+. Conversely, fixing the opponents and solving each best response equation gives this same minimiser almost everywhere in every subgame, since the initial configuration persists with positive probability. So every equilibrium solves the Nash system, and the value bounds extend local solutions to [0,T]. The equilibrium is symmetric and given by (V,W) solving

    V_k' = -(Z_k^-)^2/2 + k Z_{k-1}^+ (V_{k-1}-V_k) + (M-k) Z_k^- (V_{k+1}-V_k),
    W_k' = -(Z_k^+)^2/2 + k Z_k^+ (W_{k-1}-W_k) + (M-k) Z_{k+1}^- (W_{k+1}-W_k).

Lemma 1. Z_b(tau) >= y0(tau) - C e^{-cN} on [0,T].

Proof. All rates are at most alpha. Start with a player who sees b others in -1. Give each other player a Poisson clock of rate alpha and let it change state only at rings, with probability rate/alpha. A player whose clock never rings keeps its state, whatever the tagged player does. So the final number of others in -1 is at least Bin(b, e^{-alpha tau}) and in +1 at least Bin(M-b, e^{-alpha tau}). Now 0.8 e^{-alpha T} = 0.1615 > theta and 1 - 0.2 e^{-alpha T} = 0.9596 < n1. By Hoeffding the event that the final share of the others lies in [theta, n1] has probability at least 1 - 2 e^{-cN}, uniformly in the tagged control. On it g = eps, so the two values differ by O(e^{-cN}) from those of the one player problem with terminal costs -eps/2 in +1 and eps/2 in -1. Those are -eps/2 (stay) and -eps/2 + y0. QED

Lemma 2. For large N the values of Gamma with k <= b-1 equal those of G_w.

Proof. In the equations for V_k, W_k, k <= b-1, the only outside quantities are V_b, in the equation for V_{b-1} with factor Z_{b-1}^-, and Z_b^- in the equation for W_{b-1}, which is 0 by Lemma 1. Take V_b as the given function. The solution of G_w (section 2) solves this closed locally Lipschitz system: it has Z_k >= y0 > 0, so the terms with Z^- vanish and V_b drops out, and g agrees because k/M <= 0.8 < n1. By uniqueness they coincide. QED

Proof of (b). K(0)/N -> n0 < 0.8. (Random starts: choose d_N decreasing to zero with P(|x0-n0| > d_N) tending to zero. All estimates for deterministic starts hold uniformly on this band by the same margin bound. Condition there and add the exceptional probability.) Eventually 1 <= K(0) < b. While K <= b, Lemma 2 (K < b) and Lemma 1 (K = b) give Z_K^- = 0, so nobody moves from +1 to -1 and K cannot increase. So K < b always. The play, the values and, since K/M <= 0.8 < n1, the terminal costs are those of G_w. Apply section 7. QED

Proof of (a). Minimisers exist: in the fluxes n a1, (1-n) a0 the dynamics are linear and the running cost convex and coercive.
(i) A path ending at n(T) >= n1 is not optimal. Stop at the first hit of n1. Up to that time 1-n >= 0.03 and -d sqrt(1-n)/dt <= sqrt(1-n) a0/2 almost everywhere, so by Cauchy-Schwarz, with the elapsed time at most T, its running cost is at least 2 (sqrt(1-n0) - sqrt(1-n1))^2/T > 1. Since g >= 0 on [0,n1] and g >= -alpha, Phi(n(T)) >= Phi(n0) - alpha(1-n1) = Phi(n0) - 0.06. Not moving is cheaper.
(ii) For terminal cost a n, a > 0, with p = a/(1+a tau/2), every path satisfies, by differentiating p n along it,
cost = n0 a/(1+aT/2) + int [ (1-n)(a0^2/2 + p a0) + n (a1-p)^2/2 ] dt. So the unique minimiser is a0 = 0, a1 = p.
(iii) Phi(n) = eps n + (alpha-eps)(theta - w/2) for theta <= n <= n1 (symmetry of lambda), and Phi(n) >= alpha n - (alpha-eps) w/2 for n <= theta.
The path a0 = 0, a1 = y0 ends at n0/(1+eps T/2)^2, about 0.2500, in (theta, n1) and costs n0 y0(T) + (alpha-eps)(theta - w/2). A path ending at n(T) <= theta costs, by (iii) and (ii) with a = alpha, at least n0 y1(T) - (alpha-eps) w/2 (this covers paths ending in the ramp [theta-w, theta]; there the total deficit of the bound Phi >= alpha n - (alpha-eps) w/2 is at most (alpha-eps) w/2 = 0.9 w). The difference is n0 (y1(T)-y0(T)) - (alpha-eps) theta = (alpha-eps) theta (n0/x_p(T) - 1) > 0. So minimisers end in (theta, n1), where Phi = eps n + const, and by (ii) with a = eps the path above is the only one. QED

## 9. Limits

Only n0 in (x_p, x_p(1+10^-7)] is covered. The width w of the ramp and the number of players needed are not evaluated; the latter is astronomically large. The statement is a limit, not a statement about moderate N. Outside facts used: Hoeffding's, Doob's and Gronwall's inequalities, the strong Markov property, the Feynman-Kac formula for finite chains, domination by a Yule process, the verification theorem.
