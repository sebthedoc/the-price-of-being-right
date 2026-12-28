# Instant arbitrage with jumps: further results and proofs

Source of the question: I. Karatzas and C. Kardaras, "The numéraire portfolio in semimartingale financial models", Finance and Stochastics 11 (2007), Remark 4.17, p. 475 (Remark 3.17, pp. 26-27, in arXiv 0803.1877). Paper proofs; ([Theorem1.lean](Theorem1.lean)) Theorem 1 is checked in Lean without added assumptions: the marked Poisson market is constructed and its compensation formula proved. The file uses the natural filtration and writes the gains as a finite sum over jumps. Theorems 2 to 4 are not checked in Lean. checked by a second AI agent, not refereed. No earlier answer found; we claim no priority. The book of the authors from 2021 was not opened.

## 2. Setting

F_0 trivial; a portfolio is predictable and X-integrable; wealth and its left limit stay strictly positive (p.453). "rho exists" means the predictable process of Theorem 3.15; where rho is not integrable it is not a numéraire portfolio in the sense of Definition 3.1 (p.454), so we do not say the numéraire portfolio exists.

The family. N is a marked Poisson process on (0,1] with time intensity dt/t and independent marks y: y = -1/2 or y = Z, each with probability 1/2, Z >= 0. V = log(1+Z), tau(u) = P(V > u). delta_t > 0 is deterministic with sum delta|y| < infinity, X_t = sum_{s<=t} delta_s y_s, S = E(X), filtration of N. Such delta exists for every law: take q(t) with P(Z > q(t)) <= t and delta_t = min(t, t/q(t)); then the jumps with delta|y| > t have finite compensator and the others have finite expected sum.

## 3. Theorems

1. (In general one cannot.) If E V = infinity and tau(2u) >= c tau(u) for all u >= 0 and some c > 0, then every predictable X-integrable H with 1 + H.X >= 1 has H.X = 0. There is no immediate arbitrage, rho exists and is not integrable on any (0,t]. Example: tau(u) = 1/(1+u), delta_t = exp(-1/t).
2. (One can, if the log gain has a mean.) If E V < infinity and E Z > 1/2, there is instant arbitrage, and rho is not integrable on any (0,t]. Z may be unbounded.
3. (One can, if the gains of rho are bounded.) For any semimartingale X with predictable closed convex constraints containing 0: no immediate arbitrage, rho exists, rho^T Delta X <= K, and rho not integrable right after a time, imply instant arbitrage after that time.
4. (The regularity in 1 cannot simply be dropped.) There is a law with E V = infinity in the family with instant arbitrage.

Corollary. For laws with doubling tail and Z not identically 0 (so Z is unbounded): instant arbitrage exists if and only if E log(1+Z) < infinity and E Z > 1/2. In particular for tau(u) = (1+u)^(-alpha): if and only if alpha > 1.

(Z is unbounded, so H >= 0 for every admissible H with H.X >= 0. If E Z <= 1/2 then H.X is, from any time s > 0, a local sigma-supermartingale bounded below, so E[min(C_t,1)] <= E[min(C_s,1)] -> 0 and there is no arbitrage. If E V = infinity then E Z is infinite.)

## 4. rho and immediate arbitrage (theorems 1, 2, 4)

Down and up jumps both occur at all times and X has no other part, so no nonzero vector is an immediate arbitrage. A fraction a/delta in S is admissible for a in [0,2). rho = a/delta with E[y/(1+ay)] = 0, that is E[Z/(1+aZ)] = 1/(2-a). The left side decreases from E Z > 1/2; the right side increases from 1/2 to infinity; so there is a root a in (0,2). rho.X has jumps a y at infinitely many times near 0 (down jumps of size a/2 > 0 alone), so it is not a semimartingale at 0: rho is not integrable on any (0,t].

## 5. Proof of theorem 1

Let H be as stated and C = H.X >= 0, C_0 = 0. On (s,1] there are finitely many jumps and C is constant between them. By the compensation formula, C >= 0 at down jumps and at up jumps of every size (Z unbounded) gives 0 <= H delta <= 2 C_- almost everywhere. So H delta = kappa C_- with kappa predictable in [0,2], and at a jump C = C_-(1 + kappa y). Hence C_s = 0 forces C_t = 0 for t > s. Let A = {C_1 > 0}; on A, C_s > 0 for s > 0 and C_s -> 0 as s -> 0. We show P(A) = 0. Put L = -log C.

Doubling gives tau(u) >= c'(1+u)^(-p) and tau(u/4) <= K tau(u). Let w = log(1 + 1/(kappa C_-)) on {kappa > 0}.

Step 1. An up jump of C exceeds 1 when V > w. On A only finitely many jumps of C exceed 1, so the compensator is finite: I = int (1/t) tau(w) 1{kappa>0} dt < infinity on A.

Step 2. Call an up jump large if C_- <= 1/4 and g = log(1 + kappa Z) > L_-/2. Then kappa Z > C^(-1/2) - 1 >= C^(-1/2)/2, and (1+Z)^2 >= (1 + 1/(kappa C))/8 as kappa <= 2, so V >= (w - log 8)/2. The probability is at most K tau(w). So on A there are finitely many large jumps.

Step 3. Theta(L) = int_0^L tau, F = log(1+Theta): increasing, concave, unbounded. F' <= 1 and F'(L/2) L/2 <= 1. Claim: F'(L/2) E[g; g <= L/2] <= K tau(w) for L >= log 4. Let l = log(1 + 1/kappa); then w <= l + L. If l <= L: g <= log 2 + V, so E[g; g <= L/2] <= log 2 + Theta(L/2), and the product is at most tau(L/2) <= K tau(2L) <= K tau(w). If l > L: then kappa < 1/3, and for x >= sqrt(kappa), g > x forces Z > kappa^(-1/2), so V > l/2. Hence E[g; g <= L/2] <= sqrt(kappa) + (L/2) tau(l/2), the product is at most sqrt(kappa) + tau(l/2), and sqrt(kappa) <= K tau(l), tau(l/2) <= K tau(2l) <= K tau(l+L) <= K tau(w).

Step 4. R = sum (F(L_-) - F(L_- - g)) over up jumps with C_- <= 1/4 and g <= L_-/2. Each term is at most F'(L_-/2) g <= 1, so the compensator of R is at most K I, and R_1 < infinity on A. On A choose t0 with C <= 1/4 on (0,t0] and no large jump there. For s < t0, F(L_s) - F(L_{t0}) <= R_{t0} - R_s <= R_1, since down jumps only raise L going forward. So L_s stays bounded as s -> 0, against C_s -> 0. So P(A) = 0, and the same at every time. QED

## 6. Proof of theorem 2

Choose kappa in (0,1], theta > 0, lambda > 0 as follows. phi(theta) = [(1 - kappa/2)^(-theta) + E(1+kappa Z)^(-theta)]/2 - 1 has phi(theta)/theta -> [-log(1-kappa/2) - E log(1+kappa Z)]/2 as theta -> 0 (monotone convergence), and E log(1+kappa Z)/kappa -> E Z > 1/2 as kappa -> 0. So for small kappa, then small theta, phi(theta) < 0. Then lambda with eta = -phi(theta) - theta lambda > 0, and lambda theta < P(Z >= z0)/2 for some z0 > 0 with P(Z >= z0) > 0.

Upper bound. U_t = sum_{s<=t} s^lambda max(y,0) is finite: int_0^1 E min(s^lambda Z, 1) ds/s <= E[V + 1]/lambda. Also sum s^lambda |y| < infinity. So U_t -> 0 as t -> 0.

The maps. At a jump at time s put f(c) = c + min(s^lambda, kappa c) y. Since kappa < 2, f is continuous, nondecreasing, positive for c > 0, and f(c) <= c + s^lambda max(y,0). Let C^e_t be the result of applying these maps for the finitely many jumps in (e,t] to the start value U_e. For e' < e, C^{e'}_e <= U_{e'} + (U_e - U_{e'}) = U_e, so by monotonicity C^{e'}_t <= C^e_t. Hence C_t = lim_{e->0} C^e_t exists, 0 <= C_t <= U_t, it is a function of the jumps up to t, and C_t = (maps over (e,t])(C_e).

The wealth. So C is cadlag, C_0 = 0, constant between jumps, with Delta C = min(s^lambda, kappa C_-) y. Put H_s = min(s^lambda, kappa C_{s-})/delta_s >= 0: predictable, sum |H delta y| <= sum s^lambda |y| < infinity, and H.X = C. The fraction H/(1+C_-) lies in [0, 1/delta], so 1 + C is an admissible wealth process that never falls below 1.

It is not constant. R^e_t = C^e_t t^(-lambda) is positive. Between jumps dR = -lambda R dt/t; at a jump R -> R + m y with m = min(1, kappa R). For W(R) = R^(-theta) the drift per dt/t is A(R) = theta lambda W(R) + [W(R - m/2) + E W(R + mZ)]/2 - W(R). If R <= 1/kappa, A = W(R)(theta lambda + phi(theta)) = -eta W(R). If R > 1/kappa, m = 1 and A <= theta lambda kappa^theta + (1/kappa - 1/2)^(-theta). So A <= B - eta W for a constant B. The number of jumps in (e,t] is Poisson, so W(R_t) is integrable given F_e, and E[W(R^e_t)] <= (e/t)^eta E[W(R^e_e)] + B/eta. Here R^e_e = U_e e^(-lambda), which has the law of U_1 (the intensity dt/t is scale invariant). U_1 >= z0 T^lambda, where T is the last time before 1 of a jump with mark Z >= z0; P(T <= a) = a^(P(Z>=z0)/2), so E U_1^(-theta) is finite. As e -> 0, R^e_t decreases to C_t t^(-lambda), so by monotone convergence E (C_t t^(-lambda))^(-theta) <= B/eta. Hence C_t > 0 almost surely. QED

## 7. Proof of theorem 4

Law: V = A_k with probability q_k (k >= 1), V = 1 otherwise; q_k = 2^(-4^k), A_k = 1/q_k. E V >= sum q_k A_k = infinity. z_k = exp(A_k) - 1.

Blocks: block k is a time interval of length N_k = k^2/q_k in the clock log(1/t), k = 1 next to t = 1, later k nearer 0. Bet H = h_k/delta on block k, h_k = 2^(-k)/(k^2 z_k).

In block k let P_k count the jumps with mark z_k (Poisson, mean k^2/2) and D_k the down jumps (Poisson, mean N_k/2). Jumps with V > A_k in block k have expected number at most N_k q_{k+1} = k^2 q_{k+1}/q_k, summable. By Poisson tail bounds and Borel and Cantelli, almost surely for all k >= k0: no such jump, k^2/4 <= P_k <= k^2, D_k <= N_k, and at most N_k up jumps.

Integrability. In block k >= k0: the down jumps add at most h_k N_k/2 = 2^(-k)/(2 q_k z_k) <= 2^(-k) 10^(-5); the jumps with mark z_k at most h_k z_k k^2 = 2^(-k); the smaller up jumps at most h_k z_{k-1} N_k = 2^(-k) z_{k-1}/(q_k z_k) <= 2^(-k) 10^(-5) (z_0 = e - 1). So sum h|y| < infinity (finitely many jumps before block k0), and C = H.X = sum h y.

Positivity. For t in block k >= k0 the finer blocks i > k give at least h_i z_i P_i - h_i D_i/2 >= 2^(-i)/4 - 2^(-i)/8 = 2^(-i)/8 each, and the part of block k already passed loses at most h_k D_k/2 <= 2^(-k) 10^(-5). So C_t >= 2^(-k)/16. Stop at sigma = inf{t : C_t <= 2^(-k(t))/32}, where k(t) is the block of t, and at a fixed block boundary. sigma > 0 a.s. A jump at sigma loses at most h_k/2, far less than 2^(-k)/32, so C stays positive. H/(1+C_-) lies in [0, 1/delta]. So 1 + C is a non-constant wealth process that never falls below 1. rho is not integrable by section 4. QED

## 8. Proof of theorem 3

y = rho^T x > -1, y <= K. G the clock, nu the jump measure, beta the drift of rho.X with all jumps, sigma^2 = rho^T c rho. The numéraire inequality against the zero portfolio is beta - sigma^2 - int y^2/(1+y) nu >= 0. So p = beta >= q = sigma^2 + int y^2/(1+y) nu >= 0, and sigma^2 + int y^2 nu <= (1+K) p. All integrability terms of rho are bounded by a constant times p, so non-integrability means int p dG is infinite; also p Delta G <= K.

Let tau < T be the time after which rho stops being integrable, on the event E (positive probability) where the integral is finite up to tau; E is in F_tau (tau = 0 and E = Omega in the case of time 0). On E, int over (tau, tau+u] of p dG is infinite for every u > 0. This integral may also be infinite just to the right of other times, so the strategy must cut large values of p (see the note below).

Choice of the intervals and cuts. Let u_1 > 0. Given u_j, the integral of p over (tau+u, tau+u_j] increases to infinity on E as u decreases to 0, so there is a deterministic u_{j+1} < min(u_j, 1/j) with P(E and int over (tau+u_{j+1}, tau+u_j] of p dG < 2) <= 2^(-j-1). For this interval the integral of p 1{p <= n} increases to the integral of p as n grows (monotone convergence; p is finite), so where the latter is at least 2 the former is at least 1 for large n, and there is a deterministic n_j with P(E and int over (tau+u_{j+1}, tau+u_j] of p 1{p <= n_j} dG < 1) <= 2^(-j).

The strategy. Put h_j = j^(-10) and p_j = p 1{p <= n_j}. On the j-th stochastic interval let H = 1_E h_j rho 1{p <= n_j} as long as the integral of p_j over the interval, up to but not including the present time, is below 1, and H = 0 afterwards. H is predictable. Since p_j is bounded and G is finite, the integral of p_j is finite and right continuous, and it grows continuously except for jumps p_j Delta G <= K. So at the moment it reaches 1, if it does, it is at most 1+K, and when the integral over the whole interval is at least 1 the strategy does collect at least 1.

Integrability and decomposition. sum_j h_j (1+K) is finite, so H.X = C = A + M, with A = int H-weight times p dG, that is, h_j p_j dG on the active part of the j-th interval, nondecreasing, and M a martingale from tau: its bracket on (tau, tau+u_j] is at most (1+K) sum_{i>=j} h_i^2 (1+K) = O(j^(-19)), by sigma^2 + int y^2 nu <= (1+K) p, and its jumps are at most (1+K) h_j.

Conclusion. With x_j = sum_{i>j} h_i/2, of order j^(-9), Freedman's inequality gives probability at most 2 exp(-c j) for sup over (tau, tau+u_j] of |M| >= x_j. By Borel and Cantelli, on E and for all large j, this does not occur and every finer interval collects at least 1. So for t in the j-th interval A_t >= sum_{i>j} h_i = 2 x_j and C_t > x_j > 2 h_{j-1}. Fix J so large that x_j > 2 h_{j-1} for all j >= J (possible, as x_j is of order j^(-9) and h_j = j^(-10)). Stop at the first t > tau with C_t <= 2 h_{j(t)-1}, and at (tau+u_J) or T. This time is after tau on E. A jump there loses at most h_j, and C just before it is at least 2 h_j, so C stays positive. The fraction H/(1+C_-) is rho times a factor in [0,1], so it satisfies the constraints. So 1 + C is a non-constant wealth process that never falls below 1. QED

Note on the correction (28 December 2026). The proof published in v53.123 bet h_j rho while the integral of p itself was below 1, and claimed that every finer interval reaches 1. That step was wrong: if p is not integrable to the right of some time r inside an interval, the integral jumps from below 1 to infinity at r and the strategy stops with too little. The statement was withdrawn in v53.124. The cut at p <= n_j above repairs the proof; the theorem is unchanged.

## 9. What is not claimed

- No criterion without the doubling condition, and none for general semimartingales beyond theorem 3. In particular not "instant arbitrage if and only if the log gain has a mean" in general: theorem 4 refutes it inside the family.
- Theorems 1, 2 and 4 are for the filtration of the jumps (or one in which N keeps its compensator); nothing about inside information.
- The examples need jumps whose intensity explodes at time 0 and are not models of observed prices.
- Nothing about the book of 2021.
