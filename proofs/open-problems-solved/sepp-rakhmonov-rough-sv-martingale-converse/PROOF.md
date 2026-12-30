> Priority note (30 December 2026). Answered earlier by others: Huayang Wu and Wei Wang, https://github.com/HYwooo/rough-logsv-conjecture45 (commits from 27 November 2026), prove the same conjecture for H in (0, 1/2], with a Lean formalisation. Our result is dated 29 December 2026.

# Proof of Conjecture 4.5 of Sepp and Rakhmonov (arXiv:2611.32791v1)

Status: Resolved (proved in full). Conjecture 4.5 holds for every H in (0, 1/2), every T > 0, and every admissible parameter vector of model (1) with beta > kappa_2. This is an analytic stochastic-analysis proof independently verified in `GATE.md` (no Lean 4 formalization yet).

## 1. Source and exact statement

Paper: "Rough log-normal stochastic volatility with quadratic drift: second-moment stability and the martingale property under positive correlation"
Authors: Artur Sepp and Parviz Rakhmonov
Identifier: arXiv:2611.32791v1 (24 November 2026, q-fin.MF)

Model (Section 2.1, equations (1)-(4), pp. 3-4):
Under the risk-neutral measure Q (with the parameter convention of Section 4.2 where kappa_2 denotes kappa_2^Q),
- sigma_t = sigma_0 + int_0^t K(t-s) [(kappa_1 + kappa_2 sigma_s)(theta - sigma_s) ds + beta sigma_s dW_s^(0) + epsilon sigma_s dW_s^(1)],
- W^(0), W^(1) independent standard Brownian motions,
- sigma_0 > 0, theta > 0, kappa_1 >= 0, kappa_2 >= 0, beta in R, epsilon > 0,
- vartheta^2 = beta^2 + epsilon^2 > 0, vartheta dW_t^sigma = beta dW_t^(0) + epsilon dW_t^(1),
- K(t) = t^(H - 1/2) / Gamma(H + 1/2) = t^(alpha - 1) / Gamma(alpha), alpha = H + 1/2 in (1/2, 1),
- X_t = ln S_t = X_0 - (1/2) I_t + int_0^t sigma_s dW_s^(0), I_t = int_0^t sigma_s^2 ds.

Note the polynomial form of the drift:
(kappa_1 + kappa_2 sigma)(theta - sigma) = c_0 + c_1 sigma - kappa_2 sigma^2,
where c_0 = kappa_1 theta >= 0 and c_1 = kappa_2 theta - kappa_1 in R.

By Theorem 2.2 (p. 5), the volatility equation has a pathwise unique continuous strong solution on [0, infinity) that is non-negative and satisfies E[sup_{t <= T} sigma_t^p] < infinity for every p >= 1 and T > 0.

Exact quote of Conjecture 4.5 (Section 4.2, p. 12):
"Conjecture 4.5 For the fractional kernel (3) with 0 < H < 1/2, if beta > kappa_2, then E^Q[S_T] < S_0 for every T > 0."

Context: Theorem 4.3 (p. 11) proves that if kappa_2 >= beta, then S is a true Q-martingale on [0, T] for every T > 0. Proposition 4.4 (p. 12) proves the converse for finite exponential mixture kernels K_N with positive weights, non-negative nodes, and constant sigma_0 > 0; its proof in Appendix A (p. 17) applies the Bondi and Pulido (2026) decomposition, which uses K(0) < infinity and therefore does not apply directly to the singular fractional kernel (3).

The secondary conjecture in the same paper, Conjecture 2.3 (strict positivity, p. 5), is not used in our proof and remains separate.

## 2. Theorem and complete proof

Theorem. Let K(t) = t^(alpha - 1) / Gamma(alpha) with alpha = H + 1/2 in (1/2, 1) (that is, 0 < H < 1/2). Under the model parameters of (1) with sigma_0 > 0, theta > 0, kappa_1 >= 0, kappa_2 >= 0, beta in R, and epsilon > 0, if beta > kappa_2, then E^Q[S_T] < S_0 for every T > 0.

Proof idea. We avoid constructing an auxiliary exploding process or differentiating K(t). Assume for contradiction that E^Q[S_T] = S_0 for some T > 0. Then the share measure Q_hat defined by dQ_hat/dQ = S_T / S_0 is equivalent to Q on F_T, and under Q_hat the already existing continuous non-negative process sigma solves the tilted Volterra equation with quadratic drift +q sigma^2, where q = beta - kappa_2 > 0, on the entire interval [0, T]. A deterministic Girsanov shift eliminates any negative linear drift c_1. Applying the first-kind Riemann-Liouville resolvent L(ds) = s^(-alpha) ds / Gamma(1-alpha) yields a fractional integral inequality in terms of the integrated variance V_t = int_0^t sigma_s^2 ds and a Dambis-Dubins-Schwarz (DDS) Brownian motion W_v on [0, infinity). Integrating once in time and applying Cauchy-Schwarz yields a deterministic integral inequality involving sqrt(V_u) and int_0^u (q V_t + vartheta W_{V_t}) dt. On a strictly positive probability event E_1 cap E_2 for W, W climbs steeply on [0, v_*] to force V_{T/2} > v_* and provide a large positive offset, and then stays above -(q/2)(v - v_*) - eps_0/2 for all v >= v_*. This forces F(u) = int_{T/2}^u V_t dt to satisfy a Riccati differential inequality F'(u) >= A (B + F(u))^2 on [3T/4, T] with A B (T/4) > 1, contradicting F(T) < infinity.

Proof.

Step 1: Reduction to the tilted equation on [0, T].
Fix T > 0 and set q := beta - kappa_2 > 0, c_0 := kappa_1 theta >= 0, c_1 := kappa_2 theta - kappa_1 in R, and vartheta := sqrt(beta^2 + epsilon^2) >= epsilon > 0. Since S/S_0 = E(int_0^. sigma_s dW_s^(0)) is a positive continuous Q-local martingale, it is a supermartingale, so E^Q[S_T] <= S_0. Suppose for contradiction that E^Q[S_T] = S_0.

For every t in [0, T], the supermartingale property gives E^Q[S_T] <= E^Q[S_t] <= S_0 = E^Q[S_T], hence E^Q[S_t] = S_0 and E^Q[S_T | F_t] = S_t almost surely. Thus S is a true Q-martingale on [0, T]. By Theorem 2.2, sigma has continuous non-negative paths on [0, T] Q-a.s., so int_0^T sigma_s^2 ds < infinity Q-a.s. and S_T > 0 Q-a.s. Therefore
  dQ_hat / dQ |_{F_T} = S_T / S_0
defines a probability measure Q_hat equivalent to Q on F_T. By Girsanov's theorem, W_hat_t^(0) := W_t^(0) - int_0^t sigma_s ds and W_t^(1) are independent standard Brownian motions on [0, T] under Q_hat, and
  B_t := (beta W_hat_t^(0) + epsilon W_t^(1)) / vartheta
is a standard Q_hat-Brownian motion on [0, T]. Substituting dW_s^(0) = dW_hat_s^(0) + sigma_s ds into (1) (valid since K(t - .) sigma_. is in L^2([0, t]) a.s. because 2 alpha - 2 = 2H - 1 > -1, and int_0^t K(t-s) sigma_s^2 ds < infinity a.s. because sigma is continuous on [0, T] and alpha > 0), we obtain that for all t in [0, T], Q_hat-a.s.,
  sigma_t = sigma_0 + int_0^t K(t-s) (c_0 + c_1 sigma_s + q sigma_s^2) ds + vartheta int_0^t K(t-s) sigma_s dB_s.

Next, set lambda := max(0, -c_1 / vartheta) >= 0, so that c_1 + vartheta lambda >= 0. Since lambda is deterministic,
  dP_tilde / dQ_hat |_{F_T} = exp(lambda B_T - (1/2) lambda^2 T)
defines a probability measure P_tilde equivalent to Q_hat (and to Q) on F_T. Under P_tilde, B_tilde_t := B_t - lambda t is a standard Brownian motion on [0, T], sigma has continuous non-negative finite-valued paths on [0, T] P_tilde-a.s., and with
  b_tilde(x) := c_0 + (c_1 + vartheta lambda) x + q x^2,
  Z_t := int_0^t b_tilde(sigma_s) ds + vartheta int_0^t sigma_s dB_tilde_s,
we have, for each t in [0, T], P_tilde-a.s.,
  sigma_t - sigma_0 = (1 / Gamma(alpha)) int_0^t (t - s)^(alpha - 1) dZ_s.

Step 2: Inversion via the Riemann-Liouville resolvent of the first kind.
We prove that P_tilde-a.s., for all t in [0, T] simultaneously,
  (1 / Gamma(1 - alpha)) int_0^t (t - r)^(-alpha) (sigma_r - sigma_0) dr = Z_t.   (E1)

For any u in [0, t), the substitution r = u + y(t - u) gives the Beta identity
  (1 / (Gamma(1 - alpha) Gamma(alpha))) int_u^t (t - r)^(-alpha) (r - u)^(alpha - 1) dr = B(1 - alpha, alpha) / (Gamma(1 - alpha) Gamma(alpha)) = 1.

For each integer n > sigma_0, let tau_n := inf{s in [0, T] : sigma_s >= n} (with inf empty = infinity). Since sigma is continuous on [0, T] P_tilde-a.s., the events {tau_n > T} increase to an event of P_tilde-probability 1. Fix t in (0, T] and an integer n > sigma_0, and define the stopped process Z_s^(n) := Z_{s wedge tau_n} and
  sigma_tilde_r^(n) := sigma_0 + (1 / Gamma(alpha)) int_0^r (r - u)^(alpha - 1) 1_{u <= tau_n} dZ_u,   r in [0, t].

On {u <= tau_n}, we have 0 <= sigma_u <= n and |b_tilde(sigma_u)| <= C_n for a deterministic constant C_n < infinity. For the drift part,
  int_0^t int_0^r (t - r)^(-alpha) (r - u)^(alpha - 1) 1_{u <= tau_n} |b_tilde(sigma_u)| du dr
  <= C_n int_0^t (int_u^t (t - r)^(-alpha) (r - u)^(alpha - 1) dr) du
  = C_n Gamma(1 - alpha) Gamma(alpha) t < infinity,
so Fubini's theorem applies and gives
  (1 / (Gamma(1 - alpha) Gamma(alpha))) int_0^t (t - r)^(-alpha) (int_0^r (r - u)^(alpha - 1) 1_{u <= tau_n} b_tilde(sigma_u) du) dr
  = int_0^t 1_{u <= tau_n} b_tilde(sigma_u) du.

For the stochastic integral part, since 2 alpha - 2 = 2H - 1 > -1 and alpha < 1,
  int_0^t (t - r)^(-alpha) (int_0^r (r - u)^(2 alpha - 2) 1_{u <= tau_n} vartheta^2 sigma_u^2 du)^(1/2) dr
  <= vartheta n int_0^t (t - r)^(-alpha) (r^H / sqrt(2H)) dr
  <= vartheta n (T^H / sqrt(2H)) (t^(1 - alpha) / (1 - alpha)) < infinity.
Thus the stochastic Fubini theorem (Veraar 2012, Theorem 2.2) applies and yields, P_tilde-a.s.,
  (1 / (Gamma(1 - alpha) Gamma(alpha))) int_0^t (t - r)^(-alpha) (int_0^r (r - u)^(alpha - 1) 1_{u <= tau_n} vartheta sigma_u dB_tilde_u) dr
  = int_0^t 1_{u <= tau_n} vartheta sigma_u dB_tilde_u.

Combining both parts gives, P_tilde-a.s.,
  (1 / Gamma(1 - alpha)) int_0^t (t - r)^(-alpha) (sigma_tilde_r^(n) - sigma_0) dr = Z_{t wedge tau_n}.

For each fixed r in [0, t], the local property of Lebesgue and stochastic integrals implies sigma_tilde_r^(n) = sigma_r P_tilde-a.s. on {r <= tau_n}, and hence on {t <= tau_n}. By Fubini's theorem on Omega x [0, t], for P_tilde-a.e. omega in {t <= tau_n} we have sigma_tilde_r^(n)(omega) = sigma_r(omega) for Lebesgue-a.e. r in [0, t]. Therefore (E1) holds P_tilde-a.s. on {t <= tau_n}. Taking the union over all integers n > sigma_0 yields (E1) P_tilde-a.s. for each fixed t in (0, T] (and trivially for t = 0).

Both sides of (E1) are continuous in t in [0, T] P_tilde-a.s.: the right-hand side Z_t is continuous by definition, and the left-hand side can be written as
  (1 / Gamma(1 - alpha)) int_0^T y^(-alpha) 1_{[0, t]}(y) (sigma_{(t - y)_+} - sigma_0) dy,
which is continuous in t in [0, T] by dominated convergence because alpha < 1 and sigma is continuous on [0, T]. Agreeing P_tilde-a.s. on all rational t in [0, T] therefore implies that (E1) holds simultaneously for all t in [0, T], P_tilde-a.s.

Step 3: Time change and integrated Cauchy-Schwarz inequality.
Define V_t := int_0^t sigma_s^2 ds and M_t := vartheta int_0^t sigma_s dB_tilde_s for t in [0, T]. Since sigma is continuous and non-negative on [0, T] P_tilde-a.s., V is continuous, non-decreasing, V_0 = 0, and V_T < infinity P_tilde-a.s. Moreover, M is a continuous local martingale on [0, T] with quadratic variation <M>_t = vartheta^2 V_t.

Enlarging the probability space (if needed) to carry an independent standard Brownian motion W'' on [0, infinity), keep denoting the probability measure by P_tilde and define the extended filtration G_t := F_t for t in [0, T] and G_t := F_T vee sigma(W''_s : 0 <= s <= t - T) for t > T (completed and right-continuous). Set
  M_hat_t := M_t for t in [0, T],   M_hat_t := M_T + vartheta W''_{t - T} for t > T.
Then M_hat is a continuous (G_t)-local martingale on [0, infinity) (localized by rho_k := inf{t in [0, T] : |M_t| >= k}, with inf empty = infinity) whose quadratic variation satisfies <M_hat>_t = vartheta^2 V_t for t in [0, T] and <M_hat>_t = vartheta^2 (V_T + (t - T)) -> infinity as t -> infinity. By the Dambis-Dubins-Schwarz theorem (Revuz and Yor, Theorem V.1.6), there exists a standard Brownian motion W on [0, infinity) under P_tilde such that
  M_t = vartheta W_{V_t}   for all t in [0, T],   P_tilde-a.s.

Since sigma_s >= 0, c_0 >= 0, and c_1 + vartheta lambda >= 0, we have b_tilde(sigma_s) >= q sigma_s^2 for all s in [0, T], hence Z_t >= q V_t + vartheta W_{V_t}. Moving the sigma_0 term to the right-hand side of (E1) and evaluating int_0^t (t - r)^(-alpha) dr = t^(1 - alpha) / (1 - alpha) (with (1 - alpha) Gamma(1 - alpha) = Gamma(2 - alpha)), we obtain, P_tilde-a.s., for all t in [0, T],
  (1 / Gamma(1 - alpha)) int_0^t (t - r)^(-alpha) sigma_r dr >= (sigma_0 t^(1 - alpha) / Gamma(2 - alpha)) + q V_t + vartheta W_{V_t}.   (E2)

Fix any u in [0, T] and integrate (E2) over t in [0, u]. On the left-hand side, Tonelli's theorem gives
  (1 / Gamma(1 - alpha)) int_0^u sigma_r (int_r^u (t - r)^(-alpha) dt) dr = (1 / Gamma(2 - alpha)) int_0^u (u - r)^(1 - alpha) sigma_r dr.
On the right-hand side, int_0^u t^(1 - alpha) / Gamma(2 - alpha) dt = u^(2 - alpha) / Gamma(3 - alpha). Thus, for all u in [0, T],
  (1 / Gamma(2 - alpha)) int_0^u (u - r)^(1 - alpha) sigma_r dr >= (sigma_0 u^(2 - alpha) / Gamma(3 - alpha)) + int_0^u (q V_t + vartheta W_{V_t}) dt.

Since 1 - alpha = 1/2 - H in (0, 1/2), we have 2 - 2 alpha = 1 - 2H > 0 and 3 - 2 alpha = 2 - 2H in (1, 2). By the Cauchy-Schwarz inequality,
  int_0^u (u - r)^(1 - alpha) sigma_r dr <= (int_0^u (u - r)^(2 - 2 alpha) dr)^(1/2) (int_0^u sigma_r^2 dr)^(1/2) = (u^(3/2 - alpha) / sqrt(3 - 2 alpha)) sqrt(V_u).

Setting C_alpha := 1 / (Gamma(2 - alpha) sqrt(3 - 2 alpha)) > 0, we conclude that on an event Omega_0 with P_tilde(Omega_0) = 1, the path V is continuous, non-decreasing, finite on [0, T], and satisfies, for all u in [0, T],
  C_alpha u^(3/2 - alpha) sqrt(V_u) >= (sigma_0 u^(2 - alpha) / Gamma(3 - alpha)) + int_0^u (q V_t + vartheta W_{V_t}) dt.   (E3)

Step 4: Positive-probability blow-up event for W.
Put t_1 := T/4, t_2 := T/2, and t_3 := 3T/4. Define the positive constants
  eps_0 := sigma_0 t_1^(1 - alpha) / (2 Gamma(3 - alpha)) > 0,
  v_0 := (sigma_0 sqrt(t_1) / (2 C_alpha Gamma(3 - alpha)))^2 = sigma_0^2 (3 - 2 alpha) T / (16 (2 - alpha)^2) > 0,
  v_* := 2 v_0 > 0.
Note that for every u in [t_1, T], since 1 - alpha > 0,
  sigma_0 u^(2 - alpha) / Gamma(3 - alpha) - eps_0 u = u (sigma_0 u^(1 - alpha) / Gamma(3 - alpha) - eps_0) >= u sigma_0 t_1^(1 - alpha) / (2 Gamma(3 - alpha)) > 0.   (E4)

Now choose M > 0 large enough that both
  M v_0 (t_2 - t_1) - eps_0 t_2 > C_alpha t_2^(3/2 - alpha) sqrt(v_*),   (M1)
  q M v_* / (32 C_alpha^2 T^(1 - 2 alpha)) > 1.   (M2)
Such M exists because v_0, v_*, t_2 - t_1, q, C_alpha, and T are all strictly positive and do not depend on M.

Define the two events for the standard Brownian motion W:
  E_1 := { vartheta W_v >= M v - eps_0 / 2  for all v in [0, v_*] },
  E_2 := { (q/2)(v - v_*) + vartheta (W_v - W_{v_*}) >= -eps_0 / 2  for all v >= v_* }.

We check P_tilde(E_1 cap E_2) > 0:
- For E_1, apply Girsanov's theorem on [0, v_*] with constant drift M / vartheta: under an equivalent measure Q^* on F_{v_*}^W, the process W_v^* := W_v - (M / vartheta) v is a standard Brownian motion on [0, v_*]. By the reflection principle,
    Q^*(E_1) = Q^*(inf_{v in [0, v_*]} W_v^* >= -eps_0 / (2 vartheta)) = P(|N(0, v_*)| <= eps_0 / (2 vartheta)) > 0.
  Since Q^* is equivalent to P_tilde on F_{v_*}^W, we have P_tilde(E_1) > 0.
- For E_2, the process W_tilde_r := W_{v_* + r} - W_{v_*} (r >= 0) is a standard Brownian motion independent of F_{v_*}^W. Since q / (2 vartheta) > 0, the running maximum of -W_tilde_r - (q / (2 vartheta)) r is exponentially distributed with rate q / vartheta, so
    P_tilde(E_2) = P_tilde(sup_{r >= 0} (-W_tilde_r - (q / (2 vartheta)) r) <= eps_0 / (2 vartheta)) = 1 - exp(-q eps_0 / (2 vartheta^2)) > 0.
- By independence of E_1 and E_2, P_tilde(E_1 cap E_2) = P_tilde(E_1) P_tilde(E_2) > 0.

Hence P_tilde(Omega_0 cap E_1 cap E_2) = P_tilde(E_1 cap E_2) > 0.

Step 5: Deterministic contradiction on Omega_0 cap E_1 cap E_2.
Fix any omega in Omega_0 cap E_1 cap E_2. First, observe the pointwise lower bounds on q v + vartheta W_v(omega):
- For v in [0, v_*]: since q v >= 0 and E_1 holds,
    q v + vartheta W_v >= M v - eps_0 / 2 >= M v - eps_0 >= -eps_0.
- For v >= v_*: writing v = v_* + r with r >= 0 and combining E_1 at v_* with E_2,
    q v + vartheta W_v = q v_* + (q/2) r + vartheta W_{v_*} + ((q/2) r + vartheta (W_{v_* + r} - W_{v_*}))
                       >= (q/2) v_* + (q/2) v + M v_* - eps_0 / 2 - eps_0 / 2
                       >= (q/2) v + M v_* - eps_0 >= -eps_0.
In particular, q v + vartheta W_v >= -eps_0 for every v >= 0.

(a) Lower bound at t_1. Applying (E3) at u = t_1 together with q V_t + vartheta W_{V_t} >= -eps_0 and (E4) gives
  C_alpha t_1^(3/2 - alpha) sqrt(V_{t_1}) >= sigma_0 t_1^(2 - alpha) / Gamma(3 - alpha) - eps_0 t_1 >= sigma_0 t_1^(2 - alpha) / (2 Gamma(3 - alpha)).
Dividing by C_alpha t_1^(3/2 - alpha) and squaring yields V_{t_1} >= v_0.

(b) Crossing v_* by t_2. We claim V_{t_2} > v_*. Suppose to the contrary that V_{t_2} <= v_*. Since V is non-decreasing, v_0 <= V_t <= v_* for all t in [t_1, t_2]. On [t_1, t_2] we therefore have q V_t + vartheta W_{V_t} >= M V_t - eps_0 >= M v_0 - eps_0, while on [0, t_1] we have q V_t + vartheta W_{V_t} >= -eps_0. Substituting into (E3) at u = t_2 and dropping the positive term sigma_0 t_2^(2 - alpha) / Gamma(3 - alpha) yields
  C_alpha t_2^(3/2 - alpha) sqrt(v_*) >= C_alpha t_2^(3/2 - alpha) sqrt(V_{t_2}) >= -eps_0 t_1 + (M v_0 - eps_0)(t_2 - t_1) = M v_0 (t_2 - t_1) - eps_0 t_2,
contradicting (M1). Hence V_{t_2} > v_*.

(c) Riccati blow-up on [t_3, T]. Since V is non-decreasing, V_t >= V_{t_2} > v_* for all t in [t_2, T]. Define F(u) := int_{t_2}^u V_t dt for u in [t_2, T]. Then F is in C^1([t_2, T]), F(u) >= 0, F(T) <= (T - t_2) V_T < infinity, and F'(u) = V_u.

For any u in [t_2, T], using q V_t + vartheta W_{V_t} >= -eps_0 on [0, t_2] and q V_t + vartheta W_{V_t} >= (q/2) V_t + M v_* - eps_0 on [t_2, u] in (E3) yields
  C_alpha u^(3/2 - alpha) sqrt(V_u) >= (sigma_0 u^(2 - alpha) / Gamma(3 - alpha) - eps_0 u) + M v_* (u - t_2) + (q/2) F(u).
By (E4), the parenthetical term is non-negative. Restricting to u in [t_3, T], where u - t_2 >= T/4 and u^(3/2 - alpha) <= T^(3/2 - alpha) (since 3/2 - alpha = 1 - H > 0), we obtain
  C_alpha T^(3/2 - alpha) sqrt(F'(u)) >= (M v_* T / 4) + (q/2) F(u),   u in [t_3, T].
Squaring both sides gives the Riccati differential inequality
  F'(u) >= A (B + F(u))^2,   u in [t_3, T],
where
  A := q^2 / (4 C_alpha^2 T^(3 - 2 alpha)) > 0,   B := M v_* T / (2 q) > 0.
Since B + F(u) >= B > 0 for all u in [t_3, T], dividing by (B + F(u))^2 and integrating from t_3 to T yields
  1/B > 1/B - 1/(B + F(T)) >= 1/(B + F(t_3)) - 1/(B + F(T)) = int_{t_3}^T F'(u) / (B + F(u))^2 du >= A (T - t_3) = A T / 4.
Multiplying by B > 0 gives
  1 > A B T / 4 = q M v_* / (32 C_alpha^2 T^(1 - 2 alpha)),
which contradicts (M2).

Thus Omega_0 cap E_1 cap E_2 = empty, contradicting P_tilde(Omega_0 cap E_1 cap E_2) > 0. Therefore E^Q[S_T] < S_0. QED.

## 3. Sanity checks and edge cases

1. Algebraic verification: The Beta identity, the equivalence of the two expressions for v_0, and conditions (M1)-(M2) were checked independently in Python for H in {0.05, 0.10, 0.25, 0.30, 0.45} with T = 0.5, sigma_0 = 0.2, q = 0.3, vartheta = 0.5 (holding to machine precision 1e-12, with A B T / 4 > 1 in every case).
2. Boundary kappa_2 = beta (q = 0): The proof breaks down as required, since P_tilde(E_2) = 0 and A = 0.
3. Degenerate initial value sigma_0 = 0: Excluded by the model assumption sigma_0 > 0 in (1) of arXiv:2611.32791v1 (if sigma_0 = 0 and kappa_1 = 0, sigma equiv 0 gives a martingale).
4. Deterministic limit epsilon = beta = 0 (vartheta = 0): Excluded by the model assumption epsilon > 0.
5. Limit H -> 1/2 (alpha -> 1): C_alpha -> 1, Gamma(2 - alpha) -> 1, Gamma(3 - alpha) -> 1, and (E3) reduces to sqrt(u) sqrt(V_u) >= sigma_0 u + int_0^u (q V_t + vartheta W_{V_t}) dt.
6. Sign conventions: Under kappa_2 = 0 and beta > 0, q = beta > 0 and the proof applies verbatim. Under kappa_1 = 0 (c_0 = 0) and sigma_0 > 0, the proof applies verbatim.
7. Dependence on Conjecture 2.3: None. Only non-negativity sigma_t >= 0 and continuity on [0, T] from Theorem 2.2 are used.

## 4. Verification status

This is an analytic stochastic-analysis proof independently verified line by line in the gate review (GATE.md, verdict PASS, 29 December 2026). There is no Lean 4 formalization yet, because the stochastic Fubini theorem, Girsanov's theorem, and the Dambis-Dubins-Schwarz theorem are beyond current Mathlib. The editorial indexing typo noted in the gate review (restricting the stopping-time sequence in Step 2 to integers n > sigma_0 rather than n >= 1) has been applied above. No human expert has reviewed this result.

## 5. References

- Sepp, A. and Rakhmonov, P. (2026). Rough log-normal stochastic volatility with quadratic drift: second-moment stability and the martingale property under positive correlation. arXiv:2611.32791v1.
- Abi Jaber, E., Larsson, M. and Pulido, S. (2019). Affine Volterra processes. Annals of Applied Probability 29(5), 3155-3200.
- Bondi, A. and Pulido, S. (2026). Feller's test for explosions of stochastic Volterra equations. Electronic Journal of Probability 31, 1-41 (arXiv:2406.13537).
- Guyon, J., Jeannin, T. and Jourdain, B. (2026). The martingale property in Volterra volatility models. arXiv:2610.32684.
- Revuz, D. and Yor, M. (1999). Continuous Martingales and Brownian Motion. Springer, 3rd ed. (Theorem V.1.6).
- Veraar, M. (2012). The stochastic Fubini theorem revisited. Stochastics 84(4), 543-551 (Theorem 2.2).
