# CARA liquidation game in continuous time (Schied and Zhang): the equilibrium is unique

Date: 27 December 2026. Status line: paper proof written by one AI session and read by a second AI session; recheck passed. Not machine-checked; no human referee. Some non-stochastic steps are checked in Lean 4 as separate statements with the stochastic facts as hypotheses (see "Lean"). The Lean file contains no game, equilibrium or Brownian motion; its version of the bounded-rates step is a one-path analogue; it does not verify the theorem. No priority is claimed.

## The question
Schied and Zhang, arXiv 1312.7360v5, p. 5, before Corollary 2.3: "It is an open question, however, whether there may be more than one Nash equilibrium for CARA utility maximization."

## Status search (27 December 2026): stated open by the authors (arXiv v5, 2015); we found no published solution
- arXiv v5 text read; two arXiv API queries (liquidation + exponential utility + Nash: no hits; CARA + market impact: nothing relevant).
- OpenAlex: 39 citing works of the arXiv/journal record, titles filtered for uniqueness, CARA, risk aversion, Nash. None claims this.
- Zenodo: no hits. Five web searches: no solution found.
- Second search (second AI session): 39 OpenAlex citing works, titles and abstracts scanned; 11 arXiv full texts searched for the question; web searches including one restricted to SSRN. Nothing settles it.
- Not done: published journal text not compared (no open copy found); most citing works not read in full; Semantic Scholar refused (429); no full SSRN search.

## Proven

### Theorem
n >= 1 agents, horizon T, lambda > 0, gamma >= 0, sigma >= 0, risk aversions alpha_i >= 0 (they may differ), initial positions x_i, deterministic continuous drift b, W an (F_t)-Brownian motion, where (F_t) is the filtration to which the strategies are adapted (it may be larger than the filtration of W). Strategies as in the paper: adapted, absolutely continuous, rate square integrable, position bounded by a constant, position 0 at T. Then every Nash equilibrium for CARA utility equals, almost surely and at all times, the deterministic equilibrium of Theorem 2.2. With Corollary 2.3 (existence): there is exactly one.

### Notation
u_i = rate of agent i, X = sum_j X_j, U = sum_j u_j, x = sum x_j, B(t) = int_0^t b. Integrating the unaffected price by parts, the cost of agent i (minus revenue, without the constant -x_i S_0) is

    C_i = int u_i (gamma (X - x) + lambda U) ds - sigma int X_i dW - int b X_i ds,

additive over time intervals. CE_i(t) = (1/alpha_i) log E_t exp(alpha_i C_i^{t,T}) (for alpha_i = 0: E_t C_i^{t,T}). P_i is the measure with density exp(alpha_i C_i)/E exp(alpha_i C_i) (P_i = P if alpha_i = 0), E^i its expectation. K denotes a constant that may depend on the equilibrium, never on t or omega. Put

    delta_i = u_i + X_i/(T-t),   Delta = sum delta_i = U + X/(T-t).

Since d(X^2/(T-s)) = [2XU/(T-s) + X^2/(T-s)^2] ds and X(s)^2/(T-s) <= int_s^T U^2 -> 0,

    int_t^T Delta^2 = int_t^T U^2 - X(t)^2/(T-t),          (I)

and the same for (delta_i, u_i, X_i).

Conditional optimality. For every t and every admissible Y_i equal to X_i up to t, CE_i(t; X_i) <= CE_i(t; Y_i) a.s. (else paste Y_i on the F_t-event where it is better; the time-0 value strictly improves).

### Step 1. Both sides of the value, from the sum of the costs
Upper bound. Let Y_i sell X_i(t) at constant speed on [t,T]; this is admissible. The others' rates integrate to -(X(t)-X_i(t)), so

    C_i^{t,T}(Y_i) = lambda X_i(t) X(t)/(T-t) + (bounded) - sigma int Y_i dW.

Hence CE_i(t) <= CE_i(t; Y_i) <= lambda X_i(t)X(t)/(T-t) + K.

Lower bound. Jensen: CE_i(t) >= E_t C_i^{t,T}. In the sum, gamma int U (X-x) is a total derivative and bounded, and E_t int X dW = 0, so by (I)

    sum_i CE_i(t) >= E_t sum_i C_i^{t,T} >= lambda E_t int_t^T U^2 - K
                   = lambda X(t)^2/(T-t) + lambda E_t int_t^T Delta^2 - K.

Integrability: at an equilibrium the constant-speed strategy gives a finite value, so each C_i^+ is integrable. The sum of the costs is lambda int U^2 - sigma int X dW + (bounded), so lambda int U^2 <= sum C_j^+ + sigma |int X dW| + K and E int U^2 < infinity. The negative part follows from C_i >= sum_j C_j - sum_{j != i} C_j^+, so every C_i is integrable. The sum of the upper bounds is lambda X(t)^2/(T-t) + K. Therefore, for all t:

- (a) e_i(t) := CE_i(t) - lambda X_i(t)X(t)/(T-t) is bounded: |e_i| <= K;
- (b) E_t int_t^T Delta^2 <= K.

### Step 2. Each agent is close to "constant speed", under its own measure
Let h = Y_i - X_i with Y_i from Step 1, v = h', h(t) = h(T) = 0. Then C_i(X_i + h) - C_i(X_i) = D + lambda Q with D linear in h and Q = int_t^T v^2 (the term gamma int v h vanishes). Optimality at X_i + s h gives E^i_t [(exp(alpha_i (sD + s^2 lambda Q)) - 1)/s] >= 0. The quotient decreases to alpha_i D as s -> 0 (convexity), so E^i_t D >= 0. Jensen:

    CE_i(t;Y_i) - CE_i(t) = (1/alpha_i) log E^i_t exp(alpha_i (D + lambda Q)) >= lambda E^i_t Q

(directly for alpha_i = 0). The left side is at most K by Step 1 and (a). By (I), Q = int_t^T (u_i + X_i(t)/(T-t))^2 = int_t^T delta_i^2. So

- (c) E^i_t int_t^T delta_i^2 <= K.

### Step 3. Bounded relative entropy
Let alpha_i > 0 and L(s) = E_s exp(alpha_i C_i). Then log(L(s)/L(t)) = alpha_i [int_t^s a - sigma int_t^s X_i dW + e_i(s) - e_i(t)], where

    a = lambda delta_i Delta + gamma u_i (X - x) - b X_i.

Take stopping times tau_m -> T that make the integrals bounded, and let H_m = E^i_t log(L(tau_m)/L(t)), the conditional relative entropy of P_i with respect to P on F_{tau_m}. It is finite. Bounds, uniform in m and t:

- e_i is bounded (a).
- From (b) and the energy inequality, E_t exp(k F) <= K for some k > 0, F = int_t^{tau_m} Delta^2. The entropy inequality gives E^i_t F <= (H_m + K)/k.
- lambda |delta_i Delta| <= lambda (delta_i^2/(4 eps) + eps Delta^2); use (c) and take eps = k/(2 alpha_i lambda).
- X_i(s)/(T-s) = X_i(t)/(T-t) + int_t^s delta_i/(T-r), so int_t^T |u_i| <= |X_i(t)| + 2 int_t^T |delta_i|. Hence the gamma term is bounded by (c).
- Under P_i, W has a drift theta with (1/2) E^i_t int_t^{tau_m} theta^2 <= H_m. Hence |E^i_t int X_i dW| = |E^i_t int X_i theta| <= K sqrt(H_m).

So H_m <= K + H_m/2 + K sqrt(H_m), whence H_m <= K. Consequences: E^i_t int_t^T theta^2 <= K, E^i_t int_t^T Delta^2 <= K, and |E^i_t (W_s - W_t)| <= K sqrt(s-t). (For alpha_i = 0, theta = 0.)

### Step 4. Every equilibrium has bounded trading rates
Put N_i = lambda (U + u_i) + gamma (X - X_i) + sigma W + B; it is in L^2(P_i x ds) by (c) and Step 3. Take s < s', A in F_s, e > 0 small and v = 1_A (1_[s,s+e] - 1_[s',s'+e]) / e, so int_0^T v = 0 and the deviation h = int v is admissible. (A general bounded v would not do: D contains int v (U+u_i), and E^i exp(alpha_i (sD + s^2 lambda Q)) need not be finite for it.) For this v, int v (U + u_i) and int v (X - X_i) are built from increments of bounded positions, so |D| <= K/e + K sup|W|. Under P_i, W = B^i + int theta with B^i a Brownian motion and E^i_t int_t^T theta^2 <= K (Step 3). By the energy inequality E^i exp(k int theta^2) < infinity for some k > 0, and beta sqrt(T F) <= k F + beta^2 T/(4k), so sup|W| has all exponential moments under P_i. Hence E^i exp(c |D|) < infinity for every c, optimality applies to X_i + r h for both signs of r, and, as in Step 2, E^i D = 0, that is E^i int v N_i = 0. Letting e -> 0 at Lebesgue points gives E^i [1_A (N_i(s) - N_i(s'))] = 0 for a.e. s < s'. (For alpha_i = 0 this is immediate.)

Hence N_i is a P_i-martingale (a.e. in time). So (T-t) N_i(t) = E^i_t int_t^T N_i ds. Since int_t^T (U + u_i) = -(X + X_i)(t), this gives, with X_{-i} = X - X_i,

    lambda (delta_i + Delta)(t) = E^i_t avg_{s in [t,T]} [ gamma (X_{-i}(s) - X_{-i}(t)) + sigma (W_s - W_t) + B(s) - B(t) ].     (II)

Positions are bounded, so by Step 3 the right side is bounded. Solving the n equations (the matrix I + J, J all ones, is invertible): every delta_i is bounded. Then |X_i(t)|/(T-t) <= K (1 + log(T/(T-t))), so |X_{-i}(s) - X_{-i}(t)| <= K sqrt(T-t) for s >= t. Put into (II): |delta_i(t)| <= K sqrt(T-t). Then int delta_i/(T-r) converges, so

    |X_i(t)| <= M (T-t),   |u_i| <= M.

### Step 5. Bounded equilibria are the deterministic one
Deterministic facts. Put h = T - t and S = sum_j X_j (b and the original total x are those of the given game). The equilibrium from state y in R^n at time t solves

    lambda (I+J) X'' + gamma (J-I) X' - diag(alpha_i sigma^2) X = -b (1,...,1),   X(t) = y,   X(T) = 0.

It is uniquely solvable for every t < T and y (Theorem 2.2 of the paper, b shifted). A restriction of a solution solves the problem from its own state, so u(s) = u*(s,X(s)) along it, and u*(t,y) = -A(t) y + a(t) is affine in y.

- Short horizon. Write X = y (T-s)/h + Z, Z(t) = Z(T) = 0. Then sup|Z'| <= h sup|Z''| and sup|Z| <= h^2 sup|Z''|/8. The equation gives sup|Z''| <= C (|y|/h + |y| + 1 + sup|Z'| + sup|Z|), hence for small h sup|Z''| <= 2C (|y|/h + |y| + 1), and u*(t,y) = -y/h + O(|y| + h). So A - I/h and a are bounded there.
- h >= h0. The shooting matrix is continuous in t and invertible, so A and a are bounded.
- Values. V*_i(t,y) = int_t^T l_i(X, u*) ds, with l_i(y,u) = u_i (gamma (sum y - x) + lambda sum u) - b y_i + alpha_i sigma^2 y_i^2 / 2, is quadratic in y, |V*_i| <= K (|y|^2/h + |y| + h) and d_y V*_i = O(|y|/h + 1).
- Any path. If |X| <= M (T-s), then along it dV*_i = -l_i(X,u*) ds + d_y V*_i . q ds, where q = u - u*(s,X), and V*_i -> 0 at T. So int l_i(X,u) = V*_i(0,x) + int rho_i with rho_i = l_i(X,u) - l_i(X,u*) + d_y V*_i . q. Since u* and d_y V*_i are bounded on the path, |rho_i| <= K |q| when q is bounded.

Put q = u - u*(t,X), bounded by Step 4. By the last point, along the equilibrium path

    C_i = V*_i(0,x) + int rho_i - (alpha_i sigma^2/2) int X_i^2 - sigma int X_i dW,   |rho_i| <= K |q|.

So P_i arises from the measure Q_i with density E(-alpha_i sigma int X_i dW) by the further density proportional to exp(alpha_i int rho_i), and W has P_i-drift theta_i = alpha_i (zeta_i - sigma X_i), zeta_i from the second change.

Suppose q = 0 on [tau,T] (true for tau = T). Let eta = ess sup |q| over [tau-h, tau]. The second density is a tilt by f with |f| <= alpha_i K h eta, so its relative entropy is at most K f_max^2 (second order), and therefore

    E^i_t int_t^tau zeta_i^2 <= K h^2 eta^2.          (III)

Let p_i = lambda (u_i + U) + gamma X_{-i} and r_i = p_i - p_i*(t,X), p* formed from u*. Then r = lambda (I+J) q. N_i being a P_i-martingale gives dp_i = (alpha_i sigma^2 X_i - alpha_i sigma zeta_i - b) dt + dM; along the deterministic flow dp* = (alpha_i sigma^2 X_i - b) dt, plus (d_y p*) q for the deviation. Since -(d_y p*) q = lambda (I+J) A q + bounded q,

    dr = [ r/(T-t) + G r - sigma (alpha_i zeta_i)_i ] dt + dM_i   (componentwise under P_i), G bounded.

Hence d((T-t) r_i) = (T-t)(...) dt + dM, and (T-tau) r(tau) = 0 (for tau = T because r is bounded). So

    r_i(t) = E^i_t int_t^tau (T-s)/(T-t) [ -(G r)_i + alpha_i sigma zeta_i ] ds.

By (III) and Cauchy-Schwarz, eta <= K h eta + K h^{3/2} eta. For h small (depending only on the equilibrium's constants) eta = 0. Stepping back in intervals of length h gives q = 0 on [0,T]. So u = u*(t,X), a linear ODE with X(0) = x: X is the deterministic equilibrium. QED

## Lean: parts only, the theorem is not formalised
File `lean/Main.lean` (namespace CARA), Lean 4.36.0, Mathlib v4.36.0. It compiles; no `sorry`, no new axiom; `#print axioms` gives only propext, Classical.choice, Quot.sound. Mathlib has no Ito integral or Girsanov theorem, so there is no game, no equilibrium and no Brownian motion in the file: every stochastic fact is a hypothesis.

| Lean theorem | What it states | What it assumes or leaves out |
|---|---|---|
| `sum_cost` | summed running cost = gamma U (X-x) + lambda U^2 | pointwise algebra |
| `hasDerivAt_cross` | derivative of lambda X_i X/(T-s) gives the product lambda delta_i Delta (Step 3) | derivatives of X_i, X given |
| `identity_I`, `identity_I_lim` | identity (I) on [a,b], b < T, and its limit b -> T when X(T) = 0 | one path; rate u with u, u^2 integrable |
| `value_two_sided` | Step 1: \|CE_i - line_i\| <= (n+1)K and lambda E D <= (n+1)K, with Jensen proved | time 0 only, unconditional, alpha_i > 0; assumes CE_i <= line_i + K and E(total cost) >= sum line + lambda E D - K (D stands for int Delta^2) |
| `gap_ge` | Step 2: optimality for s in (0,1] gives CE(deviation) >= lambda E Q | unconditional, alpha > 0, one measure; D assumed integrable (the text derives it) |
| `entropy_closes` | H <= K + H/2 + C sqrt H gives H <= 4K + 4C^2 | the inequality itself is not derived |
| `bounded_rates` | Step 4: \|X_i(t)\| <= M (T-t) and \|u_i\| <= M | assumes formula (II) at a.e. time, with the noise term O(sqrt(T-t)) (Step 3) and the gamma term bounded by any bound on the change of the others' positions; positions bounded. One-path analogue of Step 4: g is bounded by changes on the same path; in the random case g is a conditional mean and needs the bound over all future paths |
| `backward_zero` | Step 5: the contraction on short intervals gives q = 0 on [0,T] | assumes the contraction eta <= (K h + K h^{3/2}) eta, i.e. (III) and the equation for r |
| `short_horizon` | deterministic boundary value problem: X'(0) = -y/h + O(\|y\| + h) for small h | F of linear growth; existence, uniqueness, long horizons and the value functions V* are not covered |

Not in Lean: conditional expectations at times t > 0, the case alpha_i = 0 in Steps 1 and 2, the entropy and energy inequalities, the first-order condition and formula (II), the dynamics of r, the bound (III), the values V* and |rho_i| <= K |q|, and the final linear ODE argument.

## Computed
`check.py` (output `check.out`), a sanity check only: for 20 random parameter sets (n = 2 to 4, differing alpha_i) A(h) - I/h stayed bounded down to h = 0.003 (largest norm 4.14); the algebraic identity behind (I) and a in Step 3 holds on random inputs. No numerical search for equilibria was made. The proof does not rest on any computation.

## Open, and what is not covered
- Verification: read by one AI session besides the author. No human referee.
- Not covered: feedback (closed-loop) equilibria, random drift or other price processes, the infinite horizon (paper, Section 3), lambda = 0.
- Not covered: the analogous question of Luo and Schied for transient price impact (arXiv 1807.03813v2, Remark 2.5). The project's separate discrete-time result (proofs/open-problems-solved/luo-schied-cara-uniqueness) treats it with a common risk aversion; nothing here adds to it.
- The method uses that the sum of the costs is lambda int U^2 plus bounded and mean-zero terms. No claim for other impact models.
