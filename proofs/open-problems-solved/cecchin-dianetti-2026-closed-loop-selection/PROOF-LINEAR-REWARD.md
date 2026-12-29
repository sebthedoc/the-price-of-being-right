
# Linear reward: the finite game's value differences do not follow the potential, for every tilt

Theorem T below is also proved in Lean (TILT.lean); section 9 says what the Lean statements cover and where the two arguments differ. The text of sections 0 to 7 is the paper proof and stands on its own. For negative y, the distance from the derivative of the value function and the identification of 2y with its values (sections 7.2 and 7.4) are a paper proof only: not checked in Lean and not independently read.

## 0. Game, potential, statement

### 0.1 The N-player game

N = M+1 players have states +1 and -1. A player pays the integral of a^2/2, where a >= 0 is its rate of switching, plus the final cost -x_i(T) f(mean state of the others), with f(m) = m + y and |y| < 1. Put theta = (1+y)/2, x_i = i/M, and g(n) = 2 f(1-2n) = 4(theta - n). Time t is the time to go. V_i and W_i are the values of a player in +1 and in -1 who sees i of the M others in -1. Z_i = W_i - V_i, p_i = max(Z_i,0), q_i = max(-Z_i,0), S = S_N = Z_0 + ... + Z_M. The system is

    V_i' = -q_i^2/2 + i p_{i-1} (V_{i-1} - V_i) + (M-i) q_i (V_{i+1} - V_i),
    W_i' = -p_i^2/2 + i p_i (W_{i-1} - W_i) + (M-i) q_{i+1} (W_{i+1} - W_i),
    V_i(0) = -g(x_i)/2,   W_i(0) = g(x_i)/2.

(A term with coefficient zero is absent.) The Nash system of all players is a finite system of differential equations with locally Lipschitz right side (the best rate is the positive part of the player's own value difference). Its values are bounded by the terminal costs (never move, or bound the cost from below), so it has exactly one solution, the solution is symmetric, and the verification theorem applies. It gives the unique Markov perfect equilibrium among Markov controls that are bounded measurable functions of time and state. Since |g| < 4, |V_i|, |W_i| <= 2 and |Z_i| <= 4.

### 0.2 The potential problem

Phi(n) = 2(1+y) n - 2 n^2, so Phi' = g. Minimise int_0^T [n a1^2 + (1-n) a0^2]/2 dt + Phi(n(T)) over rates a0, a1 >= 0, with n' = (1-n) a0 - n a1 and n(0) = n. Its value is u(n,T).

### 0.3 Theorem T

Let y be in (0,1) and T1 = 1/(2(1+y)) = 1/(4 theta). There are h0(y) > 0 and c(y) > 0 such that for every T = T1 + h with 0 < h <= h0(y),

    liminf_N S_N(T)/N >= 2y + c(y) h^4 = u(1,T) - u(0,T) + c(y) h^4.

For y in (-1,0) and T = 1/(2(1+|y|)) + h with 0 < h <= h0(|y|),

    limsup_N S_N(T)/N <= 2y - c(|y|) h^4 = u(1,T) - u(0,T) - c(|y|) h^4.

h0 and c can be taken uniform for |y| in a compact subset of (0,1). Consequently, in both cases,

    int_0^1 |Z_{floor(nN)}(T) - du/dn (n,T)| dn >= c h^4 - o(1)   as N -> infinity.

Not claimed: anything at y = 0 (there S_N = 0 = u(1,T) - u(0,T) by symmetry); explicit h0 or c from this text (section 9 gives those of the Lean proof); uniformity as y tends to 0 or to 1; longer horizons; a statement about the paths of the players.

### 0.4 Conventions

Until section 7, y is fixed in (0,1), so theta is in (1/2,1). Put t0 = T1 - h and T = T1 + h, so T - t0 = 2h. M is large. Constants C, C2, c1 and the constants in O(h^j) may depend on y and are independent of h and M. o_M(1) is a quantity that tends to 0 as M -> infinity at fixed h, uniformly in the site and in t where these occur. C_h may also depend on h. "h small" means h <= h0(y). The errors O(h^j) and o_M(1) are always written separately.

## 1. Smooth comparison, the time up to t0, and a barrier

### 1.1 The smooth branch

Left of theta (x <= theta) let r in [0,theta] solve x = r(1+2td)^2 with d = theta - r >= 0, and put

    V* = -2d,   W* = -2d + 4d/(1+2td),   Z* = 4d/(1+2td) >= 0.

Right of theta use the reflection (x, theta, V, W) -> (1-x, 1-theta, W, V), which maps the data and the discrete system to themselves. With d' = r - theta >= 0 and 1 - x = (1-r)(1+2td')^2,

    V* = -2d' + 4d'/(1+2td'),   W* = -2d',   Z* = -4d'/(1+2td') <= 0.

With p* = max(Z*,0), q* = max(-Z*,0) these solve

    V_t + (x p* - (1-x) q*) V_x = -q*^2/2,     W_t + (x p* - (1-x) q*) W_x = -p*^2/2.

On the left this is checked along x = r(1+2td)^2: dx/dt = 4rd(1+2td) = x p*, V* is constant, and dW*/dt = -8d^2/(1+2td)^2 = -p*^2/2. The right side follows by reflection. The data at t = 0 are the data of 0.1. Expanding,

    theta - x = (1 - 4 t theta) d + (4t - 4t^2 theta) d^2 + 4 t^2 d^3,                        (1)
    x - theta = (1 - 4t(1-theta)) d' + (4t - 4t^2(1-theta)) d'^2 + 4 t^2 d'^3,

and dx/dr = (1+2td)(1 - 4t theta + 6td) on the left. Also

    V* + W* = -8 t d^2/(1+2td) on the left,   -8 t d'^2/(1+2td') on the right.

Right side. For h small, h < (2 theta - 1)/(4 theta (1-theta)), so 4t(1-theta) < 1 for all t <= T. The right branch is therefore smooth and monotone on all of [theta,1] for t <= T, with 1 - 4t(1-theta) bounded below.

Left side up to t0. For t <= t0, 4t theta <= 1 - 4 theta h < 1, so r -> x is increasing and V*, W* are defined on [0,theta]. Hence for t <= t0 the branch is defined on [0,1], Lipschitz and smooth on each side of theta, with |Z*| >= c_h |x - theta|.

Left side after t0. For t in [t0,T] and theta - x > 0, the right side of (1) is a convex function F of d >= 0 with F(0) = 0 and F(theta) = theta. So F(d) = theta - x has exactly one positive root d <= theta, and F'(d) >= F(d)/d > 0 there. So the left branch is smooth, with derivatives bounded at fixed h, on theta - x >= c h^2 for any fixed c > 0.

### 1.2 Up to time t0

The sampled values V*(x_i), W*(x_i) satisfy the system with a residual whose size is O_h(1/M) and whose total variation in i is also O_h(1/M): away from theta the residual is a smooth coefficient over M plus O_h(1/M^2), and at the O_h(1) sites near theta the speeds are O_h(1/M). The errors satisfy the system with the actual nonnegative rates applied to them, plus the rate differences applied to sampled first differences, plus the source differences, minus the residual. A rate difference is bounded by the value errors and multiplies i or M-i times a sampled difference, which is bounded by C_h; a source difference is bounded by C times the value error. The maximum principle and Gronwall give

    max_i |V_i - V*(x_i)| + |W_i - W*(x_i)| <= C_h/M   on [0,t0].

Gradients. Put a_i = V_{i+1} - V_i (0 <= i < M) and b_i = W_{i-1} - W_i (1 <= i <= M). Differencing the system,

    a_i' = -[(i+1)p_i + (M-i)q_i] a_i + i p_{i-1} a_{i-1} + (M-i-1) q_{i+1} a_{i+1} + (q_i^2 - q_{i+1}^2)/2,
    b_i' = -[i p_i + (M-i+1) q_i] b_i + (i-1) p_{i-1} b_{i-1} + (M-i) q_{i+1} b_{i+1} + (p_i^2 - p_{i-1}^2)/2.      (2)

The homogeneous parts are forward equations of jump processes: from i to the right at rate (i+1)p_i for a and i p_i for b, to the left at rate (M-i)q_i and (M-i+1)q_i. A jump out of the index range is killing. So they do not increase the sum of absolute values. Also

    Z_{i+1} - Z_i = -(a_i + b_{i+1}),
    (q_i^2 - q_{i+1}^2)/2 = -(q_i + q_{i+1}) s_i (a_i + b_{i+1})/2,
    (p_i^2 - p_{i-1}^2)/2 = -(p_i + p_{i-1}) sigma_i (a_{i-1} + b_i)/2,                            (3)

with s_i, sigma_i in [0,1] measurable in t.

Global bound. At t = 0, a_i = b_{i+1} = 2/M, so the sum of |a_i| + |b_i| over all sites is 4. Since p, q <= 4, the sources add at most 8 times this sum to its derivative. So it is at most 4 e^{8t}: it is bounded on [0,T].

Gradient errors. Let alpha = a - a*, beta = b - b*, where a*, b* are the differences of the sampled values. In the equations for alpha, beta keep the actual transport. For the a row the difference of the two transports applied to a* is a sum of first differences of (i+1)(p_i - p*_i) a*_i and (M-i)(q_i - q*_i) a*_i (the b row is the same with shifted indices). M a* is bounded with bounded variation and |p - p*| <= C_h/M, so the sum norm of this term is at most C_h [1/M + TV(p - p*) + TV(q - q*)], TV the total variation in i. Where |x - theta| > C_h/M the signs of Z and Z* agree, so there the increments of p - p* and q - q* are zero or equal to increments of Z - Z*, which are bounded by |alpha_i| + |beta_{i+1}|. The other O_h(1) edges contribute O_h(1/M). The source differences obey the same bound (use (q_i + q_{i+1})(q_i - q_{i+1}) and split the difference into the two factors, with the global bound), and the differenced residual is O_h(1/M) in sum norm. The initial error is zero. Gronwall gives

    sum_i (|alpha_i| + |beta_i|) <= C_h/M   on [0,t0].

### 1.3 A two-sided barrier after t0, and the windows

Let

    L = max(4, 2 theta/(2 theta - 1)),  Gamma = 12 L^2,  Lambda = (36 L)^2,
    D(x) = |x - theta| + Lambda h^2,    H(x,t) = L sqrt(D(x)) + Gamma (t - t0).

Claim: |V_i|, |W_i| <= H(x_i,t) on [t0,T] for M large. Hence p_i, q_i <= 2H <= 4L sqrt(D(x_i)).

Proof. Gamma (t - t0) <= 24 L^2 h, and L sqrt(D) >= L sqrt(Lambda) h = 36 L^2 h, so H <= 2L sqrt(D).

At t0 the bound is strict with a margin that is positive at fixed h, so it holds for the true values when M is large. Left of theta, |V*|, |W*| <= 2d. By (1), since 1 - 4 t0 theta > 0, theta - x >= 4 t0 (1 - t0 theta) d^2, and 4 t0 (1 - t0 theta) tends to 3/(4 theta) > 0.7. So 2d <= 2.4 sqrt(theta - x), and L >= 4. Right of theta, |V*|, |W*| <= 2d', and x - theta >= (1 - 4 t0 (1-theta)) d' >= ((2 theta - 1)/theta) d'. So 2d' <= (2 theta/(2 theta - 1))(x - theta) <= L sqrt(x - theta), because x - theta <= 1.

Suppose t in (t0,T] is the first time of contact, say V_i = H or V_i = -H. All values are still within their barriers. A jump to a neighbour j has a nonnegative rate and contributes rate times (V_j - V_i). If V_i = H this is at most the rate times the positive part of H_j - H_i; if V_i = -H it is at least minus that. H grows towards a neighbour by at most L/(2M sqrt(D_i)). The rate to the left is at most M x_i p_{i-1} and to the right at most M (1-x_i) q_i, and p_{i-1}, q_i <= 4L sqrt(D_i) (1 + o_M(1)). So the two jumps together contribute at most 2 L^2 x_i + 2 L^2 (1-x_i) + o_M(1) = 2 L^2 + o_M(1). The source -q_i^2/2 lies between -8 L^2 D and 0, and D <= 1. So V_i' <= 2 L^2 + o_M(1) < Gamma in the first case and V_i' >= -10 L^2 - o_M(1) > -Gamma in the second. Neither allows a first contact. The equation for W_i is the same with rates built from p_i and q_{i+1}. QED

Windows. Let K = (200 L)^2 and

    J = {i: |x_i - theta| <= K h^2},   I+ = {i: |x_i - theta| <= 3K h^2/4},   I = {i: |x_i - theta| <= K h^2/2}.

For h small, K h^2 < min(theta, 1-theta)/2, so these are sets of consecutive interior sites. Write J = {j-,...,j+} and I = {j0,...,j1}. On J and at the sites next to it, D <= 2 K h^2 for M large, so p_i, q_i <= r h with r = 4L sqrt(2K) = 800 sqrt(2) L^2.

## 2. The branch stays accurate away from theta

Let m be a fixed integer. Then for |x_i - theta| >= K h^2/2 - m/M and t in [t0,T],

    |V_i - V*(x_i)|, |W_i - W*(x_i)| <= C_h/M.                                                 (4)

Proof. By 1.1 both branches are smooth, with derivatives bounded at fixed h, on |x - theta| >= K h^2/8 for t in [t0,T] (the left branch on theta - x >= K h^2/8). Call the sites with |x_i - theta| >= K h^2/4 exterior. For M large the neighbours of an exterior site lie in |x - theta| >= K h^2/8, where the sampled branch is defined, and the residual at an exterior site is at most C_h/M. Let E_i = max(|V_i - V*(x_i)|, |W_i - W*(x_i)|), defined on |x_i - theta| >= K h^2/8; E_i <= 4. At exterior sites the upper derivative of E_i is at most the actual transport applied to E, plus C_h (E_{i-1} + E_i + E_{i+1}), plus C_h/M.

Let l(x) = min(max(|x - theta| - K h^2/4, 0), K h^2/4) and

    Psi_i(t) = exp(C'(t - t0)) [ C'/M + 10 exp( M (2 r h (t - t0) - l(x_i)) ) ].

Where l(x_i) = 0 one has Psi_i >= 10 > E_i. At t0, E_i <= C_h/M <= Psi_i for C' large, by 1.2. Take a site with l(x_i) > 0. If l has the same value at both neighbours, the transport applied to Psi vanishes. If not, |x_i - theta| lies in [K h^2/4, K h^2/2] up to 1/M, where the rates p, q are at most r h; M |l(x_j) - l(x_i)| <= 1 for a neighbour j; so the transport applied to Psi is at most (e-1) r h M [x_i + (1-x_i)] times the exponential part of Psi_i, which is less than its time derivative 2 r h M times that part. The neighbour values of Psi are at most e Psi_i, so the terms C_h (...) + C_h/M are covered by C' Psi_i with C' large, depending on h. Hence Psi is a supersolution and E <= Psi at the exterior sites.

Where |x_i - theta| >= K h^2/2 - m/M one has M l(x_i) >= M K h^2/4 - m, and 2 r h (t - t0) <= 4 r h^2. Since 4r = 3200 sqrt(2) L^2 < 10000 L^2 = K/4, the exponential in Psi_i is exponentially small in M. QED

Consequences, for M large and t in [t0,T]. Sites with |x_i - theta| >= K h^2/2 - m/M are called far.

(a) At far sites left of theta, Z*(x_i) is bounded below at fixed h, so Z_i > 0 and q_i = 0. At far sites right of theta, Z_i < 0 and p_i = 0. In particular q_0 = 0 and p_{M-1} = p_M = 0.

(b) At far sites a_i, a_{i-1}, b_i, b_{i+1} (those that exist) are O_h(1/M).

(c) S_N(t0)/N -> 2y. Indeed Z* solves Z_t + d/dx [x p*^2/2 + (1-x) q*^2/2] = 0 with continuous flux that vanishes at x = 0 and x = 1, so int_0^1 Z*(x,t) dx = int_0^1 g = 4 theta - 2 = 2y. By 1.2, S_N(t0)/N tends to the integral of Z*(x,t0).

## 3. One transport for both gradients

Let T_J be the forward operator of the a row of (2) restricted to J, with killing on leaving J:

    (T_J f)_i = -[(i+1)p_i + (M-i)q_i] f_i + i p_{i-1} f_{i-1} + (M-i-1) q_{i+1} f_{i+1},

where f_{j- - 1} = f_{j+ + 1} = 0. The rates are those of the true solution. Let A and B solve f' = T_J f on J from t0 with

    A_i(t0) = a*_i = V*(x_{i+1}) - V*(x_i),    B_i(t0) = R_i a*_i,    R_i = -W*_x/V*_x at (x_i,t0).

On the left R = 2/(1+2 t0 d)^2 - 1. On the right R = 1/(2/(1+2 t0 d')^2 - 1). On J one has d <= C h on the left (by (1)) and d' <= C h^2 on the right. So 1 - C h <= R <= 1 on the left and 1 <= R <= 1 + C h^2 on the right. V* is increasing on J on both sides (V* = -2d with d decreasing in x; dV*/dd' > 0 for small d'), so a*_i >= 0 and B_i(t0) >= 0. The differences b*_i = W*(x_{i-1}) - W*(x_i) equal R_i a*_i up to an error that is O_h(1/M) in sum norm over J. Telescoping,

    sum_J A(t0) = V*(x_{j+ + 1}) - V*(x_{j-}) <= C2 h,

since -V*(x_{j-}) = 2 d(x_{j-}) <= C h and V*(x_{j+ + 1}) <= C h^2. Since T_J is a transport, A, B >= 0, their sums do not increase, and A_i <= C2 h for all i and t.

Lemma 1. Uniformly on [t0,T], sum over I+ of (|a_i - A_i| + |b_i - B_i|) <= C h^3 + o_M(1).

Proof. For i in J,

    (b row of (2) without its source) - (T_J b)_i = (p_i - q_i) b_i - p_{i-1} b_{i-1} + q_{i+1} b_{i+1},

apart from the terms with a neighbour outside J. No factor M appears. With (3), on J

    (a,b)' = (T_J a, T_J b) + N_J (a,b) + F.

N_J collects the difference just written and the source terms that involve sites of J. All p, q there are at most r h, so N_J couples equal or neighbouring sites and has sum norm (largest column sum) at most 5 r h. F collects all terms with a site outside J. Its coefficients s_i, sigma_i are only measurable in t; solutions of this linear system are understood and unique in the sense of Caratheodory.

Split (a,b) = w0 + w, where w0' = (T_J + N_J) w0 with w0(t0) = (a,b)(t0), and w' = (T_J + N_J) w + F with w(t0) = 0.

The unforced part. By 1.2, (a,b)(t0) differs from (a*,b*) by at most C_h/M in sum norm, so its sum norm is O(h) + o_M(1), and it differs from (A,B)(t0) by o_M(1). Over a time 2h the sum norm of w0 grows at most by the factor exp(10 r h^2), so it stays O(h) + o_M(1). The difference z = w0 - (A,B) solves z' = (T_J z) + N_J w0 (with T_J acting on each row), so

    ||z(t)|| <= o_M(1) + 2h . 5 r h . (O(h) + o_M(1)) = O(h^3) + o_M(1).

The forced part. F is nonzero only at the two end sites of J. At j- it consists of j- p_{j- - 1} a_{j- - 1} in the a row, (j- - 1) p_{j- - 1} b_{j- - 1} in the b row, and the b source term with a_{j- - 1}. At j+ it consists of (M-j+ - 1) q_{j+ + 1} a_{j+ + 1} in the a row, (M-j+) q_{j+ + 1} b_{j+ + 1} in the b row, and the a source term with b_{j+ + 1}. By the global bound of 1.2 each end forcing has sum norm at most C M. Split w = w- + w+ according to the end. For w- use the norm sum_J exp(i - j-) (|a_i| + |b_i|). Jumps to the right cost at most (i+1) p_i (e-1) <= (e-1) r h M, jumps to the left help, N_J costs at most 5 e r h, and the weighted norm of the forcing is its plain norm. Over a time 2h the weighted norm of w- is therefore at most C M h exp(3.5 r h^2 M + 1) for h small. On I+ one has i - j- >= K h^2 M/4 - 2. So

    sum over I+ of |w-| <= C M h exp( 3.5 r h^2 M + 3 - K h^2 M/4 ).

This tends to 0, because K/4 = 10000 L^2 and 3.5 r < 4000 L^2. For w+ use the weight exp(j+ - i); now jumps to the left cost, with (M-i) q_i <= r h M, and the same bound follows. QED

The split of A. Take rho in (0,1]. Write A = A_s + A_l by starting sites at t0: A_l starts from the sites with x_{i+1} <= theta and d(x_{i+1}) >= rho h, and A_s from all others (d is taken at time t0). Then, for all t in [t0,T],

    sum A_s <= 2 rho h + C h^2 + o_M(1),
    0 <= B <= (1 + C h^2) A - rho h A_l   (at every site),
    sum |A - B| <= C h^2 + o_M(1).                                                            (5)

Proof. The sites of A_l are a block at the lower end of J, since d decreases in x. Let i0 be the first site not in it. The data of A_s telescope to V*(x_{j+ + 1}) - V*(x_{i0}). Here V*(x_{j+ + 1}) <= C h^2, and either x_{i0} > theta, where V* >= 0, or -V*(x_{i0}) = 2 d(x_{i0}) <= 2 rho h + C_h/M. Since sums do not increase, this gives the first line. On a starting site of A_l, d(x_i) >= d(x_{i+1}) >= rho h. For h small 2 t0 = 1/(2 theta) - 2h >= 1/2, so v = 2 t0 rho h >= rho h/2 and R_i <= 2/(1+v)^2 - 1 <= 1 - 2v <= 1 - rho h. On all other sites R_i <= 1 + C h^2. So B(t0) <= (1 + C h^2) A(t0) - rho h A_l(t0), and T_J preserves this inequality. The third line follows from |R - 1| <= C h and the sum of a*. QED

## 4. The second transport coefficient is small

Lemma 2. For i in {j0 - 1,...,j1}, uniformly on [t0,T],

    q_i <= C h^2 + o_M(1),     p_i = -2 V_i - a_i + O(h^2) + o_M(1).

Proof. All sites used lie in I+ for M large. Put Sig_i = V_{i+1} + W_i. Then Sig_i - Sig_{i-1} = a_i - b_i. By Lemma 1 and (5) the variation of Sig over {j0 - 1,...,j1} is at most sum over I of (|a - A| + |b - B| + |A - B|) <= C h^2 + o_M(1). The site j1 is far and right of theta, so by (4) with m = 2,

    Sig_{j1} = V*(x_{j1+1}) + W*(x_{j1}) + O_h(1/M) = -8 t d'^2/(1+2td') + o_M(1) = O(h^4) + o_M(1).

Hence Sig_i = O(h^2) + o_M(1) on the whole range. Also V_{j1+1} = V*(x_{j1+1}) + o_M(1) = O(h^2) + o_M(1). For i in the range,

    V_{j1+1} - V_{i+1} = sum_{k=i+1}^{j1} A_k + sum_{k=i+1}^{j1} (a_k - A_k) >= - sum over I+ of |a - A| >= -C h^3 - o_M(1),

so V_{i+1} <= C h^2 + o_M(1). Lemma 1 and A >= 0 also give a_i >= -C h^3 - o_M(1). Now Z_i = Sig_i - 2 V_{i+1} + a_i >= -C h^2 - o_M(1), which bounds q_i. And p_i = Z_i + q_i = Sig_i - 2 V_i - a_i + q_i = -2 V_i - a_i + O(h^2) + o_M(1). QED

## 5. The squared gradients do not vanish

Lemma 3. There is c1 > 0, depending only on y, such that for all small h

    liminf_M h^{-3} int_{t0}^{T} sum_I A_i^2 dt >= c1.

Proof. Put s = (t - T1)/h in [-1,1], X = (x - theta)/h^2, e = 1/(M h^2) (the mesh in X), and u_i = -2 V_i/h. On the sites {j0 - 1,...,j1+1}:

(i) |u_i| <= C, by the barrier of 1.3.

(ii) u_{i} >= -C h - o_M(1) for i in {j0,...,j1+1}, since V_i <= C h^2 + o_M(1) (proof of Lemma 2).

(iii) The total variation of u is bounded: |u_i - u_{i-1}| = 2 |a_{i-1}|/h, and the sum of |a| over I+ is at most C h + o_M(1) (sum of A and Lemma 1).

The grid equation. Since d/ds = h d/dt, du_i/ds = -2 V_i' = q_i^2 + 2 i p_{i-1} a_{i-1} - 2 (M-i) q_i a_i. For i in I one has a_{i-1} = -h (u_i - u_{i-1})/2, and by Lemma 2 at i-1,

    p_{i-1} = h (u_i + u_{i-1})/2 + delta,    |delta| <= C h^2 + o_M(1).

Also x_i = theta + O(h^2). Define

    eps_i = du_i/ds + (theta/(2e)) (u_i^2 - u_{i-1}^2).                                        (G)

Then

    sum_I e |eps_i| <= C h + o_M(1).

Indeed 2 i p_{i-1} a_{i-1} = -(x_i/(2e)) (u_i^2 - u_{i-1}^2) - x_i delta (u_i - u_{i-1})/(e h). Replacing x_i by theta costs at most C h^2 |u_i - u_{i-1}|/e, and the term with delta is at most (C h + o_M(1)) |u_i - u_{i-1}|/e. The last term of du_i/ds is at most 2M (C h^2 + o_M(1)) h |u_{i+1} - u_i|/2, which is (C h + o_M(1)) |u_{i+1} - u_i|/e; it is small without 1 - x_i being small. The errors o_M(1) are multiplied by 1/e = M h^2, but they multiply first differences of u. So after multiplying by e and summing they are o_M(1) times the total variation of u, which is bounded. Finally q_i^2 <= C h^4 + o_M(1) and e times the number of sites of I is about K. This proves the bound.

Test functions. Let w = theta^2/4, v1 = theta^2, v2 = 3 theta^2, and beta an even C^1 function >= 0 with support in [-w,w] and integral 1. For v = v1, v2 let eta_v be the function from 0 to 1 with eta_v'(z) = beta(z - v), and

    F_v(s) = e sum_I eta_v(u_i(s)),     Q_v(u) = theta int_0^u eta_v'(z) z dz.

Q_v(u) = 0 for u <= v - w and Q_v(u) = theta v for u >= v + w, since beta is even. By (G) and (theta/2)(u_i^2 - u_{i-1}^2) = theta int_{u_{i-1}}^{u_i} z dz, summing over i = j0,...,j1 and telescoping,

    F_v' = Q_v(u_{j0-1}) - Q_v(u_{j1}) + rho_v,
    rho_v = theta sum_I int_{u_{i-1}}^{u_i} (eta_v'(z) - eta_v'(u_i)) z dz + e sum_I eta_v'(u_i) eps_i,

so that |rho_v| <= C3 sum_I (u_i - u_{i-1})^2 + C h + o_M(1).

The two ends. The site j0 - 1 is far and left of theta, so by (4) u_{j0-1} = 4d/h + o_M(1). By (1), with 1 - 4t theta = -4 theta s h and D = d/h,

    -X = -4 theta s D + 4t(1 - t theta) D^2 + 4 t^2 h D^3.

Here -X >= K/2 >= 320000 and D is bounded by 1.1, so D is large (above 300), and u_{j0-1} > v2 + w. The site j1 is far and right of theta, where 0 <= V* <= 2d' <= C h^2, so u_{j1} = O(h) + o_M(1) < v1 - w for h small. Hence

    F_v' = theta v + rho_v.

The difference. Let G = F_{v2} - F_{v1}. Since eta_{v2} <= eta_{v1}, G <= 0 at all times. At s = -1, u_i = -2 V*(x_i)/h + o_M(1). Right of theta this is O(h) + o_M(1). Left of theta it is u = 4D with

    -X = theta u + 3 u^2/(64 theta) + O(h) =: phi(u) + O(h),

from (1), because 4 t0 (1 - t0 theta) = 3/(4 theta) + O(h). Let U solve phi(U) = K/2. Then U > v + w and

    F_v(-1) = int_0^U eta_v(u) phi'(u) du + O(h) + o_M(1)
            = K/2 - int beta(u - v) phi(u) du + O(h) + o_M(1)
            = K/2 - theta v - 3 (v^2 + m2)/(64 theta) + O(h) + o_M(1),

where m2 = int beta(z) z^2 dz. So

    G(-1) = -theta (v2 - v1) - 3 (v2^2 - v1^2)/(64 theta) + O(h) + o_M(1).

Integrate G' = theta (v2 - v1) + rho_{v2} - rho_{v1} over [-1,1] and use G(1) <= 0:

    int_{-1}^{1} (rho_{v1} - rho_{v2}) ds >= 2 theta (v2 - v1) + G(-1)
        = (v2 - v1) (theta - 3 (v1 + v2)/(64 theta)) + O(h) + o_M(1)
        = (13/8) theta^3 + O(h) + o_M(1).

Hence there is c > 0 with int_{-1}^{1} sum_I (u_i - u_{i-1})^2 ds >= c for h small and M large.

Back to A. (u_i - u_{i-1})^2 = 4 a_{i-1}^2/h^2 and ds = dt/h, so int_{t0}^{T} sum_{i in I} a_{i-1}^2 dt >= c h^3/4. The first term a_{j0-1}^2 is O_h(1/M^2) by (b), so int sum_I a^2 dt >= c h^3/4 - o_M(1). Finally |sum_I (a^2 - A^2)| <= (sum_I |a - A|) max (|a| + A) <= C h^4 + o_M(1), which integrates to C h^5 + o_M(1). QED

## 6. Production, and the proof for y in (0,1)

On [t0,T] let a = a_{j-1}, b = b_j and

    P_j = p_{j-1} a + p_j b - (p_{j-1}^2 - p_j^2)/2,   Q_j = q_{j-1} a + q_j b,   R_j = (q_{j-1}^2 - q_j^2)/2.

Summing the system over i, reindexing, and using q_0 = p_M = 0,

    S' = sum_{j=1}^M [ j P_j - (M-j+1)(Q_j + R_j) ].

Since Z = p - q, p q = 0 and Z_{j-1} - Z_j = a + b,

    P_j - Q_j - R_j = Z_{j-1} a + Z_j b - (Z_{j-1}^2 - Z_j^2)/2 = (a^2 - b^2)/2.              (6)

Terms left of I (j <= j0). The sites j-1, j are far and left of theta, so Q_j = R_j = 0 and P_j = (a^2 - b^2)/2 = O_h(M^-2). The sum of j P_j is O_h(1).

Terms right of I (j >= j1 + 1). The sites j-1, j are far and right of theta, so p vanishes there, P_j = 0, and by (6) the term is -(M-j+1)(Q_j + R_j) = (M-j+1)(a^2 - b^2)/2 = O_h(1/M). The sum is O_h(1).

So both outer sums are o_M(1) in S'/N.

Terms j0 < j <= j1. By (6),

    j P_j - (M-j+1)(Q_j + R_j) = j (a^2 - b^2)/2 + (2j - M - 1)(Q_j + R_j).

The weights w_j = (2j - M - 1)/N increase with j and equal 2 theta - 1 + O(h^2) + o_M(1) = y + O(h^2) + o_M(1), so they are positive and at most 1.

Q term. q <= C h^2 + o_M(1) (Lemma 2) and the negative parts of a, b have sums at most C h^3 + o_M(1) (Lemma 1 and A, B >= 0). So sum w_j Q_j >= -C h^5 - o_M(1).

R term. Summation by parts with positive increasing weights gives |sum w_j R_j| <= w_{j1} max q^2 <= C h^4 + o_M(1).

Squares. j/N = theta + O(h^2) + o_M(1), and the sum of a^2 + b^2 over I is O(h^2) + o_M(1), so replacing j/N by theta costs O(h^4) + o_M(1). Reindexing,

    sum_{j=j0+1}^{j1} (a_{j-1}^2 - b_j^2) = sum_I (a^2 - b^2) - a_{j1}^2 + b_{j0}^2,

and the two boundary squares are o_M(1) by (b). Replacing a, b by A, B costs O(h^4) + o_M(1). Hence

    S'/N >= theta sum_I (A^2 - B^2)/2 - C h^4 - o_M(1).

Sign of the gain. By (5), with k = 1 + C h^2 and A_l <= A,

    B^2 <= (k A - rho h A_l)^2 <= k^2 A^2 - 2 k rho h A A_l + rho^2 h^2 A A_l <= k^2 A^2 - rho h A A_l,

so A^2 - B^2 >= rho h A A_l - C h^2 A^2. Now A A_l = A^2 - A A_s, A_i <= C2 h, sum A_s <= 2 rho h + C h^2 + o_M(1), and sum_I A^2 <= C h^2. Therefore

    S'/N >= (theta rho h/2) [ sum_I A^2 - C2 h (2 rho h + C h^2) ] - C h^4 - o_M(1),

where C does not depend on rho in (0,1].

Conclusion. Integrate over [t0,T], of length 2h. Use Lemma 3 and (c):

    liminf_M ( S(T)/N - 2y ) >= (theta rho/2) (c1 - 4 C2 rho) h^4 - C h^5.

Take rho = min(1, c1/(8 C2)), which does not depend on h. The right side is at least (theta rho c1/4) h^4 - C h^5 >= c h^4 for h small, with c = theta rho c1/8. This is the inequality of Theorem T for the finite game.

## 7. The potential side, negative y, uniformity, and the distance in L1

### 7.1 The value function

A path that lowers n from n to m <= n satisfies -d sqrt(n)/dt <= sqrt(n) a1/2 (where sqrt(n) is not differentiable, use sqrt(n+eps) and let eps -> 0). So its running cost is at least 2 (sqrt(n) - sqrt(m))^2/T, with equality exactly for a0 = 0 and sqrt(n(t)) linear in t. Reflection gives 2 (sqrt(1-n) - sqrt(1-m))^2/T for m >= n. So u(n,T) = min over m in [0,1] of F(n,m), where

    F(n,m) = 2 (sqrt n - sqrt m)^2/T + Phi(m)   (m <= n),   2 (sqrt(1-n) - sqrt(1-m))^2/T + Phi(m)   (m >= n).

For y > 0, Phi >= 0 on [0,1], so u(0,T) = 0.

u(1,T) = 2y. F(1,1) = Phi(1) = 2y. With m = z^2 and w = 1 - z,

    F(1,z^2) - 2y = 2 w { w [1/T - (1+z)^2] + (1-y)(1+z) }.

At T = T1 the brace is (1-y)(2 - 3w) + 4 w^2 - w^3. It is positive on [0,1]: for w <= 2/3 both parts are nonnegative and they do not vanish together; for w > 2/3, 4w^2 - w^3 > 40/27 > 1 > (1-y)(3w - 2). So it has a positive minimum, the brace stays positive for T = T1 + h with h small, and u(1,T) = 2y.

u(.,T) is Lipschitz with constant 4. Phi is concave, hence the minimum of its tangent lines, whose slopes g are in [-4,4]. For a terminal cost s n + const with s >= 0, put p(t) = s/(1 + s (T-t)/2) at time t; then the cost of any path equals

    p(0) n(0) + const + int_0^T [ n (a1 - p)^2/2 + (1-n)(a0^2/2 + p a0) ] dt,

so the value is affine in n(0) with slope s/(1+sT/2). The case s < 0 follows by reflection. u is the minimum of these values over the tangent lines, hence 4-Lipschitz.

The minimiser. If u(.,T) is differentiable at n in (0,1) and m attains the minimum, then du/dn = dF/dn (n,m), which equals (2/T)(1 - sqrt(m/n)) for m <= n and -(2/T)(1 - sqrt((1-m)/(1-n))) for m >= n. This determines m. So for almost every n the minimising path is unique, and du/dn (n,T) is the difference of values that steers it.

### 7.2 Negative y

Exchanging the two states turns the reward m + y into m - y, sends Z_i to -Z_{M-i} and so S_N to -S_N. For the potential, Phi_y(1-m) = 2y + Phi_{-y}(m), so u_y(n,T) = 2y + u_{-y}(1-n,T). For y < 0 this gives u_y(1,T) - u_y(0,T) = 2y, and Theorem T for |y| gives limsup S_N(T)/N <= 2y - c h^4.

### 7.3 Uniformity

For y in [delta, 1-delta] with delta > 0, theta stays away from 1/2 and from 1, the constant L is bounded, and every constant and smallness condition used above can be chosen uniformly. So h0 and c are uniform.

### 7.4 The distance in L1

floor(nN) = i on [i/N, (i+1)/N), so int_0^1 Z_{floor(nN)}(T) dn = S_N(T)/N. By 7.1 and 7.2, int_0^1 du/dn (n,T) dn = u(1,T) - u(0,T) = 2y. So the integral of the absolute difference is at least |S_N(T)/N - 2y|, which is at least c h^4 - o(1). This ends the proof of Theorem T. QED

## 8. What is used

Standard facts used: existence and uniqueness for finite systems of differential equations (in the sense of Caratheodory for measurable coefficients), the maximum principle for cooperative linear systems, Gronwall, the verification theorem for finite state control.


## 9. The Lean proof

Files: TILT.lean (sha256 fde1c899d6812cabdfc551428f0758f36ebc0ff0931f82cb4667cf793dc3646b) on top of LIN.lean (62b7746c2f06c083bb6e3a3fe83c3e808365fec09ad60cc25d23a448faf46185) and LINNEW.lean (4635b9afd5c54371dc8f0862b936137f4eb3293e79f3a9ab86fdf7380e00ec24). The theorems use only propext, Classical.choice and Quot.sound, with no sorry and no native_decide.

For 0 < y < 1, T = 1/(2(1+y)) + h, L = max(4, 1 + 1/y) and

    0 < h <= min( (1-y)/(2 * 10^20 L^10), 1/(10^100 L^20) ),    c = 1/(10^28 L^6),

lin_tilt_at states: u(1,T) = 2y and u(0,T) = 0 are the least costs of the potential problem, and for all N >= N0 the Nash system has a solution, unique on [0,T], with S_N(T)/N >= 2y + c h^4 and with L1 distance of Z from du/dn at least c h^4. lin_tilt_uniform gives one h0 and c on y in [delta, 1-delta], also for the reward m - y in the average form. lin_tilt_neg gives, for -1 < y < 0, existence, uniqueness and S_N(T)/N <= 2y - c h^4. The L1 form for negative y is proved only on paper (7.2 and 7.4). N0 is not computed.

Not in Lean: the verification theorem, any process or path, uniqueness of the minimiser.

Differences from the text above. The windows are those of 1.3 and 2. Lemma 3 and the conclusion use no time integrals: the entropy G is differentiated, giving h G' >= 2 theta^3 - (10^6 L^2/h^2) sum a^2 - C h, and a function made of S/M, h^4 G and a linear term in t is shown to be monotone on [T1 - h, T1 + h]. The repairs of 2, 4 and the separate errors O(h) + o_M(1) are built in.
