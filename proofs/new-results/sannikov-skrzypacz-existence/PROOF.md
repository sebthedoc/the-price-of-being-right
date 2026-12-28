# Stationary linear equilibria exist in the Sannikov-Skrzypacz trading model with unequal traders: proof

Article: Y. Sannikov and A. Skrzypacz, "Dynamic Trading: Price Inertia and Front-Running", version of 7 December 2016. Page numbers are those of the copy at web.stanford.edu/~skrz/Dynamic_Trading.pdf (59 pages, opened 28 December 2026). The existence theorem (equations (15) and (16), the signs, the kernel and the eigenvalue conditions, including the never-trade matrices) is checked in Lean 4 with standard axioms only. Proposition 3 of the article, the step from these equations to an equilibrium, is cited, not formalised. The two-cost all-pairs statement is on paper only. Checked by a second AI agent; not refereed. The Lean proof ([`Main.lean`](Main.lean)) replaces degree theory by an integral argument. A floating point check, not a proof, is in [`check.py`](check.py).

## 1. In plain words

A few large traders who differ in how costly it is for them to hold an asset trade it continuously, each knowing that their orders move the price. The article writes down the equations of a linear equilibrium and solves them by computer, in closed form only in special cases. The result here: an equilibrium of this kind exists in every such market with at least three traders, every trader trades, and holdings move towards the efficient allocation.

## 2. The model, and what the article leaves open

N traders, holding cost b_i > 0, discount rate r > 0. Payoff (6), p. 8: E[r int e^{-rt} (-(b_i/2) X_i^2 + p_t q_i) dt]. In a truth-telling mechanism the price is p = PX and the vector of trading flows is q = QX, flows summing to zero (1'Q = 0). Q_i is row i of Q, Q^i column i, q_ii = Q_ii, p_i = P_i, E_ii the matrix with a single 1 at (i,i). The equations (p. 14):

    (15)  p_i Q_i + q_ii P = 2 (A_i Q^i)'
    (16)  r A_i + A_i Q + Q'A_i = (P'Q_i + Q_i'P)/2 - (b_i/2) E_ii,   A_i symmetric.

Proposition 3, p. 14: "Consider any solution (P, Q, k^i, A^i, i = 1, . . . N) of the system (15) and (16) such that p^i < 0 and q^ii >= 0 for all i = 1, . . . N, and the matrix Q is stable. [...] That is, (P, Q) is a stationary linear equilibrium." (k_i = tr(Sigma Sigma' A_i)/r, (16).)

What the article says about solving the system:

- p. 8: "we are mainly interested in the case when the risk coefficients b^i are not identical."
- p. 14: "We are interested primarily in non-degenerate equilibria (in which Q has no zeros, so all players trade with each other)".
- p. 15: "Unfortunately, the system of (15) and (16) (together with (17) if player N represents the fringe) in general cannot be solved in closed form. We can solve the equations numerically and provide several computed examples in Sections 4-6."
- p. 16: "We can solve two special cases explicitly." They are one large trader with a competitive fringe (Proposition 5) and identical risk coefficients (Proposition 12, p. 31).

So the article proves no existence statement for three or more large traders with different costs. It also prints no conjecture: the question "does a solution of (15), (16) with the properties of Proposition 3 exist" is the gap between Proposition 3 and the computed examples, not a problem the authors pose in those words.

Sign of "stable". Page 14 prints: "We call matrix Q stable if it has no eigenvalues with positive real parts." Inventories follow (12), p. 13, dX = Sigma dZ - Q X dt - Q^i y dt, and the stated purpose, E[e^{-rt} X_t^2] -> 0 on the equilibrium path, needs the condition on -Q: no eigenvalue of Q with negative real part (enough here). The solutions below have eigenvalues 0 and otherwise positive real parts.

## 3. Theorems

Let beta = (1/b_1, ..., 1/b_N)', B = sum 1/b_i, theta_i = 1/(b_i B), D = diag(b), J = 11', S = {v : 1'v = 0}.

Theorem A. For every N >= 3, all b_i > 0 and every r > 0, (15), (16) have a solution with p_i < 0, q_ii > 0, ker Q = span(beta), all other eigenvalues of Q with positive real part, and every never-trade matrix Q - Q^i Q_i/q_ii with eigenvalues of real part above -r/2. Hence (Proposition 3) a stationary linear equilibrium exists. Every trader trades (q_ii > 0), and inventories move to the efficient allocation, proportional to beta, where alone nobody trades.

Theorem B. If moreover the b_i take at most two values (groups of any sizes), there is such a solution that is symmetric within groups and has every off-diagonal entry of Q negative: all pairs trade (non-degenerate in the sense of p. 14). The never-trade bound is not part of Theorem B.

In both, ker Q = span(beta), P beta = -1/r and no entry of beta is zero, so the mechanism is acceptable and by Theorem 1 (p. 12) it comes from a profile of the conditional double auction.

Scaling. If (P,Q,A) solves (15), (16) with r = 1, then (P/r, rQ, A/r) solves them with discount rate r. All stated properties scale with it (P beta = -1 becomes -1/r, the bound -1/2 becomes -r/2). From here on r = 1.

## 4. Proof of Theorem A

The index i is dropped where no confusion arises: e = e_i, E = ee', q = q_ii, p = p_i.

### 4.0 The family

Unknowns x = (P,Q) in the affine space V given by Q beta = 0, 1'Q = 0, P beta = -1; dim V = N(N-1). For d in [0,1] put M = 1 - dQ and L(X) = X + (1-d)(Q'X + XQ) - d(1-d) Q'XQ, so that d L(X) = X - (1-d) M'XM. Define A_i by

(V) L(A_i) = sym(P'Q_i) - (b_i/2) M'E M,   sym(X) = (X + X')/2,

and, with H_i = (1-d)A_i - (d b_i/2)E, require

(F) q P v + p Q_i v = 2 Q^i' H_i M v for all v in S, all i.

At d = 0 this is (15), (16). At d = 1 it is the first order condition of a one-shot double auction. For 0 < d < 1 the family is used only as an algebraic homotopy; no claim is made that its solutions are equilibria of a discrete-time game.

Domain. Put T = Q(1+(1-d)Q)^{-1} and t_i = T_ii. Let U be the set of (d,x) in [0,1] x V with q_ii > 0; t_i > 0; sigma_d(mu) = 2 Re mu - d|mu|^2 > 0 for every eigenvalue mu of Q on S; rho_d(l) = 1 + 2(1-d) Re l - d(1-d)|l|^2 > 0 for every eigenvalue l of every Qt_i = Q - Q^i Q_i/q_ii. (sigma_d > 0 gives Re mu > 0, so T is defined.) U is open in [0,1] x V, jointly in (d,x): T, Qt_i and the two spectra depend continuously on (d,x) and all conditions are strict. U_d is its section; U_0 has the properties asked in Theorem A.

For d > 0, sigma_d > 0 means |1 - d mu| < 1 and rho_d > 0 means (1-d)|1 - dl|^2 < 1. The eigenvalues of L are 1 + (1-d)(nu+nu') - d(1-d) nu nu' with nu, nu' eigenvalues of Q (complex ones included, and nu = 0): for d > 0 this is (1 - (1-d)(1-d nu)(1-d nu'))/d with |1-d nu| <= 1, and for d = 0 it is 1 + nu + nu'. None vanishes. So (V) defines A_i continuously on U, and F is continuous on U with values in R^{N(N-1)}.

(F) holds identically along beta: (V) applied to beta gives (1+(1-d)Q') A_i beta = -(e + (1-d)Q_i')/2, so A_i beta = -e/2; then H_i beta = -e/2 and both sides of (F) equal -q. So at a zero (F) holds for all v in R^N, and at d = 0 it is (15).

### 4.1 Identities at a zero

Put G_i = A_i + (b_i/2)E, kappa_i = Q^i' G_i Q^i, R = (1+(1-d)Q)^{-1}. Note MR = 1 - T and 1 - (1-d)T = R.

(I1) (1+(1-d)Q') A_i e = -(b/2) M'e, hence A_i e = -(b/2)(1-T)'e. Indeed L(A)e = (1+(1-d)Q') Ae + (1-d) M'A Q^i. The right side of (V) applied to e is (qP' + pQ_i')/2 - (b/2) M'e (1-dq). By (F), qP' + pQ_i' = 2M'H Q^i, and M'HQ^i = (1-d)M'AQ^i - (db/2) q M'e. The terms in q cancel.

(I2) G_i e = (b/2) T'e, so e'G_i e = (b/2) t, and H_i e = -(b/2) R'e.

(I3) p q = -(b/2) t + (d b/2) q^2 - d(1-d) kappa. Take v = e in (F): 2pq = 2Q^i'H(e - dQ^i), where Q^i'He = -(b/2)(RQ)_ii = -(b/2) t and Q^i'HQ^i = (1-d) kappa - (b/2) q^2.

(L_d) With Qt = Qt_i and Mt = 1 - dQt = M + (d/q) Q^i Q_i:

    G_i + (1-d)(Qt'G_i + G_i Qt) - d(1-d) Qt'G_i Qt = (b t/(2q^2)) Q_i'Q_i.

By (V), L(G_i) = sym(u'Q_i) - (db/2) Q_i'Q_i with u = P + b e'. By (F), q u' = 2(1-d)M'G Q^i + (bdq - p) Q_i'. Expanding Mt'G Mt, the left side of (L_d) equals sym((u' - 2(1-d)M'GQ^i/q) Q_i) - (db/2 + d(1-d)kappa/q^2) Q_i'Q_i = (db/2 - p/q - d(1-d)kappa/q^2) Q_i'Q_i, and by (I3) the coefficient is bt/(2q^2).

### 4.2 The sum of surpluses

On U_d, (L_d) gives G_i >= 0: for d > 0 it reads G - (1-d)Mt'GMt = d (positive semidefinite) with sqrt(1-d) Mt stable in the discrete sense; for d = 0 it is a Lyapunov equation with all eigenvalues of Qt + 1/2 in the right half plane.

Let Phi = sum G_i, Phi_0 = (D - J/B)/2, Z = Phi_0 - Phi. The price terms in (V) cancel in the sum because sum Q_i = 0, so L(Phi) = (D - M'DM)/(2d) = sym(DQ) - (d/2) Q'DQ (the last form holds also at d = 0). With M'JM = J one gets L(Z) = M'(D - J/B)M/2, positive semidefinite by Cauchy-Schwarz (v'Dv >= (1'v)^2/B). The same two positivity facts give Z >= 0. So

    0 <= G_i <= Phi <= Phi_0.

(a) e'G_i e <= e'Phi_0 e gives t_i <= 1 - theta_i. (b) Cauchy-Schwarz for G_i >= 0 with (I2) gives b_i (Tv)_i^2/(2 t_i) <= v'G_i v. Summing over i, for v in S, sum b_i (Tv)_i^2/t_i <= 2 v'Phi v <= v'Dv. With c^2 = 1 - min theta_i < 1 and |v|_b^2 = v'Dv: |Tv|_b <= c|v|_b. T maps S into S and Q = (1 - (1-d)T)^{-1}T, so |Qv|_b <= c/(1-c) |v|_b, uniformly in d.

### 4.3 Signs and lower bounds

Let s = (TQ)_ii. From Q = T + (1-d)TQ, q = t + (1-d)s. From G >= 0 and (I2), kappa >= (b/2) s^2/t. By (I3), -pq >= (b/(2t))[t^2 - dtq^2 + d(1-d)s^2]. With q = t + (1-d)s the bracket is quadratic in s with minimum t^2(1-t)/(1-t+dt) (use (1-dt)(1-t+dt) = 1 - t + d(1-d)t^2; at d = 0, 1 the bound is immediate). Hence

    -p/q >= (bt/(2q^2)) (1-t)/(1-t+dt) >= b theta t/(2q^2) > 0.

So p_i < 0 at every zero in U, and |p_i| <= b_i because sum |p_j|/b_j = 1.

Now fix b; C, C' denote constants independent of d. The eigenvalues of L have modulus at least 1 (section 4.0: |1 - (1-d)(1-d nu)(1-d nu')| >= d, and Re(1+nu+nu') >= 1 at d = 0). Q is bounded, so L^{-1} is uniformly bounded (adjugate over determinant). Hence |G_i| <= C|Q_i| by the formula for L(G_i). By (I2) and G >= 0, |e'T|^2 <= (2/b)|G| t, and Q_i = e'T(1+(1-d)Q). So |Q_i|^2 <= C t |Q_i|, that is

    |Q_i| <= C t_i,  in particular q_ii <= C t_i.

The bound on -p/q gives t/q^2 <= C(-p/q). With |p| <= b this gives t <= Cq; with q <= Ct it gives -p >= 1/C'. So q_ii and t_i are comparable and -p_i is bounded away from 0.

### 4.4 No trader drops out (N >= 3)

Lemma. Along a sequence of zeros (d_k, x_k) in U the q_ii stay away from 0.

Pass to a subsequence with d_k -> d and x_k -> x. T, R = 1 - (1-d)T and L^{-1} are bounded, so A_i converge and (V), (F), (I1) to (I3) hold in the limit, with p_j < 0. Let Z' = {j : q_jj -> 0} (then t_j -> 0 and Q_j -> 0), T' the other traders, and suppose Z' is not empty.

T' empty: Q -> 0 and T -> 0. Then s = e'T Q^i = o(t), so q/t -> 1, and kappa <= |G||Q^i|^2 = o(t). By (I3), p_j -> -b_j/2. So -1 = P beta = -N/2, that is N = 2. Contradiction.

T' not empty: the rows Z' of the limit Q vanish and 1'Q = 0, so dim ker Q >= |Z'| + 1. Let Qv = 0. Then Mv = v, and (V) applied to v gives (1+(1-d)Q') A_j v = Q_j'(Pv)/2 - (b_j/2) v_j M'e_j. Multiply by e_j'R': since (QR)_jj = t_j and (MR)_jj = 1 - t_j, e_j'A_j v = [t_j Pv - b_j v_j (1 - t_j)]/2. By (I1), e_j'A_j v = -(b_j/2) v_j because Tv = 0. Hence t_j(Pv + b_j v_j) = 0. For j in T', t_j > 0, so v_j = c beta_j with c = -Pv. Then w = v - c beta is supported on Z' and Pw = 0. All p_j are non-zero, so such w form a space of dimension |Z'| - 1, and dim ker Q <= |Z'|. Contradiction.

### 4.5 The limit stays in U

By the lemma q_ii, t_i, -p_i stay away from 0. The kernel argument of 4.4 with Z' empty gives ker Q = span(beta).

sigma_d: let Qv = mu v, v in S (complex), mu != 0; in the limit |1 - d mu| <= 1. From the formula for L(Phi), v*Phi v rho_d(mu) = (v*Dv/2) sigma_d(mu), and rho_d(mu) = (1 - (1-d)|1-d mu|^2)/d >= 1 (at d = 0: 1 + 2 Re mu >= 1). If sigma_d(mu) = 0 then Phi v = 0, so G_i v = 0 and (Tv)_i = 0 for all i, so Qv = 0. Contradiction.

rho_d: let Qt_i v = l v with rho_d(l) = 0. Taking v* [.] v in (L_d): v*G_i v rho_d(l) = 0 = (bt/(2q^2))|Q_i v|^2. So Q_i v = 0 and Qv = Qt_i v = l v. Then l = 0, where rho_d = 1, or sigma_d(l) > 0, where rho_d(l) = 1 + (1-d) sigma_d(l) >= 1. Contradiction.

Hence the zero set {(d,x) in U : F(d,x) = 0} is compact. By the homotopy invariance of the Brouwer degree (general form: an open set in [0,1] x R^n with compact zero set), deg(F(d,.), U_d, 0) does not depend on d.

### 4.6 The static end, d = 1

H = -(b/2)E and (F) reads q(P + b e') + (p - bq) Q_i = 0 on S, hence on R^N. Here T = Q, rho_1 = 1.

At most one zero in U_1: p < 0 (4.3), so Q_i = k_i(b_i e' + P) with k_i = q/(bq - p) = 1/(b_i + l_i), l_i = -p_i/q_ii > 0. Summing the rows, P_j = -k_j b_j/K with K = sum k, and then l_i = 1/(K - k_i). With w_i = k_i/K this is w_i K b_i + w_i/(1-w_i) = 1. For each K > 0 it has one root in (0,1), decreasing in K from 1/2 to 0. So sum w_i falls from N/2 > 1 to 0 and equals 1 at exactly one K.

It lies in U_1: define k, P, Q from that K. Then Qbeta = 0, 1'Q = 0, P beta = -1, p_i < 0, q = k_i b_i (1 - w_i) > 0, t = q, and (F) holds. Qv = 0 forces b_i v_i + Pv = 0, so ker Q = span(beta). By (L_1), G_i = (bt/(2q^2)) Q_i'Q_i >= 0, so v*Phi v = (v*Dv/2) sigma_1(mu) >= 0, with equality only if Q_i v = 0 for all i, which is excluded.

Nondegeneracy: near the zero F_i = (p - bq) W_i with W_i = Q_i - k_i(P + b e'), k_i = q/(bq-p), and W_i beta = 0 identically on V. Since W = 0 at the zero, it suffices that dW = 0 on V has only the zero solution. Let dQ_i = dk_i(P + b_i e') + k_i dP. Summing over i and using 1'dQ = 0 shows that P_j = -k_j b_j/K also holds to first order. From dq = d(k(p+b)) and k = q/(bq-p) one gets dk_i = dp_i/(b_i^2(1-w_i)^2); from p_i = -k_i b_i/K, dp_i = -(b_i/K)(dk_i - w_i dK). With g_i = 1/(b_i K (1-w_i)^2) this gives dk_i = w_i g_i/(1+g_i) dK. Summing, dK = dK sum w_i g_i/(1+g_i), and the sum is below sum w_i = 1. So dK = 0, dk = 0, dP = 0, dQ = 0.

Hence deg F(1,.) = +-1, so deg F(0,.) = +-1 and F(0,.) has a zero in U_0. This is Theorem A. QED

(The Lean proof replaces degree theory by an integral argument.)

## 5. Proof of Theorem B

Two groups g = 1, 2 with n_g traders of cost b_g, N = n_1 + n_2 >= 3; B = n_1/b_1 + n_2/b_2, theta_g = (n_g/b_g)/B, theta_1 + theta_2 = 1; theta' the share of the other group.

### 5.1 A criterion

Let Qv = mu v with mu >= 0, s = 1 + mu, M(s) = Q(s+Q)^{-1} (this M is used only in this section). If A_i solves (16), row i of (15) applied to v holds if and only if

    (E)  v_i ( mu [P(s+Q)^{-1}]_i + b_i M_ii(s)/s ) + M_ii(s) (Pv) = 0.

Proof. (16) applied to v gives (s+Q') A_i v = [mu v_i P' + (Pv) Q_i' - b_i v_i e_i]/2. Hence 2 Q^i' A_i v = (M e_i)'[mu v_i P' + (Pv) Q_i' - b_i v_i e_i]. Since QM = Q - sM: P M e_i = p_i - s [P(s+Q)^{-1}]_i and Q_i M e_i = q_ii - s M_ii. Subtracting from p_i mu v_i + q_ii (Pv) leaves s mu v_i [P(s+Q)^{-1}]_i + s M_ii (Pv) + b_i v_i M_ii. QED

### 5.2 The ansatz

Take Q beta = 0; Qv = kappa v for the contrast v (n_2 on group 1, -n_1 on group 2); Qw = mu_g w for w supported on group g with sum zero. These N vectors form a basis, and 1'Q = 0. Let P have entry p_g on group g, with p_1 = -1/B + tau theta_2, p_2 = -1/B - tau theta_1. Then P beta = -1, Pw = 0, Pv = n_1 n_2 tau.

(E) holds for beta (mu = 0, b_i beta_i = 1) and for w supported on the other group. For i in group g,

    M_ii(s) = (1 - 1/n_g) mu_g/(s+mu_g) + (theta'/n_g) kappa/(s+kappa),
    [P(s+Q)^{-1}]_i = (p_g + 1/B)/(s+kappa) - 1/(B s).

So four conditions remain (within each group, and the contrast for each group) in kappa, mu_1, mu_2, tau. Put x_g = mu_g/(1+kappa+mu_g) in [0,1), c_g = (n_g-1) x_g, k = kappa/(1+2kappa), t = tau B theta_1 theta_2, w = t(1+kappa). A group with one trader has no mu_g, no condition within the group, and c_g = 0. The contrast conditions are

    (C1)  w (2 theta_2 k + c_1) =  theta_2 (kappa theta_1 - theta_2 k - c_1),
    (C2)  w (2 theta_1 k + c_2) = -theta_1 (kappa theta_2 - theta_1 k - c_2).

For kappa > 0 they give

    w + theta_2 = theta_2 (kappa theta_1 + theta_2 k)/(2 theta_2 k + c_1),
    theta_1 - w = theta_1 (kappa theta_2 + theta_1 k)/(2 theta_1 k + c_2),

and adding, with X_1 = c_1/theta_2, X_2 = c_2/theta_1,

    (G)  (kappa theta_1 + theta_2 k)/(2k + X_1) + (kappa theta_2 + theta_1 k)/(2k + X_2) = 1.

The conditions within the groups are E_1 = 0, E_2 = 0, where

    E_1 = mu_1 theta_1 (1+kappa+mu_1) - (n_1-1) mu_1 (1+kappa+mu_1)/(1+2 mu_1) - theta_2 kappa - t mu_1 (1+mu_1),
    E_2 = mu_2 theta_2 (1+kappa+mu_2) - (n_2-1) mu_2 (1+kappa+mu_2)/(1+2 mu_2) - theta_1 kappa + t mu_2 (1+mu_2).

### 5.3 Solving (G)

Let (x_1,x_2) != (0,0). The left side of (G) is strictly increasing in kappa > 0 (k increases, and kappa/(2k+X) has a derivative with the sign of X + 4 kappa^2/(1+2kappa)^2), tends to infinity, and has limit below 1 at 0 (0 if X_1, X_2 > 0; 1/2 if one of them is 0). So (G) has exactly one root kappa(x_1,x_2) > 0, continuous, increasing in x_1 and x_2, bounded on [0,1]^2. Then w and t = w/(1+kappa) follow, with w + theta_2 > 0 and theta_1 - w > 0, and mu_g = x_g(1+kappa)/(1-x_g).

### 5.4 Signs on the faces of a square

Let n_1 >= 2. Lower face x_1 = h (small), x_2 in [0,1). E_1 = mu_1 [theta_1(1+kappa+mu_1) - (n_1-1)(1+kappa+mu_1)/(1+2mu_1) - t(1+mu_1)] - theta_2 kappa. At mu_1 = 0 the bracket is at most (1+kappa)(theta_1 - 1) - t <= -theta_2(1+kappa) + theta_2/(1+kappa) <= 0, so E_1 <= -theta_2 kappa + C mu_1^2. At x_2 = 0, (G) becomes 4 kappa^2 = X_1 (1+2kappa)(1 - 2 theta_2 kappa), so kappa(h,x_2) >= kappa(h,0) >= const sqrt(h), while mu_1 = O(h). So E_1 < 0 for small h.

Upper face x_1 -> 1. mu_1 -> infinity and E_1 = (theta_1 - t) mu_1^2 + O(mu_1), where theta_1 - t > theta_1 kappa/(1+kappa) is bounded away from 0 since kappa >= kappa(x_1,0). So E_1 > 0.

The same holds for E_2 with the groups exchanged (t changes sign). If n_1, n_2 >= 2, the Poincare-Miranda theorem on a square [h,1-h']^2 gives E_1 = E_2 = 0 with x_1, x_2 in (0,1). If one group has one trader (x = 0 there), the intermediate value theorem applied to the other E does.

### 5.5 Signs of the solution

p_1 = (t - theta_1)/(B theta_1) < 0 and p_2 = -(t + theta_2)/(B theta_2) < 0. For i in group g, q_ii = mu_g (n_g-1)/n_g + kappa theta'/n_g > 0. The eigenvalues of Q are 0 (simple), kappa > 0, mu_g > 0. The A_i from (16) exist, and (15) holds by 5.1. For i != j in different groups, i in group g, q_ij = -kappa theta_g/n_g < 0. For i != j in the same group g, q_ij = (theta' kappa - mu_g)/n_g.

### 5.6 All pairs trade: mu_g > theta' kappa at every solution

Take g = 1, n_1 >= 2, and suppose mu_1 = l a K with 0 < l <= 1, where K = kappa, a = theta_2, b = theta_1 = 1 - a, m = n_1 - 1. Put S = 1+K+mu_1, Z = w + a. (C1) gives Z = (1+2bK) S/(2S + ml(1+2K)). By (G), theta_1 - w > 0, so Z < 1; also Z > 0. With M = ml,

    E_1/(aK) = T - M S/(1+2mu_1) - l Z (1+mu_1)/(1+K),
    T = l b K (1+la) - l a K (1-la)/(1+K) - (1-l).

If 2bK <= 1: mu_1 <= K gives S/(1+2mu_1) >= 1, so MS/(1+2mu_1) >= l, and T <= l(1+la)/2 - 1 + l. Hence E_1/(aK) <= l(1+la)/2 - 1 - lZ(1+mu_1)/(1+K) < 0.

If 2bK > 1: Z < 1 means M > M* = (2bK-1)S/(1+2K). As a function of M, -MS/(1+2mu_1) - lZ(M)(1+mu_1)/(1+K) decreases on M >= M*: its derivative is at most -S/(1+2mu_1) + l(1+mu_1)(1+2K)/((1+K)(1+2bK)S) <= 0. At M*, Z = 1 and MS/(1+2mu_1) >= M*. So E_1/(aK) <= Phi(l) = T - (2bK-1)S/(1+2K) - l(1+mu_1)/(1+K). Phi is convex in l (coefficient of l^2: abK^2/(1+K)), Phi(0) < 0, and (1+K)(1+2K) Phi(1) = -bK(1+aK) < 0. So E_1 < 0.

Both cases contradict E_1 = 0. Group 2 is the same with w replaced by -w and a = theta_1. So every off-diagonal entry of Q is negative. QED

## 6. Cited, not proved here

- SS Proposition 3 (p. 14; proof pp. 49-50): the step from a solution of (15), (16) to an equilibrium. Its proof uses p_i < 0, q_ii > 0 and E[e^{-rt} f_i(X_t)] -> 0 on the equilibrium path, which hold here.
- SS Theorem 1 (p. 12): acceptable mechanisms and profiles of the conditional double auction.
- Homotopy invariance of the Brouwer degree; the Poincare-Miranda theorem; positivity of solutions of Stein and Lyapunov equations.

## 7. Not claimed

- Uniqueness.
- That all pairs trade (no zero in Q) for three or more cost values. In the computed examples every off-diagonal entry is negative; that is not a proof.
- N = 2; unequal discount rates (the sum in 4.2 no longer telescopes); a competitive fringe; several assets; common values.
- That the solutions of the family at 0 < d < 1 are equilibria of a discrete-time game.
