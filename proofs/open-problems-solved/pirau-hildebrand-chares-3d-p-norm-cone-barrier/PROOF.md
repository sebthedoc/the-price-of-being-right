# Disproof of Chares's Conjecture on the 3-Dimensional p-Norm Cone

Target: pirau-hildebrand-chares-3d-p-norm-cone-barrier (Vitali Pirau and Roland Hildebrand, "Improving the lower bound on the barrier parameter", arXiv:2612.13010v1, math.OC, 8 Dec 2026; Theorem 2, eq. (12), p. 12; Section 4.1, p. 14).

Result: Chares's conjecture is false for every p in (1, inf) \ {2}. The scaled universal barrier kappa(p) U_p fails the self-concordance inequality D^3 F[h,h,h] <= 2 (D^2 F[h,h])^{3/2} at interior points of P_{p,2} for every p != 2.

## 1. Exact Statement Checked

For 1 < p < inf, let q = p/(p-1) be the dual exponent (1/p + 1/q = 1) and define the 3-dimensional p-norm cone

    P_{p,2} = {(t, x_1, x_2) in R x R^2 : t >= (|x_1|^p + |x_2|^p)^{1/p}}.

In Section 1 (p. 1), a nu-logarithmically homogeneous self-concordant barrier F on a regular cone K is defined by:

1. Self-concordance: F'''(w)[h, h, h] <= 2 (F''(w)[h, h])^{3/2} for all w in int(K) and h in R^3.
2. Barrier property: lim_{w -> dK} F(w) = +inf.
3. Logarithmic homogeneity: F(lambda w) = F(w) - nu log(lambda) for all lambda > 0.

Replacing h by -h shows condition 1 is equivalent to R_F(w, h) <= 1, where

    R_F(w, h) := (D^3 F(w)[h, h, h])^2 / (4 (D^2 F(w)[h, h])^3).

Theorem 2 (p. 12, eq. (12)) proves that every barrier on P_{p,d} (d >= 2) satisfies

    nu >= b_p := 3 / (1 + c_p) = max{3p / (p + 1), 3p / (2p - 1)}
              = 3p / (2p - 1)  for 1 < p <= 2,
              = 3p / (p + 1)   for 2 <= p < inf,

where c_p = min{p^{-1}, 1 - p^{-1}}.

Section 4.1 (p. 14), verbatim:

    "Chares's conjecture. The value in (12) was proposed by Chares as the parameter of a suitably scaled universal barrier on the 3-dimensional p-norm cone, on the basis of numerical experiments [3, Section 3.2.3, pp. 105-107]. Let U_p denote the unscaled universal barrier of the three-dimensional cone P_{p,2}, with U_p(lambda t, lambda x) = U_p(t, x) - 3 log lambda for lambda > 0. Chares proposes the function kappa(p) U_p, where kappa(p) = p/(2p - 1) for 1 < p <= 2, kappa(p) = p/(p + 1) for 2 <= p < inf. Its logarithmic-homogeneity degree is therefore 3 kappa(p) = b_p. The conjecture concerns self-concordance of this particular scaled function. Theorem 2 proves the necessary inequality nu >= b_p for every barrier. The conjecture hence implies that the scaled universal barrier is optimal on the 3-dimensional p-norm cone."

For F = kappa(p) U_p, we have R_F(w, h) = R_p(w, h) / kappa(p), where

    R_p(w, h) := (D^3 U_p(w)[h, h, h])^2 / (4 (D^2 U_p(w)[h, h])^3).

Thus Chares's conjecture holds for a given p if and only if R_p(w, h) <= kappa(p) for all w in int(P_{p,2}) and all nonzero h in R^3.

## 2. Exact Proof That Chares's Conjecture Is False for All p in (1, inf) \ {2}

### Step 1: Reduction to a 1D integral in null coordinates

The dual cone of P_{p,2} is P_{q,2} = {(s, y) in R x R^2 : s >= ||y||_q}. For w = (t, x) in int(P_{p,2}), the unscaled universal barrier (up to an additive constant that drops out of all derivatives) is

    U_p(t, x) = log vol(P_{q,2} cap {(s, y) : s t + <y, x> <= 1}).

Setting y = s u with u in B_q^2 and s in [0, 1/(t + <u, x>)] (Jacobian s^2) yields

    vol(P_{q,2} cap {(s, y) : s t + <y, x> <= 1}) = (1/3) int_{B_q^2} (t + <u, x>)^{-3} du.

Restrict to the slice x_2 = 0 (with t > |x_1|) and integrate out u_2 in [-(1 - |u_1|^q)^{1/q}, (1 - |u_1|^q)^{1/q}]:

    int_{B_q^2} (t + u_1 x_1)^{-3} du = 2 int_{-1}^{1} (1 - |u_1|^q)^{1/q} (t + u_1 x_1)^{-3} du_1.

Substitute w = (1 + u_1)/2 in [0, 1] and introduce null coordinates a = t + x_1 > 0, b = t - x_1 > 0, so that t + u_1 x_1 = w a + (1 - w) b. Setting alpha := 1/q = 1 - 1/p in (0, 1) and

    f_q(w) := (1 - |2w - 1|^q)^alpha,

we obtain (up to an additive constant)

    U_p((a + b)/2, (a - b)/2, 0) = log I_p(a, b) + const,
    I_p(a, b) := int_0^1 f_q(w) (w a + (1 - w) b)^{-3} dw.

By the substitution w -> 1 - w, I_p(a, b) = I_p(b, a). Define for s > 0

    G_p(s) := I_p(1, s) = int_0^1 f_q(w) (w + s(1 - w))^{-3} dw.

By homogeneity, I_p(a, b) = a^{-3} G_p(b/a) = b^{-3} G_p(a/b). In particular:

- Varying s while holding a = 1 fixed corresponds to w = ((1 + s)/2, (1 - s)/2, 0) and direction h = (-1, 1, 0) (up to a positive scalar factor 1/2).
- Varying S while holding b = 1 fixed corresponds to w = ((S + 1)/2, (S - 1)/2, 0) and direction h = (1, 1, 0) (up to a positive scalar factor 1/2).

In either case, the self-concordance ratio along that direction is

    R_p^+(s) := ((log G_p)'''(s))^2 / (4 ((log G_p)''(s))^3).

### Step 2: Exact decomposition with a two-order comparison kernel

Define

    g_q(w) := (2q)^alpha w^alpha (1 - w)^{1 - alpha},   w in (0, 1).

Substituting t = w/(1 - w) in (0, inf) (so dw = dt/(1 + t)^2 and w + s(1 - w) = (t + s)/(1 + t)) gives the exact identity

    int_0^1 g_q(w) (w + s(1 - w))^{-3} dw
        = (2q)^alpha int_0^inf t^alpha (t + s)^{-3} dt
        = A_p s^{alpha - 2},

where A_p := (2q)^alpha B(alpha + 1, 2 - alpha) > 0 (convergent since alpha in (0, 1)). Writing Delta_q(w) := f_q(w) - g_q(w), we obtain

    G_p(s) = A_p s^{-a} + H_p(s),
    H_p(s) := int_0^1 Delta_q(w) (w + s(1 - w))^{-3} dw,

where a := 2 - alpha = 1 + 1/p in (1, 2). Note that at p = 2 (q = 2, alpha = 1/2), f_2(w) = 2 sqrt(w(1 - w)) = g_2(w), so Delta_2 = 0 and H_2 = 0 identically.

### Step 3: Strict sign of Delta_q(w) on (0, 1)

Since x -> x^alpha is strictly increasing on [0, inf), sgn(Delta_q(w)) = sgn(h_q(w)), where

    h_q(w) := f_q(w)^q - g_q(w)^q = 1 - |2w - 1|^q - 2q w (1 - w)^{q - 1}.

Case 1: w in (0, 1/2). Then h_q(0) = 0 and

    h_q'(w) = 2q (1 - 2w)^{q - 1} - 2q (1 - w)^{q - 1} + 2q (q - 1) w (1 - w)^{q - 2}
            = 2q (1 - w)^{q - 1} [ (1 - z)^{q - 1} - (1 - (q - 1) z) ],

where z := w/(1 - w) in (0, 1). By strict convexity of t -> (1 - t)^{q - 1} for q > 2 and strict concavity for 1 < q < 2 (Bernoulli's inequality):

- If 1 < p < 2 (q > 2): h_q'(w) > 0 on (0, 1/2), hence h_q(w) > 0 on (0, 1/2].
- If 2 < p < inf (1 < q < 2): h_q'(w) < 0 on (0, 1/2), hence h_q(w) < 0 on (0, 1/2].

Case 2: w in (1/2, 1). Put y := 1 - w in (0, 1/2). Then 1 - |2w - 1|^q = 1 - (1 - 2y)^q and 2q w (1 - w)^{q - 1} = 2q (1 - y) y^{q - 1}. Because y < 1 - y:

- If q > 2: (1 - y)^{q - 2} > y^{q - 2}, so 2q y (1 - y)^{q - 1} > 2q (1 - y) y^{q - 1}. Combined with Case 1 at y, h_q(w) > 0.
- If 1 < q < 2: (1 - y)^{q - 2} < y^{q - 2}, so 2q y (1 - y)^{q - 1} < 2q (1 - y) y^{q - 1}. Combined with Case 1 at y, h_q(w) < 0.

Hence for every w in (0, 1): Delta_q(w) > 0 when 1 < p < 2, and Delta_q(w) < 0 when 2 < p < inf.

### Step 4: Asymptotics of H_p(s) and its derivatives as s -> 0^+

As w -> 0^+,

    1 - (1 - 2w)^q = 2q w (1 - (q - 1) w + O(w^2)),
    f_q(w) = (2q w)^alpha (1 - alpha(q - 1) w + O(w^2)) = (2q w)^alpha (1 - (1 - alpha) w + O(w^2)),

because alpha(q - 1) = (1/q)(1/(p - 1)) = 1/p = 1 - alpha. Meanwhile g_q(w) = (2q w)^alpha (1 - (1 - alpha) w + O(w^2)), so Delta_q(w) = O(w^{alpha + 2}) as w -> 0^+. Near w = 1, Delta_q(w) is bounded. Thus |Delta_q(w)| / w^3 = O(w^{alpha - 1}) is integrable on (0, 1).

By dominated convergence,

    lim_{s -> 0^+} H_p(s) = B_p := int_0^1 Delta_q(w) w^{-3} dw,

with B_p > 0 for 1 < p < 2 and B_p < 0 for 2 < p < inf.

For every integer k >= 1, differentiating under the integral sign gives

    s^k H_p^{(k)}(s) = (-1)^k ((k + 2)! / 2) int_0^1 (s(1 - w) / (w + s(1 - w)))^k * Delta_q(w) (w + s(1 - w))^{-3} dw.

Since 0 <= s(1 - w)/(w + s(1 - w)) <= 1 and it converges pointwise to 0 for every w in (0, 1), dominated convergence against |Delta_q(w)|/w^3 yields

    lim_{s -> 0^+} s^k H_p^{(k)}(s) = 0   for every k >= 1.

### Step 5: Violation of R_p^+(s) <= kappa(p)

Set eps_p := B_p / A_p. Recall a = 1 + 1/p in (1, 2) and define b := 1 + alpha = 2 - 1/p in (1, 2).

For 2 < p < inf (s -> 0^+): write phi(s) := log G_p(s) = -a log s + log(1 + r(s)) with r(s) := s^a H_p(s)/A_p. By the product rule and Step 4,

    s^k r^{(k)}(s) = a(a - 1)...(a - k + 1) eps_p s^a + o(s^a)   (k = 0, 1, 2, 3).

Because s^{2a} = o(s^a),

    s^2 phi''(s)  = a (1 + (a - 1) eps_p s^a + o(s^a)),
    s^3 phi'''(s) = -2a (1 - ((a - 1)(a - 2)/2) eps_p s^a + o(s^a)).

Hence

    R_p^+(s) = (1/a) (1 - (a^2 - 1) eps_p s^a + o(s^a)).

Since 1/a = p/(p + 1) = kappa(p), a^2 - 1 > 0, and eps_p < 0, we have R_p^+(s) > kappa(p) for all sufficiently small s > 0.

For 1 < p < 2 (S -> +inf): using G_p(S) = S^{-3} G_p(1/S), write psi(S) := log G_p(S) = -b log S + log(1 + r_tilde(S)) with r_tilde(S) := S^{-a} H_p(1/S)/A_p. Since S d/dS = -s d/ds with s = 1/S, Step 4 implies (S d/dS)^k H_p(1/S) -> 0 for every k >= 1, so

    S^k r_tilde^{(k)}(S) = (-a)(-a - 1)...(-a - k + 1) eps_p S^{-a} + o(S^{-a})   (k = 0, 1, 2, 3).

Hence

    S^2 psi''(S)  = b (1 + (a(a + 1)/b) eps_p S^{-a} + o(S^{-a})),
    S^3 psi'''(S) = -2b (1 + (a(a + 1)(a + 2)/(2b)) eps_p S^{-a} + o(S^{-a})),

and therefore

    R_p^+(S) = (1/b) (1 + (a(a^2 - 1)/b) eps_p S^{-a} + o(S^{-a})).

Since 1/b = p/(2p - 1) = kappa(p), a(a^2 - 1)/b > 0, and eps_p > 0, we have R_p^+(S) > kappa(p) for all sufficiently large S > 1.

In both regimes, kappa(p) U_p violates self-concordance strictly in the interior of P_{p,2}. Thus Chares's conjecture is false for every p in (1, inf) \ {2}.

Note on what remains open: Theorem 2 proves the necessary lower bound nu_opt(P_{p,2}) >= b_p = 3 kappa(p). This proof refutes the claim that the particular barrier kappa(p) U_p achieves self-concordance, but does not rule out that some other barrier (or a larger scaling constant times U_p) achieves nu_opt(P_{p,2}) = b_p.

## 3. Explicit Certified Counterexample and Numerical Checks

In addition to the exact analytic proof above, the script verify_chares.py uses rigorous interval arithmetic (mpmath.iv, 50 digits, 2nd-order interval jet midpoint rule with exact second-derivative error term plus closed-form endpoint bounds) to certify the following clean rational counterexample:

- p = 3/2 (q = 3), kappa(3/2) = 3/4 = 0.75, w = (5, 4, 0), h = (1, 1, 0):
  - D^2 U_{3/2}(w)[h, h] in [0.0680976410687, 0.0681320820706]
  - D^3 U_{3/2}(w)[h, h, h] in [-0.0308887833384, -0.0308327821257]
  - R_{3/2}(w, h) in [0.75146793514537, 0.75534508824955]
  - R_{3/2}(w, h) - 3/4 >= +0.001467935145 > 0.

High-precision (40-50 digit) numerical evaluations in mpmath (scan.py, verify_independent.py) confirm strict violations across all tested p in [1.05, 20] \ {2}:

- p = 3/2, w = (1, 0.85, 0), h = (1, 1, 0): R - kappa = +0.0037394547 (kappa = 3/4)
- p = 3,   w = (1, 0.9, 0),  h = (-1, 1, 0): R - kappa = +0.0019347016 (kappa = 3/4)
- p = 4,   w = (1, 0.9, 0),  h = (-1, 1, 0): R - kappa = +0.0022704403 (kappa = 4/5)
- p = 1.99, w = (1, 0.85, 0), h = (1, 1, 0): R - kappa = +3.966367e-5
- p = 2.01, w = (1, 0.85, 0), h = (-1, 1, 0): R - kappa = +3.892960e-5
- p = 2.0,  w = (1, 0.9, 0),  h = (1, -1, 0): R = 2/3 exactly (sanity check).

For p = 3 and p = 4, finite-difference and analytic moment evaluations of the 1D integral agree to better than 2e-13.

## 4. Files

- swarm6/pirau-chares/REPORT.md: this report.
- swarm6/pirau-chares/verify_chares.py: interval-arithmetic (mpmath.iv) certification script.
- swarm6/pirau-chares/verify_independent.py: independent 50-digit mpmath check comparing 4th-order central finite differences against analytic moments.
- swarm6/pirau-chares/scan.py: initial broad numerical scan over p, interior points (r, psi), and tangent directions h in S^2.
