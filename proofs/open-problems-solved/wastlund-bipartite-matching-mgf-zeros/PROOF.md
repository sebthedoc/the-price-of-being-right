# Zero-free disk for the bipartite matching moment generating function for k = 4, 5, 6, 7, and 8

Source: Johan Wästlund, "Moment generating functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 [math.PR, cs.DM] (7 February 2026), Section 4.2, Conjecture 11 (`C:zeroFree`).

Status: solved in part (Edition v53.206; k = 4 in v53.198, k = 5, 6, 7 in v53.199). This proof resolves Conjecture 11 completely for k = 4, 5, 6, 7, and 8 and all integers m, n >= k (in fact on the closed disk |t| <= mn/k). Wästlund proves Conjecture 11 only for k <= 3 (Proposition `P:zeroFree3`). All cases k >= 9 remain open. No Lean 4 formalisation yet.

## Statement

From Theorem `T:matchingRecursion` (Section 3.4 of arXiv:2602.07563), define L_{i,j}(t) = F_{i,m,n-k+i}^{(i-j)}(t) with base case L_{0,0} = 1 and the recursion:

- For j = 0 (i >= 1):
  L_{i,0} = (1 - i t / (m (n - k + i)))^{-1} * (1 / m) * L_{i-1,0}.
- For 1 <= j < i:
  L_{i,j} = (1 - (i - j) t / ((m - j)(n - k + i)))^{-1} * (L_{i-1,j} / (m - j) + ((i - j + 1) t / (n - k + i)) * L_{i,j-1} + L_{i-1,j-1}).
- For j = i:
  L_{i,i} = (t / (n - k + i)) * L_{i,i-1} + L_{i-1,i-1}.

The ordinary moment generating function is F_{k,m,n}(t) = L_{k,k}(t) = P_{k,m,n}(t) / Q_{k,m,n}(t), where deg P_{k,m,n} = k(k-1)/2, deg Q_{k,m,n} = k(k+1)/2, and

Q_{k,m,n}(t) = prod_{i,j >= 0, i+j < k} (1 - (k - i - j) t / ((m - i)(n - j))).

Janson's approximating function (Section 4.3) is J_{k,m,n}(t) = Q_{k-1,m,n}(t) / Q_{k,m,n}(t).

Conjecture 11 (`C:zeroFree`): F_{k,m,n}(t) has no complex zeros in the open disk |t| < mn/k.

Theorem (k = 4, 5, 6, 7, 8). For each k in {4, 5, 6, 7, 8} and all integers m, n >= k, the moment generating function F_{k,m,n}(t) has no complex zeros in the closed disk |t| <= mn/k.

## Common setup

Write F_{k,m,n}(t) and J_{k,m,n}(t) over the common denominator

prod_{i,j >= 0, i+j < k} ((m - i)(n - j) - (k - i - j) t),

so that Janson's numerator is

P_{J,k,m,n}(t) = prod_{i,j >= 0, i+j < k-1} ((m - i)(n - j) - (k - 1 - i - j) t),

and the difference polynomial is D_k(t) = P_{k,m,n}(t) - P_{J,k,m,n}(t). Since cancellations between numerator and denominator can only remove zeros, it suffices to show that P_{k,m,n}(t) has no complex zeros in |t| <= mn/k.

Substitute t = (T / k) s with T = mn, so the closed disk |t| <= mn/k becomes the closed unit disk |s| <= 1, and divide both polynomials by T^{k(k-1)/2}. Set u = 1/m, v = 1/n, sigma = u + v, and tau = uv. Every factor of P_{J,k}((T/k) s) / T^{k(k-1)/2} has the form (1 - i u)(1 - j v) - ((k - 1 - i - j)/k) s with 0 <= i + j < k - 1. For all real m, n >= k, every such factor has positive constant term strictly larger than the modulus of its s-coefficient, so all zeros of P_{J,k}((T/k) s) are real and strictly greater than 1. On |s| = 1, each factor is minimized in modulus at s = 1, yielding both a monotone exact lower bound L_k(m_0, n_0) <= |P_{J,k}(s)| and a monotone exact distortion upper bound Dist_k(m_0, n_0) >= |P_{J,k,inf}(s) / P_{J,k}(s)| for all real m >= m_0, n >= n_0.

To certify without floating point that a real polynomial p(s) of degree d has no complex zeros in the closed unit disk |s| <= 1, define p_0 = p and recursively set

p_{r+1}(s) = p_r(0) p_r(s) - p_r(d_r) s^{d_r} p_r(1/s),

dividing out the positive integer gcd of the coefficients at each step. If |p_r(0)| > |p_r(d_r)| holds for every r = 0, ..., d - 1, then p_d is a nonzero constant. Backward induction via Rouche's theorem on |s| = 1 implies that each p_r has no zeros on |s| = 1 and the same number of zeros in |s| < 1 as p_{r+1}, namely zero.

## Part A: Proof for k = 4 and all integers m, n >= 4

### Step A.1: Exact symbolic identity for D_4(t)

Computing the recursion symbolically in Z[m, n, t] with exact linear factor cancellation yields a 76-term polynomial P_{4,m,n}(t) and a 23-term difference polynomial

D_4(t) = P_{4,m,n}(t) - P_{J,4,m,n}(t) = t^2 (c_2 + c_3 t + c_4 t^2 + c_5 t^3),

where, with S = m + n and T = mn:

- c_2 = T (-6 T^2 + 13 S T - 8 S^2 - 8 T + 14 S - 8),
- c_3 = 28 T^2 - 37 S T + 12 S^2 - 7 T + 4 S - 8,
- c_4 = -44 T + 28 S + 8,
- c_5 = 22.

This generalizes Wästlund's k = 3 identity P_{3,m,n}(t) - P_{J,3,m,n}(t) = -t^2. (Minor typo noted in arXiv:2602.07563: in the proof of Proposition `P:zeroFree3`, the t^3 term of P_J(t) is printed as +2t^3 rather than -2t^3; this does not affect the proofs.)

### Step A.2: Exact rational Rouche tail bound on 10 regions (real m, n >= 4)

For k = 4,

P_{J,4}((T/4) s) / T^6 = (1 - (3/4) s)(1 - (1/2) s - u)(1 - (1/2) s - v)((1 - 2u) - (1/4) s)((1 - u)(1 - v) - (1/4) s)((1 - 2v) - (1/4) s),

with lower bound L(u, v) = (1/4)(1/2 - u)(1/2 - v)(3/4 - 2u)((1 - u)(1 - v) - 1/4)(3/4 - 2v) > 0 on |s| = 1. For D_4((T/4) s) / T^6 = sum_{r=2}^5 d_r s^r:

- d_2 = (1/16) tau (-6 + 13 sigma - 8 sigma^2 - 8 tau + 14 sigma tau - 8 tau^2),
- d_3 = (1/64) tau (28 - 37 sigma + 12 sigma^2 - 7 tau + 4 sigma tau - 8 tau^2),
- d_4 = (1/256) tau (-44 + 28 sigma + 8 tau),
- d_5 = (22/1024) tau.

Applying the term-by-term triangle inequality sum |a_{p,q}| sigma_0^p tau_0^q yields an explicit rational upper bound U(m_0, n_0) >= sum_{r=2}^5 |d_r| >= |D_4((T/4) s)| / T^6 for all |s| = 1 and real m >= m_0, n >= n_0. In exact rational arithmetic, U(m_0, n_0) < L(m_0, n_0) holds on all 10 regions (and symmetrically with m and n swapped):

| Region (m >= m_0, n >= n_0) | Upper bound U(m_0, n_0) / L(m_0, n_0) |
|---|---|
| (13, 13) | <= 0.777144 |
| (12, 13) | <= 0.890336 |
| (11, 14) | <= 0.919876 |
| (10, 15) | <= 0.984311 |
| (9, 18) | <= 0.919842 |
| (8, 21) | <= 0.948111 |
| (7, 26) | <= 0.969673 |
| (6, 35) | <= 0.997181 |
| (5, 57) | <= 0.988927 |
| (4, 129) | <= 0.999518 |

By Rouche's theorem on |s| = 1 and symmetry in (m, n), P_{4,m,n}(t) has no complex zeros in |t| <= mn/4 for all real (m, n) in these 10 regions and their transposes.

### Step A.3: Exact integer Schur-Cohn certification on the 256 remaining integer pairs

The complement among integers 4 <= m <= n consists of exactly 256 pairs: m = 4 (4 <= n <= 128), m = 5 (5 <= n <= 56), m = 6 (6 <= n <= 34), m = 7 (7 <= n <= 25), m = 8 (8 <= n <= 20), m = 9 (9 <= n <= 17), m = 10 (10 <= n <= 14), m = 11 (11 <= n <= 13), and (m, n) = (12, 12). All 256 / 256 pairs pass the exact integer Schur-Cohn reduction on p(s) = P_{4,m,n}((mn/4) s).

## Part B: Proofs for k = 5, 6, 7, and 8 and all integers m, n >= k

For each k in {5, 6, 7, 8}, the proof executes five exact, floating-point-free steps using only Python 3 standard library integer arithmetic and `fractions.Fraction` (including exact exponential and binary search for Sturm bound selection):

1. Exact symbolic computation of L_{i,j} over Z[m, n, t] from Theorem `T:matchingRecursion`. This verifies that no (m - r) or (n - r) denominators remain, that the denominator matches Q_{k,m,n}(t), that the boundary factor prod_{i+j=k-1}(m-i)(n-j) divides the numerator cleanly, and that D_k(m, n, t) = P_{k,m,n}(t) - P_{J,k,m,n}(t) converts symmetrically to D_k(s; sigma, tau) with nonnegative (u, v) exponents.
2. Exact cross-check of (P_{J,k} + D_k) * boundary / Q_k against direct numeric exact-rational L_{i,j} recursion at four (m, n) pairs times four rational values s in {0, 1/2, -1, 1/3}.
3. Exact integer Chebyshev-Sturm certification of |l_{a,b}(s) / P_{J,k,inf}(s)| < C_{a,b} on |s| = 1 for all leading monomials sigma^a tau^b with b >= 1 and a + 2b <= d_lead. Writing H_C(x) = C^2 |P_{J,k,inf}(e^{i theta})|^2 - |l_{a,b}(e^{i theta})|^2 in Chebyshev polynomials T_d(x) (x = cos theta), strict positivity on [-1, 1] is certified by H_C(-1) > 0, H_C(1) > 0, and Sturm sign-variation difference V(-1) - V(1) = 0 after square-free reduction, using sign-preserving pseudo-remainders (lc(b)^2 scaling per step).
4. Exact monotone `Fraction` Rouche bounds: a rectangular/diagonal bound ub_rect(m_0, n_0) < 1 covering all real m >= m_0, n >= n_0 (combining the Sturm bounds on leading terms via Dist_k(m_0, n_0) with the triangle inequality on remaining terms via L_k(m_0, n_0)), plus fixed-m exact Sturm tail bounds for k <= m < M_0 (substituting sigma = 1/m + v, tau = v/m and bounding leading v^p terms against P_{J,k}(s; m, inf)) sharpened by taking the minimum with the earliest n where ub_rect(m, n) < 1.
5. Exact integer Schur-Cohn certification (sanity-checked on 8 test polynomials with roots inside, on, and outside |s| = 1) on every remaining integer pair (m, n) with k <= m < M_0 and m <= n < n_hi(m).

### Summary table (independent gate runs)

| k | deg P | D_k terms (Z[m,n,t]) | D_k terms (sigma,tau,s) | Sturm bounds (d_lead) | Diagonal M_0 (ratio) | Remaining integer pairs | Schur-Cohn time | Total time |
|---|---|---|---|---|---|---|---|---|
| 4 | 6 | 23 | 13 | triangle (10 regions) | 13 (0.777144) | 256 / 256 | 0.15 s | <1 s |
| 5 | 10 | 163 | 98 | 4 (d_lead = 4) | 20 (0.998202) | 996 / 996 | 0.33 s | 0.39 s |
| 6 | 15 | 685 | 385 | 9 (d_lead = 6) | 38 (0.936049) | 4,827 / 4,827 | 7.34 s | 7.97 s |
| 7 | 21 | 2,140 | 1,160 | 25 (d_lead = 10) | 50 (0.891330) | 5,857 / 5,857 | 48.93 s | 70.74 s |
| 8 | 28 | 5,516 | 2,926 | 49 (d_lead = 14) | 73 (0.955227) | 10,499 / 10,499 | 93.68 s | 219.70 s |

### Details for k = 5 (all integers m, n >= 5)

- Symbolic D_5: 163 terms in Z[m, n, t], 98 terms in (sigma, tau, s), s-degrees 2..9, min b = 1, max(a + b) = 6, deg P = 10.
- Exact rational cross-check at (5, 5), (5, 305), (10, 79), (21, 42) times s in {0, 1/2, -1, 1/3}: PASS.
- Exact Sturm bounds (d_lead = 4): C_(0,1) = 9, C_(1,1) = 111, C_(2,1) = 527, C_(0,2) = 248.
- Including C_(0,2) = 248 and applying ub_rect for fixed m tightens the diagonal threshold from the source report's M_0 = 22 (1,275 pairs) to M_0 = 20 (ratio 0.998202, 996 pairs). Fixed-m bounds for m = 5..9 match the source report identically: m = 5: n >= 306 (0.99657), m = 6: n >= 181 (0.99089), m = 7: n >= 133 (0.98504), m = 8: n >= 107 (0.98372), m = 9: n >= 91 (0.98984).
- Exact integer Schur-Cohn: 996 / 996 PASS in 0.33 s (total runtime 0.39 s).

### Details for k = 6 (all integers m, n >= 6)

- Symbolic D_6: 685 terms in Z[m, n, t], 385 terms in (sigma, tau, s), s-degrees 2..14, min b = 1, max(a + b) = 10, deg P = 15.
- Exact rational cross-check at (6, 6), (6, 960), (15, 197), (37, 113) times s in {0, 1/2, -1, 1/3}: PASS.
- Exact Sturm bounds (d_lead = 6, 9 terms): C_(0,1) = 19, C_(1,1) = 505, C_(2,1) = 5875, C_(0,2) = 1419, C_(3,1) = 39099, C_(1,2) = 32268 (and C_(4,1) = 163749, C_(2,2) = 314344, C_(0,3) = 43445 in the source report).
- Diagonal threshold: M_0 = 38 (ratio 0.936049).
- Fixed-m bounds (max_vp = 2) for m = 6..12, 15 match the source report identically (m = 6: n >= 961, m = 7: n >= 587, m = 8: n >= 436, m = 9: n >= 355, m = 10: n >= 304, m = 11: n >= 270, m = 12: n >= 245, m = 15: n >= 198). Taking the minimum with ub_rect(m, n) < 1 reduces the remaining corner from the source report's 6,187 pairs to 4,827 pairs (for example, m = 20: n >= 108, m = 30: n >= 50, m = 37: n >= 39).
- Exact integer Schur-Cohn: 4,827 / 4,827 PASS in 7.34 s (total runtime 7.97 s).

### Details for k = 7 (all integers m, n >= 7)

- Symbolic D_7: 2,140 terms in Z[m, n, t], 1,160 terms in (sigma, tau, s), s-degrees 2..20, min b = 1, max(a + b) = 15, deg P = 21.
- Exact rational cross-check at (7, 7), (7, 753), (20, 186), (49, 49) times s in {0, 1/2, -1, 1/3}: PASS.
- Exact Sturm bounds (d_lead = 10, 25 terms): first six are C_(0,1) = 35, C_(1,1) = 1675, C_(2,1) = 37270, C_(0,2) = 5647, C_(3,1) = 503216, C_(1,2) = 247439.
- Diagonal threshold: M_0 = 50 (ratio 0.891330).
- Fixed-m bounds (max_vp = 4, sharpened with ub_rect(m, n) < 1) match the source report identically across all reported values (m = 7: n >= 754, m = 8: n >= 511, m = 9: n >= 403, m = 10: n >= 342, m = 11: n >= 303, m = 12: n >= 275, m = 20: n >= 187, m = 30: n >= 103, m = 40: n >= 63, m = 47: n >= 52, m = 48: n >= 51, m = 49: n >= 50), leaving exactly 5,857 integer pairs.
- Exact integer Schur-Cohn: 5,857 / 5,857 PASS in 48.93 s (total runtime 70.74 s).

### Details for k = 8 (all integers m, n >= 8)

- Symbolic D_8: 5,516 terms in Z[m, n, t], 2,926 terms in (sigma, tau, s), s-degrees 2..27, min b = 1, max(a + b) = 21, deg P = 28 (1.16 s). No (m - r) or (n - r) denominators remain for r = 0..7.
- Exact rational cross-check at (8, 8), (8, 912), (20, 258), (72, 73) times s in {0, 1/2, -1, 1/3}: PASS.
- Exact Sturm bounds (d_lead = 14, 49 terms, 30.70 s): first six are C_(0,1) = 58, C_(1,1) = 4532, C_(2,1) = 169297, C_(0,2) = 17813, C_(3,1) = 3952847, C_(1,2) = 1316159. Each is 1 smaller than the source report's conservative bound (59, 4533, 169298, 17814, 3952848, 1316160).
- Diagonal threshold: M_0 = 73 (exact ratio 0.955227, tighter than the source report's 0.957356).
- Fixed-m bounds (max_vp = 6, m = 8..72, 93.90 s on 4 workers, sharpened with ub_rect(m, n) < 1): selected thresholds are m = 8: n >= 912 (904 pairs), m = 9: n >= 641, m = 10: n >= 515, m = 11: n >= 442, m = 12: n >= 394, m = 15: n >= 316, m = 20: n >= 259, m = 30: n >= 214, m = 40: n >= 194, m = 45: n >= 149, m = 50: n >= 120, m = 60: n >= 91, m = 70: n >= 76, m = 71: n >= 75, m = 72: n >= 73 (1 pair). The tighter Sturm bounds trim 9 pairs from the source report's 10,508 pairs (for example, (8, 912) and (72, 73) are already covered analytically by the Rouche bound), leaving exactly 10,499 integer pairs.
- Exact integer Schur-Cohn: 10,499 / 10,499 PASS (293,972 / 293,972 strict inequalities |p_r(0)| > |p_r(d_r)|) in 93.68 s on 4 workers (total wall time 219.70 s on M4).

By symmetry of F_{k,m,n}(t) in m and n, for each k in {4, 5, 6, 7, 8}, F_{k,m,n}(t) has no complex zeros in the closed disk |t| <= mn/k for all integers m, n >= k. QED.

## Independent verification and scope

- Source check: arXiv:2602.07563 LaTeX source (`Moments1.tex`) verified directly in gate review (`swarm6/gate/wastlund-k4/GATE.md`, verdict PASS, 29 December 2026). Wästlund proves Conjecture 11 only for k <= 3; k = 4, 5, 6, 7, 8 are not proved there.
- Prior-work search: searches covering February to December 2026 found no follow-up paper or Zenodo entry proving Conjecture 11 for k >= 4.
- Independent exact re-verification for k = 4 (no floating point): `swarm6/gate/wastlund-k4/GATE.md` (verdict PASS, 29 December 2026) re-verified Steps A.1, A.2, and A.3 from scratch over Z[m, n, t] and `fractions.Fraction` (all 10 ratios matched to 6 decimal places; 256 / 256 Schur-Cohn checks passed; cross-checked against direct numeric exact-rational recursion at eight test pairs).
- Independent exact re-verification for k = 5, 6, and 7 (no floating point): `swarm6/gate/wastlund-k4/GATE-k567.md` (verdict PASS for k = 5, k = 6, and k = 7, 29 December 2026) re-implemented the entire five-step pipeline from scratch in Python 3 standard library integer and `Fraction` arithmetic (zero floating point anywhere, including Sturm bound selection), certifying 996 / 996 (k = 5), 4,827 / 4,827 (k = 6), and 5,857 / 5,857 (k = 7) remaining integer pairs. Errors found in the source report's proofs for k = 5, 6, and 7: none.
- Independent exact re-verification for k = 8 (no floating point): `swarm6/gate/wastlund-k4/GATE-k8.md` (verdict PASS for k = 8, 29 December 2026) re-implemented the entire five-step pipeline from scratch in Python 3 standard library integer and `Fraction` arithmetic (zero floating point anywhere, including Sturm bound selection), certifying 10,499 / 10,499 remaining integer pairs (293,972 / 293,972 strict Schur-Cohn inequalities) in 219.70 s on M4 (max 4 workers). Errors found in the source report's proof for k = 8: none.
- Scope limits: no Lean 4 formalisation yet. Cases k >= 9 remain open (`part`). Conjecture 10 cumulant checks in the source report were outside the gate scope and are not claimed here.
- No human expert has reviewed this result.
