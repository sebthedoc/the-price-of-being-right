# Zero-free disk for the bipartite matching moment generating function at k = 4

Source: Johan Wästlund, "Moment generating functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 [math.PR, cs.DM] (7 February 2026), Section 4.2, Conjecture 11 (`C:zeroFree`).

Status: solved in part (Edition v53.198). This proof resolves Conjecture 11 completely for k = 4 and all integers m, n >= 4 (in fact on the closed disk |t| <= mn/4). Wästlund proves Conjecture 11 only for k <= 3 (Proposition `P:zeroFree3`). All cases k >= 5 remain open. No Lean 4 formalisation yet.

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

Theorem (k = 4). For all integers m, n >= 4, the moment generating function F_{4,m,n}(t) has no complex zeros in the closed disk |t| <= mn/4.

## Proof

Write F_{4,m,n}(t) and J_{4,m,n}(t) over the common denominator

prod_{i,j >= 0, i+j < 4} ((m - i)(n - j) - (4 - i - j) t),

so that Janson's numerator is

P_{J,4,m,n}(t) = prod_{i,j >= 0, i+j < 3} ((m - i)(n - j) - (3 - i - j) t).

Since cancellations between numerator and denominator can only remove zeros, it suffices to show that P_{4,m,n}(t) has no complex zeros in |t| <= mn/4.

### Step 1: Exact symbolic identity for D_4(t) = P_{4,m,n}(t) - P_{J,4,m,n}(t)

Computing the recursion symbolically in Z[m, n, t] with exact linear factor cancellation yields a 76-term polynomial P_{4,m,n}(t) and a 23-term difference polynomial

D_4(t) = P_{4,m,n}(t) - P_{J,4,m,n}(t) = t^2 (c_2 + c_3 t + c_4 t^2 + c_5 t^3),

where, with S = m + n and T = mn:

- c_2 = T (-6 T^2 + 13 S T - 8 S^2 - 8 T + 14 S - 8),
- c_3 = 28 T^2 - 37 S T + 12 S^2 - 7 T + 4 S - 8,
- c_4 = -44 T + 28 S + 8,
- c_5 = 22.

This generalizes Wästlund's k = 3 identity P_{3,m,n}(t) - P_{J,3,m,n}(t) = -t^2. (Minor typo noted in arXiv:2602.07563: in the proof of Proposition `P:zeroFree3`, the t^3 term of P_J(t) is printed as +2t^3 rather than -2t^3; this does not affect the k = 4 proof.)

### Step 2: Exact rational Rouche tail bound on 10 regions (real m, n >= 4)

Substitute t = (T / 4) s, so the closed disk |t| <= mn/4 becomes |s| <= 1, and divide both polynomials by T^6. Setting u = 1/m, v = 1/n, sigma = u + v, and tau = uv:

P_{J,4}((T/4) s) / T^6 = (1 - (3/4) s)(1 - (1/2) s - u)(1 - (1/2) s - v)((1 - 2u) - (1/4) s)((1 - u)(1 - v) - (1/4) s)((1 - 2v) - (1/4) s).

For all real m, n >= 4 (so 0 < u, v <= 1/4), every factor has the form a - b s with a > b > 0. Therefore all six zeros of P_{J,4}((T/4) s) are real and strictly greater than 1 (the smallest is 4/3, the next two are 2(1 - u) >= 3/2 and 2(1 - v) >= 3/2, and the remaining three are 4(1 - 2u) >= 2, 4(1 - 2v) >= 2, and 4(1 - u)(1 - v) >= 9/4). On the unit circle |s| = 1, each factor is minimized in modulus at s = 1, giving

|P_{J,4}((T/4) s)| / T^6 >= L(u, v) = (1/4)(1/2 - u)(1/2 - v)(3/4 - 2u)((1 - u)(1 - v) - 1/4)(3/4 - 2v) > 0,

which is strictly decreasing in both u and v on (0, 1/4]^2.

For the difference D_4((T/4) s) / T^6 = sum_{r=2}^5 d_r s^r:

- d_2 = (1/16) tau (-6 + 13 sigma - 8 sigma^2 - 8 tau + 14 sigma tau - 8 tau^2),
- d_3 = (1/64) tau (28 - 37 sigma + 12 sigma^2 - 7 tau + 4 sigma tau - 8 tau^2),
- d_4 = (1/256) tau (-44 + 28 sigma + 8 tau),
- d_5 = (22/1024) tau.

On any tail region m >= m_0, n >= n_0, setting sigma_0 = 1/m_0 + 1/n_0 and tau_0 = 1/(m_0 n_0) and applying the term-by-term triangle inequality sum |a_{p,q}| sigma_0^p tau_0^q yields an explicit rational upper bound U(m_0, n_0) >= sum_{r=2}^5 |d_r| >= |D_4((T/4) s)| / T^6 for all |s| = 1, while L(m_0, n_0) <= P_{J,4}(T/4) / T^6.

In exact rational arithmetic (no floating point), U(m_0, n_0) < L(m_0, n_0) holds on all 10 regions (and symmetrically with m and n swapped):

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

By Rouche's theorem on |s| = 1 and symmetry in (m, n), P_{4,m,n}(t) has no complex zeros in the closed disk |t| <= mn/4 for all real (m, n) in these 10 regions and their transposes.

### Step 3: Exact integer Schur-Cohn certification on the 256 remaining integer pairs

The complement of the 10 regions and their transposes among integers 4 <= m <= n consists of exactly 256 pairs:

- m = 4: 4 <= n <= 128 (125 pairs)
- m = 5: 5 <= n <= 56 (52 pairs)
- m = 6: 6 <= n <= 34 (29 pairs)
- m = 7: 7 <= n <= 25 (19 pairs)
- m = 8: 8 <= n <= 20 (13 pairs)
- m = 9: 9 <= n <= 17 (9 pairs)
- m = 10: 10 <= n <= 14 (5 pairs)
- m = 11: 11 <= n <= 13 (3 pairs)
- m = 12: n = 12 (1 pair)

To certify without floating point that a real polynomial p(s) of degree d has no complex zeros in the closed unit disk |s| <= 1, define p_0 = p and recursively set

p_{r+1}(s) = p_r(0) p_r(s) - p_r(d_r) s^{d_r} p_r(1/s),

dividing out the positive integer gcd of the coefficients at each step. If |p_r(0)| > |p_r(d_r)| holds for every r = 0, ..., d - 1, then p_d is a nonzero constant. Backward induction via Rouche's theorem on |s| = 1 implies that each p_r has no zeros on |s| = 1 and the same number of zeros in |s| < 1 as p_{r+1}, namely zero.

Applying this exact integer Schur-Cohn reduction to p(s) = P_{4,m,n}((mn/4) s) (cleared to primitive integer coefficients) passes all inequalities |p_r(0)| > |p_r(d_r)| for all 256 / 256 pairs.

By symmetry of F_{4,m,n}(t) in m and n, F_{4,m,n}(t) has no complex zeros in |t| <= mn/4 for all integers m, n >= 4. QED.

## Independent verification and scope

- Source check: arXiv:2602.07563 LaTeX source (`Moments1.tex`) verified directly in gate review (`swarm6/gate/wastlund-k4/GATE.md`, verdict PASS, 29 December 2026). Wästlund proves Conjecture 11 only for k <= 3; k = 4 is not mentioned.
- Prior-work search: searches covering February to December 2026 found no follow-up paper or Zenodo entry proving Conjecture 11 for k = 4.
- Independent exact re-verification (no floating point): an independent script using sparse multivariate polynomials over Z[m, n, t] and `fractions.Fraction` re-verified Steps 1, 2, and 3 from scratch (all 10 ratios matched to 6 decimal places; all 256/256 Schur-Cohn checks passed; cross-checked P_{4,m,n}/Q_{4,m,n} against direct numeric exact-rational recursion at (4,4), (4,5), (4,128), (5,5), (5,56), (6,34), (10,14), (12,12) and t in {0, 1, 2, 1/3}).
- Scope limits: no Lean 4 formalisation yet. Cases k >= 5 remain open (`part`). Numerical explorations for k = 5..8 in the source report were outside the gate scope and are not claimed here.
- No human expert has reviewed this result.
