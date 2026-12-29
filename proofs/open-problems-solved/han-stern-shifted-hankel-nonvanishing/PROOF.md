# Investigation of Han Conjectures 5.1 and 5.2 (arXiv:2612.26228v3)

Date: 29 December 2026
Target: `han-stern-shifted-hankel-nonvanishing` (from `swarm6/scout-helium/TARGETS9.md`)
Source: Guo-Niu Han, "Nonvanishing of the Hankel determinants of Stern's diatomic sequence", arXiv:2612.26228v3 (submitted 16 Dec 2026, updated 21 Dec 2026; internal date line December 19, 2026), Section 5.1, p. 16.
Status: Partially resolved (sufficiency direction of Conjecture 5.2 proved for all `a >= 0`; necessity directions of Conjectures 5.1 and 5.2 remain open).

## 1. Exact statements and paper context

From arXiv:2612.26228v3, Section 5.1, p. 16:

Conjecture 5.1:
"Let (s(n))_{n>=0} be Stern's diatomic sequence. For every n >= 1 with n != 4, the shifted Hankel determinant det(s(i + j + 1))_{0<=i,j<=n-1} is nonzero."

Conjecture 5.2:
"Let a >= 0 and l = 2^a. For n >= 1, the Hankel determinant det(s(i + j + l))_{0<=i,j<=n-1} is zero if and only if n = 3 * 2^a + 1."

Stern's diatomic sequence is defined by s(0) = 0, s(1) = 1, s(2n) = s(n), s(2n + 1) = s(n) + s(n + 1) for n >= 1, with generating function S(x) = x G(x) = x prod_{k>=0} (1 + x^{2^k} + x^{2^{k+1}}) and Mahler equation G(x) = (1 + x + x^2) G(x^2).

In the paper, Han proves Theorem 1.1: H_n(S) = det(s(i+j))_{0<=i,j<=n-1} is nonzero for all n >= 2, with v_2(H_n(S)) = n - 2 for n != 1 (mod 4) and v_2(H_n(S)) = n - 1 for n == 1 (mod 4). The proof uses grafting (1/G(x) = 1 - x - x^2 + 2 x^3 Psi(x)), a periodic Hankel continued fraction modulo 2 for Psi, and a lifting method modulo 4.

For the shifted series G(x) = S(x)/x, Han cites [22, Proposition 1.4] for the fact that H_n(G)/2^{n-2} is odd when n == 2, 3 (mod 4), which already proves H_n(G) != 0 for all n == 2, 3 (mod 4). For n == 0, 1 (mod 4) and n >= 5, H_n(G)/2^{n-2} is even with irregular 2-adic valuation, so the mod-4 lifting method does not apply directly. Han checked Conjecture 5.2 for a <= 4 and n <= 1000.

Late-2026 resolution check: TARGETS9.md (29 Dec 2026) and web searches found no follow-up paper, proof, or counterexample on arXiv, Zenodo, Palomar, or GitHub. Neither the sufficiency proof of Conjecture 5.2 nor the 2-adic Schur-complement dichotomy appears in arXiv:2612.26228v3.

## 2. Proof of the sufficiency ("if") direction of Conjecture 5.2

We prove that for every integer a >= 0 and l = 2^a, the Hankel matrix M_a = (s(i + j + l))_{0 <= i, j <= 3l} of order n = 3 * 2^a + 1 is singular.

Lemma (block linearity of Stern's sequence): For all integers m >= 0, a >= 0, and 0 <= r <= 2^a,
s(m * 2^a + r) = s(2^a - r) * s(m) + s(r) * s(m + 1).

Proof by induction on a:
For a = 0, r is 0 or 1. Since s(0) = 0 and s(1) = 1, the identity reads s(m) = s(m) for r = 0 and s(m + 1) = s(m + 1) for r = 1.
Assume the identity holds for a. For a + 1 and 0 <= r <= 2^{a+1}:
- If r = 2r' is even (0 <= r' <= 2^a), then s(m * 2^{a+1} + 2r') = s(m * 2^a + r') = s(2^a - r') * s(m) + s(r') * s(m + 1) = s(2^{a+1} - 2r') * s(m) + s(2r') * s(m + 1). (Here s(2k) = s(k) also holds at k = 0.)
- If r = 2r' + 1 is odd (0 <= r' < 2^a), then 1 <= r' + 1 <= 2^a and s(m * 2^{a+1} + 2r' + 1) = s(m * 2^a + r') + s(m * 2^a + r' + 1). Applying the induction hypothesis to both terms gives [s(2^a - r') + s(2^a - r' - 1)] * s(m) + [s(r') + s(r' + 1)] * s(m + 1). Setting u = 2^a - r' - 1 >= 0, we have s(u) + s(u + 1) = s(2u + 1) = s(2^{a+1} - (2r' + 1)) (also valid at u = 0 since s(0) + s(1) = 1 = s(1)), and s(r') + s(r' + 1) = s(2r' + 1). This completes the induction.

Proposition: For every a >= 0 and l = 2^a, let v be the vector of length 3l + 1 with v_0 = -2, v_l = -1, v_{2l} = 1, v_{3l} = 1, and all other entries 0. Then M_a * v = 0, so det(s(i + j + 2^a))_{0 <= i, j <= 3 * 2^a} = 0.

Proof: First check the base case a = 0 (l = 1). Using s(1)=1, s(2)=1, s(3)=2, s(4)=1, s(5)=3, s(6)=2, s(7)=3, define f(k) = -2 s(k+1) - s(k+2) + s(k+3) + s(k+4):
- f(0) = -2(1) - 1 + 2 + 1 = 0,
- f(1) = -2(1) - 2 + 1 + 3 = 0,
- f(2) = -2(2) - 1 + 3 + 2 = 0,
- f(3) = -2(1) - 3 + 2 + 3 = 0.
(Note that f(4) = -2(3) - 2 + 3 + 1 = -4 != 0.)

For general a >= 0 and any row index 0 <= j <= 3l, write j = q * l + r with 0 <= q <= 3 and 0 <= r < l. By the lemma,
(M_a * v)_j = -2 s((q+1)l + r) - s((q+2)l + r) + s((q+3)l + r) + s((q+4)l + r)
            = s(l - r) * f(q) + s(r) * f(q + 1).
- If q in {0, 1, 2}, then both f(q) = 0 and f(q + 1) = 0, so (M_a * v)_j = 0.
- If q = 3, then j <= 3l forces r = 0, so s(r) = s(0) = 0 and f(3) = 0, giving (M_a * v)_j = 0.
Hence v is a nonzero element of ker(M_a), so det(M_a) = 0.

This vector was discovered computationally as the unique nullvector (nullity 1) of M_a for a = 0, 1, 2, 3. In the independent gate audit (`swarm6/gate/han-stern/GATE.md`), the block-linearity lemma was verified exhaustively for a = 0..6, m = 0..24, 0 <= r <= 2^a, and the null-vector identity (M_a * v)_j = 0 was verified in exact integers for a = 0..7 and all 0 <= j <= 3 * 2^a.

## 3. Computational exploration of Conjectures 5.1 and 5.2

### 3.1 Extended nonvanishing verification via Berlekamp-Massey mod p

Over a finite field F_p, H_n(seq) != 0 mod p holds if and only if the linear complexity L_{2n-2} of the prefix of length 2n - 2 (in the standard Berlekamp-Massey indexing checked against Gaussian elimination) equals n. Cross-checked against Gaussian elimination mod p for p in {3, 5, 7, 1000000007} and n <= 60 (and in the author's run for p = 3, 5, 7, 11, 13 on n <= 150):

- Conjecture 5.1 (l = 1, G(x) = S(x)/x):
  - For p = 1000000007 and p = 1000000009, n <= 6000, the unique zero is n = 4 (independently reproduced in the gate audit).
  - Thus H_n(G) != 0 holds unconditionally as integers for all 1 <= n <= 6000 with n != 4 (extending Han's check from n <= 1000).
  - The author also checked p = 998244353 for n <= 2500, obtaining only the zero n = 4.
- Conjecture 5.2 (l = 2^a, a = 1, 2, 3, 4):
  - For n <= 1500 and p in {1000000007, 1000000009}, the unique zeros are 7, 13, 25, 49 respectively, matching 3 * 2^a + 1 (independently reproduced in the gate audit, extending Han's check from n <= 1000).

### 3.2 Small odd primes fail to prove nonvanishing

For G(x) = S(x)/x on 1 <= n <= 150, every small odd prime tested has many zeros beyond n = 4:
- p = 3: 59 zeros (first after 4: 22, 32, 36, 37, 46, ...)
- p = 5: 45 zeros (first after 4: 11, 12, 17, 21, 22, ...)
- p = 7: 16 zeros (first after 4: 11, 20, 28, 41, 43, ...)
- p = 11: 20 zeros (first after 4: 10, 17, 23, 32, 35, ...)
- p = 13: 15 zeros (first after 4: 38, 39, 41, 61, 75, ...)
- p = 17: 13 zeros
- p = 19: 8 zeros
- p = 23: 5 zeros
- p = 29: 6 zeros
- p = 31: 5 zeros

The only common zero across all ten primes is n = 4. Hence a single-prime reduction mod p cannot prove Conjecture 5.1 directly.

### 3.3 Grafting for G(x) and exact 2-adic valuation profile

Using Han's series 1/G(x) = 1 - x - x^2 + 2 x^3 Psi(x), let F_1(x) = 1 - 2x Psi(x) and write 1/F_1(x) = 1 + 2x - 2 x^2 Phi(x). Then Phi in Z[[x]] begins
Phi(x) = -1 - 2x^3 - 3x^4 + x^5 + 6x^6 + x^7 - 13x^8 - 12x^9 + ...
and satisfies H_m(Phi) = H_{m+2}(G) / 2^m for m = 1, ..., 15 (checked by the author with Bareiss). Moreover Phi(x) == (1 + Psi(x))/x (mod 2), so Phi inherits an algebraic equation over F_2(x) from x^3 Psi_bar^2 + rho Psi_bar + 1 = 0.

Define d(n) = v_2(H_n(G)) - (n - 2). For n == 2, 3 (mod 4), d(n) = 0. For n = 4k and 4k + 1, exact pairs (d0, d1) = (d(4k), d(4k+1)) were computed via minimum-valuation Gaussian elimination over Z/2^256Z (author) and independently reproduced over Z/2^512Z (gate audit) for k = 1..65 (n = 4..261):
- k = 1 (n = 4): d0 = None (zero mod 2^512, consistent with H_4(G) = 0), d1 = 2.
- Large values for k = 2..65 (max(d0, d1) >= 6):
  (k=4, n=16): (6, 2);
  (k=12, n=48): (2, 7);
  (k=15, n=60): (2, 8);
  (k=47, n=188): (2, 9);
  (k=49, n=196): (6, 2);
  (k=51, n=204): (2, 7);
  (k=54, n=216): (6, 2);
  (k=65, n=260): (7, 2).
- No pair in k = 2..65 has min(d0, d1) >= 3.
- Every pair in k = 2..65 satisfies:
  - d0 = 1 if and only if d1 = 1,
  - d0 = 2 implies d1 >= 3,
  - d0 >= 3 implies d1 = 2.

This dichotomy has a short conditional explanation in terms of the 3 x 3 Schur complement S of the leading (4k - 1) x (4k - 1) minor inside the (4k + 2) x (4k + 2) Hankel matrix of G. Assuming T = S/2 is a symmetric 3 x 3 matrix over Z_2 (verified explicitly in exact rationals for k = 1..12, where all entries of T have v_2 >= 0, c and d are odd, and T_{00}, T_{01} are even; integrality of T over Z_2 is not proved for all k), its leading principal minors have 2-adic valuations d0 >= 1, d1 >= 1, and 0 respectively. Writing T_{00} = 2a, T_{01} = 2b, T_{11} = c, T_{02} = d (with c, d odd since det(T) == -c d^2 (mod 2) is odd), we obtain:
d0 = 1 + v_2(a),
d1 = 1 + v_2(ac - 2b^2).
From these formulas:
- d0 = 1 (a odd) forces d1 = 1.
- d0 = 2 (v_2(a) = 1) alone implies ac - 2b^2 is even, so d1 >= 2; when b is also odd, ac == 2 (mod 4) and 2b^2 == 2 (mod 4) cancel modulo 4, forcing d1 >= 3. (For k = 1..12, b is odd whenever d0 = 2, namely at k = 3, 7, 9, 10, 12; b is even at k = 5 and k = 11, where d0 = d1 = 1.)
- d0 >= 3 (4 | a) forces d1 = 2 whenever b is odd.
- Simultaneous d0 >= 3 and d1 >= 3 occurs if and only if 4 | a and 2 | b (never observed for k <= 65).

In particular, H_{4k}(G) = 0 corresponds to a = 0, which at k = 1 (n = 4) occurs with b odd (giving d1 = 2).

## 4. What remains open

The "only if" directions of Conjecture 5.1 (H_n(G) != 0 for all n == 0, 1 (mod 4) with n >= 5) and Conjecture 5.2 (for all a >= 0) remain open. Potential directions:
- Lifting Han's method to modulo 8 or higher powers of 2 via the Schur complement parameters (a, b) or the grafted series Phi, or proving that no pair (4k, 4k+1) with k >= 2 can have a = 0.
- Proving integrality of T = S/2 over Z_2 for all k (and characterizing the parity of b when v_2(a) = 1).
- Exploring whether the 2-adic sequence d0 == 1 (mod 2) (governed by Han's Theorem 2.4 applied to Phi) obeys an algebraic or automatic constraint when coupled with the adjacent determinant H_{4k+1}(G).
