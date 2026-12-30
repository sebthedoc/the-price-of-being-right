> Public copy note: second half of the two-part proof audited in `swarm6/gate/list-edge-coloring/GATE.md`. For p = 3, G_3 is the octahedron K_{2,2,2}. The general List Edge-Coloring Conjecture remains open.

> Note (30 December 2026). Prior work: U. Schauz, arXiv:1705.00484 (2017), ran the sign-sum test on all regular graphs with at most 10 vertices, so G_3 (6 vertices) and G_5 (10 vertices) were already covered by that computation (our gate's reading of the paper and its own sum; the program was not rerun). The first case not covered by it is p = 7. What is new here is the uniform statement for every odd prime; we found no earlier proof of it (arXiv, Zenodo, DataCite, GitHub and web searches, 30 December 2026; not exhaustive). The colouring result and Theorem 1 are now checked in Lean 4 (`ListEdge.lean`, `STATEMENT.md` in the site repository and the companion repository). Lean does not check the Pfaffian-sign identity S(G_p) = T(G_p) = -2 * Omega_p (mod p) used in this text; it uses its own vertex-sign argument.

# Complete Proof of Omega_p = (p - 1)/2 (mod p) and W(1, b) = 0 for All Odd Primes p

Date: 30 Dec 2026.

## 1. Statement of Results

Let p be an odd prime and identify the vertex set of the cyclic group of order p with F_p = {0, 1, ..., p - 1}, ordered naturally as 0 < 1 < ... < p - 1. For a, b in F_p \ {0}, let B(a, b) be the set of all bijections phi : F_p \ {0, a} -> F_p \ {0, b} such that the p - 2 differences phi(u) - u (mod p), for u in F_p \ {0, a}, are pairwise distinct in F_p. Define

    W(a, b) = sum_{phi in B(a, b)} sgn(phi),

where sgn(phi) in {+1, -1} is the sign of phi viewed as a permutation of p - 2 elements with respect to the natural increasing orders on F_p \ {0, a} and F_p \ {0, b}. In particular,

    Omega_p = W(1, 1) = sum_{phi in S(F_p \ {0, 1}), phi(u) - u distinct mod p} sgn(phi).

Theorem 1. For every odd prime p:
1. W(1, b) = 0 over Z for every b in {2, ..., p - 2}.
2. W(1, p - 1) = W(1, 1) = Omega_p.
3. Omega_p = (p - 1)/2 (mod p), and consequently -2 * Omega_p = 1 (mod p).

Corollary 2. For every odd prime p, let G_p be the simple (p + 1)-regular graph on 2p vertices

    G_p = (C_p disjoint union C_p) union (K_{p,p} - M_0),

where each C_p is a cycle of step 1 on a copy of F_p, and M_0 = {{(x, 0), (x, 1)} : x in F_p}. Then G_p is Class 1 and satisfies

    AT(L(G_p)) = chi'_P(G_p) = chi'_l(G_p) = chi'(G_p) = p + 1.

In particular, this gives an unconditional infinite family for the List Edge-Coloring Conjecture (and its stronger Alon-Tarsi and edge-paintability versions), strictly outside the G_D family of Jafari (arXiv:2608.22895v2), which requires complete layers K_p disjoint union K_p.

## 2. Proof of Theorem 1

The proof proceeds in six elementary steps using the circulant matrix over C[x_0, ..., x_{p-1}], Jacobi's complementary minor theorem, Galois invariance in Q(omega), and a free additive group action on S(F_p).

### Step 1: Generating polynomial for W(1, b)

Let x_0, x_1, ..., x_{p-1} be formal indeterminates, and let C(x) be the p x p circulant matrix indexed by F_p with entries

    C(x)_{i, j} = x_{(j - i) mod p}.

For b in {1, ..., p - 1}, let M_{{0, 1}, {0, b}}(x) be the (p - 2) x (p - 2) submatrix obtained by deleting rows 0, 1 and columns 0, b, retaining the natural increasing order on the remaining rows and columns. By the Leibniz formula,

    det M_{{0, 1}, {0, b}}(x) = sum_{phi : F_p \ {0, 1} -> F_p \ {0, b}} sgn(phi) * prod_{u in F_p \ {0, 1}} x_{(phi(u) - u) mod p},

where the sum runs over all bijections phi and sgn(phi) is the sign with respect to the natural increasing order on domain and codomain.

Set s = sum_{c=0}^{p-1} x_c. Expanding s^2 = sum_{c=0}^{p-1} x_c^2 + 2 * sum_{0 <= c < d <= p-1} x_c x_d and multiplying by any homogeneous polynomial P(x) of degree p - 2, the coefficient of the squarefree monomial x_0 x_1 ... x_{p-1} kills all x_c^2 terms and yields

    [x_0 x_1 ... x_{p-1}] (s^2 * P(x)) = 2 * sum_{0 <= c < d <= p-1} [prod_{j not in {c, d}} x_j] P(x).

Applying this to P(x) = det M_{{0, 1}, {0, b}}(x), a bijection phi contributes to [prod_{j not in {c, d}} x_j] P(x) if and only if the p - 2 differences phi(u) - u (mod p) are pairwise distinct and equal to F_p \ {c, d}. Summing over all pairs {c, d} gives the exact identity

    (1)   2 * W(1, b) = [x_0 x_1 ... x_{p-1}] (s^2 * det M_{{0, 1}, {0, b}}(x)).

### Step 2: Exact Fourier expansion of the codimension-2 minor

Let omega = exp(2 * pi * i / p) be a primitive p-th root of unity. For k in {0, 1, ..., p - 1}, define the linear form

    lambda_k = sum_{d=0}^{p-1} omega^{k d} x_d.

Notice that lambda_0 = s. For the vector v^{(k)} with coordinates v^{(k)}_j = omega^{k j}, we have

    (C(x) v^{(k)})_i = sum_{j=0}^{p-1} x_{(j - i) mod p} omega^{k j} = omega^{k i} sum_{d=0}^{p-1} x_d omega^{k d} = lambda_k v^{(k)}_i.

Thus C(x) = F diag(lambda_0, ..., lambda_{p-1}) F*, where F_{j, k} = omega^{j k} / sqrt(p) is the unitary discrete Fourier transform matrix. Therefore det C(x) = prod_{j=0}^{p-1} lambda_j, and on the Zariski-open locus where all lambda_k are nonzero,

    (C(x)^{-1})_{u, v} = (1 / p) * sum_{k=0}^{p-1} omega^{k (u - v)} / lambda_k.

By Jacobi's complementary minor theorem applied to rows I = {0, 1} and columns J = {0, b},

    det M_{{0, 1}, {0, b}}(x) = (-1)^{0 + 1 + 0 + b} * det C(x) * det ((C(x)^{-1})_{J, I}).

Here

    det ((C(x)^{-1})_{J, I}) = (C^{-1})_{0, 0} (C^{-1})_{b, 1} - (C^{-1})_{0, 1} (C^{-1})_{b, 0}
                             = (1 / p^2) * sum_{k=0}^{p-1} sum_{l=0}^{p-1} (omega^{l (b - 1)} - omega^{l b - k}) / (lambda_k lambda_l).

The diagonal terms k = l vanish identically. Grouping each unordered pair 0 <= k < l <= p - 1, we obtain the factorization

    omega^{l (b - 1)} - omega^{l b - k} + omega^{k (b - 1)} - omega^{k b - l}
        = (omega^{k b} - omega^{l b}) * (omega^{-k} - omega^{-l}).

Multiplying by det C(x) = prod_{j=0}^{p-1} lambda_j gives a polynomial identity valid on a Zariski-dense open set, hence identically in C[x_0, ..., x_{p-1}]:

    (2)   (-1)^{1 + b} * det M_{{0, 1}, {0, b}}(x)
              = (1 / p^2) * sum_{0 <= k < l <= p-1} (omega^{k b} - omega^{l b}) (omega^{-k} - omega^{-l}) * prod_{j not in {k, l}} lambda_j.

### Step 3: Cyclic-shift vanishing for k + l != 0 (mod p)

For each pair 0 <= k < l <= p - 1, define the algebraic integer

    A_{k, l} = [x_0 x_1 ... x_{p-1}] (lambda_0^2 * prod_{j not in {k, l}} lambda_j) in Z[omega].

Combining (1) and (2) gives

    (3)   2 * (-1)^{1 + b} * W(1, b)
              = (1 / p^2) * sum_{0 <= k < l <= p-1} (omega^{k b} - omega^{l b}) (omega^{-k} - omega^{-l}) * A_{k, l}.

Consider the cyclic shift automorphism of C[x_0, ..., x_{p-1}] given by x_d |-> x_{(d + 1) mod p}. It fixes the monomial x_0 x_1 ... x_{p-1} and transforms each linear form as

    lambda_j = sum_{d=0}^{p-1} omega^{j d} x_d |-> sum_{d=0}^{p-1} omega^{j d} x_{(d + 1) mod p} = omega^{-j} lambda_j.

Therefore lambda_0^2 * prod_{j not in {k, l}} lambda_j is multiplied by omega^{-sum_{j not in {k, l}} j}. Because p is odd,

    sum_{j=0}^{p-1} j = p (p - 1) / 2 = 0 (mod p),

so -sum_{j not in {k, l}} j = k + l (mod p). Comparing the coefficient of x_0 x_1 ... x_{p-1} before and after the shift gives

    A_{k, l} = omega^{k + l} * A_{k, l}.

If k + l is not divisible by p, then omega^{k + l} != 1 and hence A_{k, l} = 0. Among pairs 0 <= k < l <= p - 1, the only survivors are those with l = p - k and 1 <= k <= (p - 1)/2.

### Step 4: Galois invariance of A_{k, p - k}

Set P(x) = lambda_0^3 * prod_{j in F_p \ {0, 1, p - 1}} lambda_j, so that A_{1, p - 1} = [x_0 x_1 ... x_{p-1}] P(x). For any c in F_p^*, let sigma_c in Gal(Q(omega) / Q) be the Galois automorphism with sigma_c(omega) = omega^c. Extending sigma_c coefficientwise to Q(omega)[x_0, ..., x_{p-1}], we have sigma_c(lambda_j) = lambda_{(c j) mod p}, and hence

    sigma_c(P(x)) = lambda_0^3 * prod_{j in F_p \ {0, c, p - c}} lambda_j,
    sigma_c(A_{1, p - 1}) = A_{c, p - c}.

On the other hand, let alpha_c be the variable-permutation automorphism of C[x_0, ..., x_{p-1}] sending x_d |-> x_{(c^{-1} d) mod p}. Since alpha_c permutes the variables, it fixes the symmetric monomial x_0 x_1 ... x_{p-1}, so [x_0 x_1 ... x_{p-1}] alpha_c(P(x)) = [x_0 x_1 ... x_{p-1}] P(x). Simultaneously,

    alpha_c(lambda_j) = sum_{d=0}^{p-1} omega^{j d} x_{(c^{-1} d) mod p} = sum_{d'=0}^{p-1} omega^{c j d'} x_{d'} = lambda_{(c j) mod p} = sigma_c(lambda_j),

so alpha_c(P(x)) = sigma_c(P(x)). Therefore

    A_{1, p - 1} = [x_0 x_1 ... x_{p-1}] alpha_c(P(x)) = [x_0 x_1 ... x_{p-1}] sigma_c(P(x)) = sigma_c(A_{1, p - 1}) = A_{c, p - c}.

Because this holds for every c in F_p^*, the algebraic integer A := A_{1, p - 1} is fixed by all of Gal(Q(omega) / Q), so A in Z, and moreover A_{k, p - k} = A for every k in {1, ..., (p - 1)/2}.

### Step 5: Proof of parts 1 and 2, and the relation A = 2 p Omega_p

Substituting Steps 3 and 4 into (3) gives

    2 * (-1)^{1 + b} * W(1, b) = (A / p^2) * sum_{k=1}^{(p - 1)/2} f_b(k),

where f_b(k) = (omega^{k b} - omega^{-k b}) (omega^{-k} - omega^k). Since f_b(-k) = f_b(k), we have sum_{k=1}^{(p - 1)/2} f_b(k) = (1/2) * sum_{k=1}^{p-1} f_b(k). Expanding,

    f_b(k) = omega^{k (b - 1)} - omega^{k (b + 1)} - omega^{-k (b + 1)} + omega^{-k (b - 1)}.

Recall that for any integer m,

    sum_{k=1}^{p-1} omega^{k m} = p - 1  if p divides m,
    sum_{k=1}^{p-1} omega^{k m} = -1     if p does not divide m.

We evaluate the three cases for b in {1, ..., p - 1}:
- If b in {2, ..., p - 2}, then p divides neither b - 1 nor b + 1. Thus
  sum_{k=1}^{p-1} f_b(k) = (-1) - (-1) - (-1) + (-1) = 0,
  so W(1, b) = 0 over Z. This proves part 1.
- If b = 1, then p divides b - 1 = 0 and does not divide b + 1 = 2 (since p is odd). Thus
  sum_{k=1}^{p-1} f_1(k) = (p - 1) - (-1) - (-1) + (p - 1) = 2 p.
  With (-1)^{1 + 1} = 1, we obtain 2 * Omega_p = 2 * W(1, 1) = (A / p^2) * p = A / p, so

    (4)   A = 2 * p * Omega_p.

- If b = p - 1, then p divides b + 1 = p and does not divide b - 1 = p - 2 (since p is odd). Thus
  sum_{k=1}^{p-1} f_{p-1}(k) = (-1) - (p - 1) - (p - 1) + (-1) = -2 p.
  With (-1)^{1 + (p - 1)} = (-1)^p = -1, we obtain 2 * W(1, p - 1) = A / p = 2 * Omega_p, so W(1, p - 1) = Omega_p. This proves part 2.

### Step 6: Proof of Omega_p = (p - 1)/2 (mod p)

Define the sequence (r_i)_{i in F_p} by setting r_0 = r_1 = r_{p-1} = 0 and r_j = j for j in {2, ..., p - 2}. (For p = 3, the set {2, ..., p - 2} is empty and r = (0, 0, 0).) Then

    P(x) = prod_{i in F_p} lambda_{r_i} = prod_{i in F_p} (sum_{d in F_p} omega^{r_i d} x_d).

Extracting the coefficient of prod_{d in F_p} x_d yields the permanent expression

    A = sum_{sigma in S(F_p)} omega^{sum_{i in F_p} r_i sigma(i)} = sum_{sigma in S(F_p)} omega^{sum_{j=2}^{p-2} j * sigma(j)}.

For each t in F_p, let N(t) be the number of permutations sigma in S(F_p) such that

    sum_{j=2}^{p-2} j * sigma(j) = t (mod p).

Then A = sum_{t=0}^{p-1} N(t) omega^t. For any c in F_p^*, the bijection sigma |-> c * sigma (where (c * sigma)(i) = c * sigma(i) mod p) maps permutations with weighted sum t to permutations with weighted sum c * t (mod p). Hence N(1) = N(2) = ... = N(p - 1). Using sum_{t=1}^{p-1} omega^t = -1, we obtain

    A = N(0) - N(1),
    p! = N(0) + (p - 1) * N(1).

Eliminating N(1) gives p * N(0) = p! + (p - 1) * A. Dividing by p and substituting (4) yields the exact integer identity

    (5)   N(0) = (p - 1)! + 2 * (p - 1) * Omega_p.

Now let the additive group (F_p, +) act on S(F_p) by (a . sigma)(i) = (sigma(i) + a) mod p for a in F_p. This action is free: if (a . sigma)(0) = sigma(0), then a = 0 (mod p). Moreover, the action preserves the weighted sum modulo p, because

    sum_{j=2}^{p-2} j * (sigma(j) + a) = sum_{j=2}^{p-2} j * sigma(j) + a * sum_{j=2}^{p-2} j,

and since p is odd,

    sum_{j=2}^{p-2} j = (sum_{j=0}^{p-1} j) - (0 + 1 + (p - 1)) = p (p - 1) / 2 - p = 0 (mod p).

Thus (F_p, +) acts freely on the set counted by N(0), so every orbit has size p and therefore p divides N(0).

Reducing (5) modulo p and applying Wilson's theorem, (p - 1)! = -1 (mod p), we obtain

    0 = N(0) = (p - 1)! + 2 * (p - 1) * Omega_p = -1 - 2 * Omega_p (mod p).

Hence 2 * Omega_p = -1 (mod p). Since p is odd, multiplying by (p + 1)/2 gives

    Omega_p = (p - 1)/2 (mod p).

This completes the proof of Theorem 1. QED.

## 3. Proof of Corollary 2

Let G_p = (C_p disjoint union C_p) union (K_{p,p} - M_0) for an odd prime p, with vertex order (0, 0) < ... < (p - 1, 0) < (0, 1) < ... < (p - 1, 1). In the prior report (hunter-m5-list-edge-coloring/REPORT.md, Section 3.2), the diagonal translation tau(x, i) = (x + 1, i) preserves the Pfaffian sign of every one-factorization of G_p, so weighted Burnside gives

    S(G_p) = T(G_p) = -2 * Omega_p (mod p),

where S(G_p) is the signed count of one-factorizations of G_p. (For completeness: a tau-fixed one-factorization has exactly one fixed factor M_e with e in F_p \ {0} and one free orbit of size p; fixing the factor containing {(0,0),(1,0)} forces its edge in V_1 to be {(t,1),(t+1,1)} with 2t = e (mod p), and shifting the codomain by -t yields a bijection with B(1, 1) counted twice, once for t and once for -t. The total sign is (-1)^{m + C(p-2, 2)} = -1 where m = (p - 1)/2.)

By Theorem 1,

    S(G_p) = -2 * Omega_p = -2 * ((p - 1)/2) = 1 - p = 1 (mod p).

In particular, S(G_p) != 0 over Z. By the Alon-Tarsi and Schauz paintability framework for line graphs (as used in arXiv:2608.22895v2), a Delta-regular simple graph G with S(G) != 0 satisfies AT(L(G)) = chi'_P(G) = chi'_l(G) = chi'(G) = Delta. Since G_p is (p + 1)-regular, we conclude

    AT(L(G_p)) = chi'_P(G_p) = chi'_l(G_p) = chi'(G_p) = p + 1

for every odd prime p. QED.

## 4. Exact Computational Verification

All exact integer values below were computed in C (bitmask DFS, compiled with clang -O3) and cross-checked in Python 3 using exact integer arithmetic. The full circulant minor identity (2) was checked numerically in Python for n = 3, 5, 7, 9 to precision between 1e-16 and 1e-11. The permanent identity A = N(0) - N(1) = 2 p Omega_p was verified by direct enumeration of S(F_p) for p = 3, 5, 7.

### 4.1 Odd primes p = 3, 5, 7, 11, 13, 17

| p | Omega_p (exact) | |B(1, 1)| | Omega_p mod p | (p - 1)/2 | -2*Omega_p mod p | A = 2*p*Omega_p | A mod p^2 | N(0) mod p |
|---|-----------------|----------|---------------|-----------|------------------|-----------------|-----------|------------|
| 3 | 1 | 1 | 1 | 1 | 1 | 6 | 6 (-3) | 0 |
| 5 | -3 | 3 | 2 | 2 | 1 | -30 | 20 (-5) | 0 |
| 7 | 3 | 15 | 3 | 3 | 1 | 42 | 42 (-7) | 0 |
| 11 | -171 | 2301 | 5 | 5 | 1 | -3762 | 110 (-11) | 0 |
| 13 | 45 | 50283 | 6 | 6 | 1 | 1170 | 156 (-13) | 0 |
| 17 | -335997 | 56397321 | 8 | 8 | 1 | -11423898 | 272 (-17) | 0 |

For p = 3, 5, 7, direct enumeration of S(F_p) gives:
- p = 3: N(0) = 6, N(1) = 0, A = 6.
- p = 5: N(0) = 0, N(1) = 30, A = -30.
- p = 7: N(0) = 756, N(1) = 714, A = 42.

### 4.2 Verification of W(1, b) = 0 at p = 17

Using the exact symmetry W(1, p - b) = W(1, b) (shifting the codomain by -b is a cyclic shift of p - 2 elements, which is even because p - 2 is odd), we checked all 1 <= b <= 8 at p = 17:

| b | W(1, b) | |B(1, b)| | no0 (0 not in D) | has0 (0 in D) | runtime |
|---|---------|----------|------------------|---------------|---------|
| 1 | -335997 | 56397321 | 0 (0) | -335997 (56397321) | 24.5s |
| 2 | 0 | 55760038 | -97137 (6275119) | 97137 (49484919) | 25.0s |
| 3 | 0 | 55752154 | 89393 (6299225) | -89393 (49452929) | 26.9s |
| 4 | 0 | 55743614 | -104545 (6308397) | 104545 (49435217) | 27.0s |
| 5 | 0 | 55736302 | 88673 (6308397) | -88673 (49427905) | 27.2s |
| 6 | 0 | 55752154 | -89393 (6299225) | 89393 (49452929) | 27.2s |
| 7 | 0 | 55736302 | 88673 (6308397) | -88673 (49427905) | 27.3s |
| 8 | 0 | 55760038 | -83757 (6299225) | 83757 (49460813) | 27.3s |

Note that the decomposition of W(1, b) into the orthomorphism part (0 not in D) and the fixed-point part (0 in D) is individually nonzero for all 2 <= b <= 8; the exact cancellation holds only for their sum W(1, b), which matches the proof in Section 2.

### 4.3 Remark on composite odd n

Steps 1 to 3 of Section 2 hold for every odd integer n >= 3, giving

    2 * (-1)^{1 + b} * W(1, b) = (1 / n^2) * sum_{k=1}^{(n - 1)/2} f_b(k) * A_{k, n - k}.

However, for composite odd n, Gal(Q(omega_n) / Q) acts transitively only on indices with the same gcd(k, n), so A_{k, n - k} need not be independent of k. Consequently W(1, b) can be nonzero for 2 <= b <= n - 2:
- n = 9: W(1, 1) = W(1, 8) = -45, W(1, 2) = W(1, 7) = -36, W(1, 3) = W(1, 6) = 0, W(1, 4) = W(1, 5) = 36. This is reproduced identically by A_1 = -162 (for k in {1, 2, 4}) and A_3 = -2106 (for k = 3).
- n = 15: W(1, 1) = 675, W(1, 2) = 0, W(1, 3) = 0, W(1, 4) = 2700, W(1, 5) = 0, W(1, 6) = -2700, W(1, 7) = 0.
Notice also that for both n = 9 and n = 15, sum_{b=1}^{n-1} W(1, b) = 2 * W(1, 1) = 0 (mod n).
