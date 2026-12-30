> Note (30 December 2026). Prior work: U. Schauz, arXiv:1705.00484 (2017), ran the sign-sum test on all regular graphs with at most 10 vertices, so G_3 (6 vertices) and G_5 (10 vertices) were already covered by that computation (our gate's reading of the paper and its own sum; the program was not rerun). The first case not covered by it is p = 7. What is new here is the uniform statement for every odd prime; we found no earlier proof of it (arXiv, Zenodo, DataCite, GitHub and web searches, 30 December 2026; not exhaustive). The colouring result and Theorem 1 are now checked in Lean 4 (`ListEdge.lean`, `STATEMENT.md` in the site repository and the companion repository). Lean does not check the Pfaffian-sign identity S(G_p) = T(G_p) = -2 * Omega_p (mod p) used in this text; it uses its own vertex-sign argument.

# List Edge-Coloring Conjecture: Literature Context and Algebraic Reduction for G_p

Date: 30 Dec 2026.
Target: List Edge-Coloring Conjecture (Vizing 1976; Bollobas and Harris 1985; Galvin 1995, JCTB 63(1), 153-158): for every loopless multigraph G, ch'(G) = chi'(G).

This document presents the literature context through 30 December 2026, a self-contained lemma on signed orthomorphisms of F_p, the weighted Burnside reduction S(G_p) = T(G_p) = -2 * Omega_p (mod p) for the two-layer cycle-bipartite graphs G_p, and the exact hyperplane codimension-2 circulant minor identity. The unconditional proof of Omega_p = (p - 1)/2 (mod p) and W(1, b) = 0 for 2 <= b <= p - 2 and all odd primes p, which completes the proof of AT(L(G_p)) = chi'_P(G_p) = chi'_l(G_p) = chi'(G_p) = p + 1, is given in `PROOF_OMEGA.md`.

## 1. Literature Status Through 30 Dec 2026

Sources checked: arXiv API (through 30 Dec 2026), Zenodo API (through 30 Dec 2026), and web search. No paywalls, bot checks, or CAPTCHAs were encountered or bypassed.

Key recent papers:
- arXiv:2606.31702v1 (30 Jun 2026, Nandana K Vasudevan, K Somasundaram, and N Narayanan), "List-Coloring and Chromatic-Choosability -- A Dynamic Survey". Confirms the general List Edge-Coloring Conjecture remains open.
- arXiv:2608.22895v2 (submitted 24 Aug 2026, revised 16 Sep 2026, Amir Jafari), "The List Edge-Coloring Conjecture for New Infinite Families". Proves the stronger online version (edge-paintability) for two new infinite families of complete graphs, K_{p-1} and K_{2p}, for every odd prime p, by establishing the signed one-factorization congruences:
  - S_{p-1} = (-2/p) (mod p) via Glynn's determinant-coefficient congruence, Frobenius expansion, a divided difference, and a single-antidiagonal Pfaffian.
  - S_{p+1} = -(-2/p) (mod p) (recovering Schauz 2014) via an F_p translation action on F_p union {infinity} and the starter sum T_p = -(2/p) (mod p).
  - S_{2p} = -p (mod p^2) via an F_p^2 translation action on two p-vertex layers and weighted Burnside.
  - Also proves chi'_P(K_n - I) = chi'_l(K_n - I) = n - 2 for any perfect matching I when S_n != 0, and chi'_P(G_D) = chi'_l(G_D) = p - 1 + |D| for the two-layer graphs G_D = (K_p disjoint union K_p) union union_{d in D} M_d with 1 <= |D| <= p - 1 (where M_d joins (x, 0) to (x + d, 1)).
  - Notes a companion manuscript ("Prime symmetry behind list edge coloring", not on arXiv as of 30 Dec 2026) showing that for n = bp + h (b >= 1, 0 <= h < p), the F_p^b block-translation method yields p^b | S_n except when (b, h) = (1, 1) or (2, 0).
- Other late-2026 arXiv papers checked: 2612.21942v2 (hyperpfaffians and Alon-Tarsi conjecture for Latin squares), 2612.37083v1 (planar graphs without adjacent triangles), 2611.40501v1 (list-avoiding orientations), 2611.37757v3 (Alon-Tarsi analogue of Ohba's theorem), 2610.41820v1 (Alon-Tarsi number of 4-regular circulant graphs), 2608.19852v1 (signed list edge coloring in bounded treewidth).
- Zenodo API (most recent through 14 Dec 2026): recent entries address equitable list coloring (25168771), uniform multihypergraphs (25160216), and list Erdos-Nesetril for large degree/Ore-degree (25142995, 25143606, 25143988). None settle the general conjecture or the two-layer cycle family below.

Small open complete graphs after Schauz (2014, K_{p+1}), Rabern (2014, K_{10}), and Jafari (2026, K_{p-1} and K_{2p}):
Every even n < 50 is covered. The open even orders below 150 are:
50, 56, 64, 76, 92, 116, 120, 124, 144.
In particular, K_{50} (where 50 = 2 * 5^2 = 7^2 + 1 = 53 - 3) is the smallest open complete graph. By Jafari's divisibility (n - 3)!! | S_n, S_{50} is divisible by 47!!, so primes p <= 47 divide S_{50} (with multiplicity >= 1), whereas p = 53 gives n = p - 3 with p not dividing 47!! or 49!.

## 2. Summary of Contributions and Scope

1. Elementary lemma (Section 3.1): For every odd prime p, the signed count of orthomorphisms of F_p fixing 0 satisfies

   Phi_p^{(0)} = sum_{phi in S(F_p \ {0}), phi(u) - u distinct} sgn(phi) = -1 (mod p).

   This is closely tied to the classic signed transversal / Alon-Tarsi parity for cyclic Latin squares of prime order and is included as a short self-contained lemma.

2. Exact reduction for G_p (Section 3.2): Consider the two-layer (p + 1)-regular simple graph on 2p vertices,

   G_p = (C_p disjoint union C_p) union (K_{p,p} - M_0),

   where p is an odd prime, each C_p is a cycle of step 1 on a copy of F_p, and M_0 = {{(x, 0), (x, 1)} : x in F_p}.
   - At the base prime p = 3, C_3 = K_3, so G_3 = G_{{1, 2}} is isomorphic to the regular octahedron K_{2,2,2} (covered by Ellingham and Goddyn 1996 and Jafari's G_D with D = {1, 2}).
   - For every odd prime p >= 5, G_p has clique number omega(G_p) = 4 < p <= omega(G_D), is strictly outside Jafari's G_D family (which requires complete layers K_p disjoint union K_p), is non-bipartite, not near-bipartite, non-planar, and not line-perfect, and does not follow from the elementary worst-case sequential bound via Galvin's theorem plus chi'(C_p) = 3 (coloring K_{p,p} - M_0 first can forbid up to 2(p - 1) >= p + 1 colors on a cycle edge, while coloring C_p first with arbitrary lists of size p + 1 can leave at most p - 2 < p - 1 colors on a cross edge; with disjoint edge lists no color need be lost, so this only rules out a general guarantee from the elementary sequential bound).
   We prove that weighted Burnside under the diagonal translation tau(x, i) = ((x + 1) mod p, i) yields

   S(G_p) = T(G_p) = -2 * Omega_p (mod p),

   where Omega_p = sum_{phi in S(F_p \ {0, 1}), phi(u) - u distinct mod p} sgn(phi). Together with Theorem 1 of `PROOF_OMEGA.md` (which proves Omega_p = (p - 1)/2 (mod p) and W(1, b) = 0 for all 2 <= b <= p - 2 for every odd prime p), this yields AT(L(G_p)) = chi'_P(G_p) = chi'_l(G_p) = chi'(G_p) = p + 1 unconditionally for all odd primes p.

3. Exact algebraic identity (Section 3.3): For the p x p circulant matrix M(x) with M_{ij} = x_{j - i mod p} restricted to the hyperplane sum_{d=0}^{p-1} x_d = 0, and omega a primitive p-th root of unity, setting f(z) = sum_{d=0}^{p-1} x_d z^d and g(z) = f(z)/(z - 1), every codimension-2 minor satisfies

   (-1)^{b + 1} * p * det M_{{0, 1}, {0, b}}(x) = sum_{k=1}^{p-1} (omega^{-k} - omega^{k(b - 1)}) * prod_{j != k} g(omega^j).

4. Exploratory observations (negative/partial results recorded honestly):
   - For K_{2p} - (C_p disjoint union C_p), the diagonal translation trace T(d_0, d_1) is divisible by p, with orbit_sign(A, B, phi) = eps(A) eps(B) eps(phi) exactly. However, under independent layer rescaling (a, b), the relabeling sign from Jafari's Lemma 2.1 flips between a and -a (causing cancellation U(1, -1) = -U(1, 1) for the corresponding exploratory paired weight U in the F_p^2 Burnside sum, distinct from the partial-orthomorphism sum W(a, b) of `PROOF_OMEGA.md`). Removing one cross matching M_0 avoids this cancellation and reduces to Q(p, 1, 1) = Total/p mod p (computed for p = 5, 7, 11: Q = 3, 15, 1143, residues 3, 1, 10 mod p). No closed-form evaluation of Q(p, 1, 1) mod p was found.
   - For K_{q+1} with q = p^r (for example q = 9, K_{10}), the additive group F_9 preserves factorization signs and gives S_{10} = F_+(F_9) (mod 3), but direct enumeration of all 9 starters in F_9 gives F_+(F_9) = 9 = 0 (mod 3) (consistent with 7!! | S_{10}). For K_{50} (q = 49 = 7^2), 7^7 | 47!! | S_{50}, so a mod 7 argument cannot detect S_{50} != 0.
   - For G = (C_p disjoint union C_p) union union_{d in D} M_d with |D| = p - 2 and D = F_p \ {c, -c}, p = 11 and c = 4 gives T = -66 = 0 (mod 11), so individual proper deletions of size 2 do not always have nonzero tau-fixed trace mod p.
   - For s = 3 and s = 4 (partial orthomorphisms on F_p \ {0, ..., s - 1}), the residues mod p for p in {5, 7, 11, 13} show no obvious simple closed form (s = 3: -1, 3, 2, 6; s = 4: 1, -3, -5, 6), indicating that s = 1 and s = 2 are genuinely special.

## 3. Proofs

### 3.1 Lemma (Signed Orthomorphisms of F_p Fixing 0)

Statement: For every odd prime p,

    Phi_p^{(0)} = sum_{phi in O_p} sgn(phi) = -1 (mod p),

where O_p = {phi in S(F_p \ {0}) : u -> phi(u) - u is a bijection on F_p \ {0}}.

Proof:
Let (F_p, +) act on O_p by (a . phi)(u) = phi(u + a) - phi(a) for a in F_p, extending each phi in O_p to F_p by setting phi(0) = 0.
1. Well-defined: (a . phi)(0) = 0, and (a . phi)(u) - u = (phi(u + a) - (u + a)) - (phi(a) - a), which is a bijection on F_p fixing 0.
2. Group action: (b . (a . phi))(u) = (a . phi)(u + b) - (a . phi)(b) = phi(u + a + b) - phi(a + b) = ((a + b) . phi)(u).
3. Sign invariance: As a permutation of F_p, a . phi = tau_{-phi(a)} o phi o tau_a, where tau_t(x) = x + t. Since p is odd, every nonzero translation tau_t is a p-cycle and therefore even, and the identity tau_0 is also even. Hence sgn(a . phi) = sgn(phi).
4. Fixed points: phi is fixed by all a in F_p iff phi(u + a) = phi(u) + phi(a) for all u, a in F_p, i.e., phi is an additive homomorphism of F_p. Thus phi(u) = c u for some c in F_p \ {0, 1}.
5. Sign of fixed points: By Zolotarev's lemma, sgn(u -> c u) = (c/p) (the Legendre symbol) on F_p^*.
Every non-fixed orbit has size p, so

    Phi_p^{(0)} = sum_{c=2}^{p-1} (c/p) = (sum_{c=1}^{p-1} (c/p)) - (1/p) = 0 - 1 = -1 (mod p).

QED.

### 3.2 Proposition (Reduction of G_p to Omega_p)

Let p be an odd prime and define V = V_0 disjoint union V_1 with V_i = F_p x {i}, ordered with (0, 0) < ... < (p - 1, 0) < (0, 1) < ... < (p - 1, 1). Let

    G_p = (C_p disjoint union C_p) union (K_{p,p} - M_0),

where each C_p has edges {(x, i), ((x + 1) mod p, i)} and M_0 = {{(x, 0), (x, 1)} : x in F_p}. Then G_p is a simple (p + 1)-regular graph on 2p vertices, and it is Class 1 (witnessed constructively for every odd p >= 3 by t = 1, e = 2, and psi(u) = (1 - u) mod p on F_p \ {0, 1}, and independently by S(G_p) = 1 mod p != 0 for every odd prime p).

Statement:

    S(G_p) = T(G_p) = -2 * Omega_p (mod p),

where Omega_p = sum_{phi in S(F_p \ {0, 1}), phi(u) - u distinct mod p} sgn(phi).

Proof:
Let tau(x, i) = ((x + 1) mod p, i) be the diagonal translation of order p.
1. Sign invariance: tau is a product of two p-cycles (p odd), so det(P_tau) = 1. In the chosen vertex order (0, 0) < ... < (p - 1, 0) < (0, 1) < ... < (p - 1, 1), tau reverses 0 cross edges and reverses the 2 internal cycle edges incident to vertex (p - 1, i) in each layer (namely {(0, i), (p - 1, i)} mapped to {(1, i), (0, i)} and {(p - 2, i), (p - 1, i)} mapped to {(p - 1, i), (0, i)}). Thus iota_{G_p}(tau) = 4, which is even. By Jafari's relabeling law (Lemma 2.1 of arXiv:2608.22895v2), eps(tau F) = det(P_tau)^{p+1} (-1)^{iota_{G_p}(tau)} eps(F) = (+1)^{p+1} (-1)^4 eps(F) = eps(F) for every one-factorization F of G_p.
2. Weighted Burnside: Because p is prime, every nonidentity power of tau generates <tau> and has the same fixed set of one-factorizations. Hence S(G_p) + (p - 1) T(G_p) = 0 (mod p), so S(G_p) = T(G_p) (mod p), where T(G_p) is the signed sum of tau-fixed one-factorizations of G_p.
3. Classification of tau-fixed factorizations: A tau-invariant perfect matching must be a single p-edge orbit (it has p edges and tau fixes no edge). An internal orbit is a p-cycle (2-regular on an odd layer), not a matching; a cross-edge orbit is M_d for some d in F_p \ {0}. A tau-fixed one-factorization has a = p + 1 = 1 (mod p) fixed factors. Since 0 <= a <= p - 1, this forces a = 1: exactly one matching M_e (e in F_p \ {0}) is fixed, and the remaining p factors form a single free orbit of size p.
4. Structure of the free orbit: Fix the unique factor F_0 in the free orbit containing the edge {(0, 0), (1, 0)} in V_0. Its edge in V_1 must be {(t, 1), ((t + 1) mod p, 1)} for some t in F_p, and its cross edges form a bijection phi : U_0 -> U_1 where U_0 = F_p \ {0, 1} and U_1 = F_p \ {t, (t + 1) mod p}, using each difference in F_p \ {0, e} exactly once. Summing differences modulo p gives

   sum_{u in U_0} (phi(u) - u) = sum_{v in U_1} v - sum_{u in U_0} u = -(2t + 1) - (-1) = -2t (mod p),

   while sum_{d in F_p \ {0, e}} d = -e (mod p). Thus e = 2t (mod p) uniquely determines e from t (and t from e, since p is odd); since e != 0, we have t in F_p \ {0}.
5. Bijection with partial orthomorphisms: Shifting the codomain by -t, set psi(u) = (phi(u) - t) mod p : F_p \ {0, 1} -> F_p \ {0, 1}. The differences psi(u) - u = phi(u) - u - t (mod p) are all distinct and omit {-t, t} (since e = 2t). Conversely, for every psi in B(1, 1), the sum of differences modulo p is 0, so the two distinct omitted differences form a unique pair {c, -c} with c in {1, ..., (p - 1)/2}, yielding exactly two valid lifts: t = c (with e = 2c mod p) and t = p - c (with e = -2c mod p).
6. Sign calculation: Let m = (p - 1)/2. Each fixed matching M_e has crossing sign eps(M_e) = (-1)^m (as in Jafari's Lemma 4.3: cr(M_e) = C(p, 2) - e(p - e) = p m = m mod 2). For the free orbit F_s = tau^s(F_0) (s in F_p), single-matching Pfaffian relabeling gives eps(tau M) = det(P_tau) (-1)^{f(tau, M)} eps(M) = (-1)^{f(tau, M)} eps(M), where f(tau, M) is the number of edges of M reversed by tau. Telescoping over s = 0, ..., p - 1 (with p - 1 even) yields

   prod_{s=0}^{p-1} eps(F_s) = eps(F_0)^p * (-1)^{sum_{j=0}^{p-1} j * f(tau, F_j)}.

   The four reversed edges of G_p lie in F_j at j = p - 2, j = p - 1 (from V_0) and j_C = (p - 2 - t) mod p, j_D = (p - 1 - t) mod p (from V_1):
   - For 1 <= t <= p - 2: j_C + j_D = 2p - 3 - 2t = 1 (mod 2), so (p - 2) + (p - 1) + j_C + j_D = 0 (mod 2) and prod_s eps(F_s) = +eps(F_0). In F_0, the edges {(0, 0), (1, 0)} and {(t, 1), (t + 1, 1)} cross 0 edges, and shifting psi(u) in {2, ..., p - 1} by +t mod p creates t(p - 2 - t) = 0 (mod 2) inversions, giving eps(F_0) = (-1)^{C(p-2, 2)} sgn(psi).
   - For t = p - 1: j_C = p - 1 and j_D = 0 give j_C + j_D = 0 (mod 2), so prod_s eps(F_s) = -eps(F_0). Simultaneously in F_0, the wrap-around V_1-edge {(0, 1), (p - 1, 1)} crosses all p - 2 (odd) cross edges while v -> v - 1 creates 0 codomain inversions, giving eps(F_0) = -(-1)^{C(p-2, 2)} sgn(psi).

   In both cases the signs yield prod_{s=0}^{p-1} eps(F_s) = (-1)^{C(p-2, 2)} sgn(psi). Combining with eps(M_{2t}) = (-1)^m yields T(G_p) = (-1)^{m + C(p-2, 2)} * 2 * Omega_p over Z. For every odd p = 2m + 1,

   m + C(p - 2, 2) = m + (2m - 1)(m - 1) = 2m^2 - 2m + 1 = 1 (mod 2).

   Therefore (-1)^{m + C(p-2, 2)} = -1 for all odd p, giving T(G_p) = -2 * Omega_p over Z and S(G_p) = -2 * Omega_p (mod p). QED.

### 3.3 Exact Codimension-2 Minor Identity for Circulants

Let C = (x_{j - i mod p})_{i, j in F_p} on the hyperplane sum_{d=0}^{p-1} x_d = 0, with f(z) = sum_{d=0}^{p-1} x_d z^d and g(z) = f(z)/(z - 1). For a primitive p-th root of unity omega, the eigenvalues of C are f(omega^k) with f(1) = 0. On the generic locus where f(omega^k) != 0 for all k != 0, the Moore-Penrose pseudoinverse is (C^+)_{uv} = (1/p) sum_{k=1}^{p-1} omega^{k(u - v)} / f(omega^k), and the inverse of the principal cofactor M_0 (deleting row 0 and column 0) satisfies

    (M_0^{-1})_{b, 1} = (C^+)_{b, 1} - (C^+)_{0, 1} - (C^+)_{b, 0} + (C^+)_{0, 0}
                      = (1/p) sum_{k=1}^{p-1} (omega^{kb} - 1)(omega^{-k} - 1) / f(omega^k).

Multiplying by det M_0 = (1/p) prod_{j=1}^{p-1} f(omega^j) = prod_{j=1}^{p-1} g(omega^j) and using prod_{j != k} (omega^j - 1) = p / (omega^k - 1) gives

    (-1)^{b + 1} * p * det M_{{0, 1}, {0, b}}(x) = sum_{k=1}^{p-1} (omega^{-k} - omega^{k(b - 1)}) * prod_{j != k} g(omega^j).

## 4. Exact Verification Table

### 4.1 Complete Graphs K_n (Cross-Check Against arXiv:2608.22895v2)

| n | S_n (exact) | Unordered 1-factorizations | Congruence checks |
|---|-------------|---------------------------|-------------------|
| 2 | 1 | 1 | p=3: S_2 = 1 = (-2/3) (mod 3) |
| 4 | -1 | 1 | p=3: S_4 = 2 = -(-2/3) (mod 3); p=5: S_4 = 4 = (-2/5) (mod 5) |
| 6 | 6 | 6 | p=3: S_6 = 6 = -3 (mod 9); p=5: S_6 = 1 = -(-2/5) (mod 5); p=7: S_6 = 6 = (-2/7) (mod 7) |
| 8 | 4320 | 6240 | p=7: S_8 = 1 = -(-2/7) (mod 7); 5!! = 15 divides 4320 (4320/15 = 288) |

### 4.2 Signed Orthomorphisms Phi_p^{(0)} and Partial Orthomorphisms Omega_p

| p | Phi_p^{(0)} (exact) | Phi_p^{(0)} mod p | Omega_p (exact) | Omega_p mod p | T(G_p) = -2*Omega_p | T(G_p) mod p |
|---|---------------------|-------------------|-----------------|---------------|---------------------|--------------|
| 3 | -1 | 2 (-1) | 1 | 1 | -2 | 1 |
| 5 | -1 | 4 (-1) | -3 | 2 | 6 | 1 |
| 7 | -15 | 6 (-1) | 3 | 3 | -6 | 1 |
| 11 | 615 | 10 (-1) | -171 | 5 | 342 | 1 |
| 13 | 13519 | 12 (-1) | 45 | 6 | -90 | 1 |

Counts of bijections:
- Phi_p^{(0)}: 1 (p=3), 3 (p=5), 19 (p=7), 3441 (p=11), 79259 (p=13).
- Omega_p: 1 (p=3), 3 (p=5), 15 (p=7), 2301 (p=11), 50283 (p=13).

Additional exact checks:
- Direct enumeration of all 2 unordered 1-factorizations of G_3 gives S(G_3) = -2 = T(G_3).
- Quantitative Combinatorial Nullstellensatz over {1, 2, 3, 4} on L(G_3) (12 vertices, 36 edges) gives exact coefficient [prod x_e^3] P_{L(G_3)} = -48 = 4! * S(G_3).
- W(1, b) = 0 (exact integer 0) verified for all b in {2, ..., p - 2} at p = 5, 7, 11, 13, 17 (see `PROOF_OMEGA.md`).
- For composite n = 9: W(1, 1) = -45, W(1, 2) = -36, W(1, 3) = 0, W(1, 4) = +36.

### 4.3 Missing-Difference Breakdown of Omega_p

For each phi contributing to Omega_p, its differences miss a pair {c, -c} with 1 <= c <= (p - 1)/2:
- p = 3: c=1: 1 (count 1).
- p = 5: c=1: -1 (count 1), c=2: -2 (count 2).
- p = 7: c=1: 3 (count 3), c=2: 2 (count 6), c=3: -2 (count 6).
- p = 11: c=1: -87 (389), c=2: 38 (482), c=3: -54 (478), c=4: -66 (498), c=5: -2 (454).
- p = 13: c=1: -1033 (7161), c=2: 458 (8610), c=3: 214 (8694), c=4: 370 (8674), c=5: -14 (8642), c=6: 50 (8502).

### 4.4 Sign Parity and Zolotarev Verification

- Zolotarev sum sum_{c=2}^{p-1} (c/p) = -1 verified for all odd primes 3 <= p <= 23.
- Parity of m + C(p - 2, 2) verified odd for all odd 3 <= p < 50.
