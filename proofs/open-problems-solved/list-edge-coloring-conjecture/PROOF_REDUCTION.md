> Public copy note (Edition v53.235, 30 December 2026): This report is the first half of the two-part proof audited in `swarm6/gate/list-edge-coloring/GATE.md` (verdict PASS, ledger `V-11346`). The conditional conjecture on `Omega_p` and `W(1, b)` noted in Sections 2 and 5 below is proved unconditionally in the companion file `PROOF_OMEGA.md`. Two non-blocking audit notes from `GATE.md`: (1) in Section 3.2 Step 1, the diagonal translation `tau(x, i) = ((x + 1) mod p, i)` reverses 2 internal cycle edges per layer (`{0, p - 1}` and `{p - 2, p - 1}`) and 0 cross edges, so `iota_{G_p}(tau) = 4` rather than `2` (still even, so `(-1)^4 = +1` and Pfaffian sign invariance holds unchanged); (2) at the single base prime `p = 3`, `C_3 = K_3` so `G_3 = G_{{1, 2}}` is isomorphic to the regular octahedron `K_{2,2,2}`, whereas for every odd prime `p >= 5`, `G_p` lies strictly outside Jafari's `G_D` family and all previously known families. The general List Edge-Coloring Conjecture remains open (including `K_{50}` among even complete graphs).

# List Edge-Coloring Conjecture: Literature Scan and New Algebraic Reductions

Date: 30 Dec 2026.
Target: List Edge-Coloring Conjecture (Vizing 1976; Bollobas-Harris 1985; Galvin 1995, JCTB 63(1), 153-158): for every loopless multigraph G, ch'(G) = chi'(G).

## 1. Literature Status Through 30 Dec 2026

Sources checked: arXiv API (through 30 Dec 2026), Zenodo API (through 30 Dec 2026), and web search. No paywalls, bot checks, or CAPTCHAs were encountered or bypassed. No PDFs were retained on disk.

Key recent papers:
- arXiv:2606.31702v1 (30 Jun 2026, Nandana K Vasudevan, K Somasundaram, et al.), "List-Coloring and Chromatic-Choosability -- A Dynamic Survey". Confirms the general List Edge-Coloring Conjecture remains open.
- arXiv:2608.22895v2 (submitted 24 Aug 2026, revised 16 Sep 2026, Amir Jafari), "The List Edge-Coloring Conjecture for New Infinite Families". Proves the stronger online version (edge-paintability) for two new infinite families of complete graphs, K_{p-1} and K_{2p}, for every odd prime p, by establishing the signed one-factorization congruences:
  - S_{p-1} = (-2/p) (mod p) via Glynn's determinant-coefficient congruence, Frobenius expansion, a divided difference, and a single-antidiagonal Pfaffian.
  - S_{p+1} = -(-2/p) (mod p) (recovering Schauz 2014) via an F_p translation action on F_p union {infinity} and the starter sum T_p = -(2/p) (mod p).
  - S_{2p} = -p (mod p^2) via an F_p^2 translation action on two p-vertex layers and weighted Burnside.
  - Also proves chi'_P(K_n - I) = chi'_l(K_n - I) = n - 2 for any perfect matching I when S_n != 0, and chi'_P(G_D) = chi'_l(G_D) = p - 1 + |D| for the two-layer graphs G_D = (K_p disjoint union K_p) union union_{d in D} M_d with 1 <= |D| <= p - 1 (where M_d joins (x,0) to (x+d,1)).
  - Notes that a companion manuscript ("Prime symmetry behind list edge coloring", not on arXiv as of 30 Dec 2026) shows that for n = bp + h (b >= 1, 0 <= h < p), the F_p^b block-translation method yields p^b | S_n except when (b,h) = (1,1) or (2,0).
- Other late-2026 arXiv papers checked: 2612.21942v2 (hyperpfaffians and Alon-Tarsi conjecture for Latin squares), 2612.37083v1 (planar graphs without adjacent triangles), 2611.40501v1 (list-avoiding orientations), 2611.37757v3 (Alon-Tarsi analogue of Ohba's theorem), 2610.41820v1 (Alon-Tarsi number of 4-regular circulant graphs), 2608.19852v1 (signed list edge coloring in bounded treewidth).
- Zenodo API (most recent through 14 Dec 2026): recent entries address equitable list coloring (25168771), uniform multihypergraphs (25160216), and list Erdos-Nesetril for large degree/Ore-degree (25142995, 25143606, 25143988). None settle the general conjecture or the two-layer cycle family below.

Small open complete graphs after Schauz (2014, K_{p+1}), Rabern (2014, K_{10}), and Jafari (2026, K_{p-1} and K_{2p}):
Every even n < 50 is covered. The open even orders below 150 are:
50, 56, 64, 76, 92, 116, 120, 124, 144.
In particular, K_{50} (where 50 = 2 * 5^2 = 7^2 + 1 = 53 - 3) is the smallest open complete graph. Note that by Jafari's divisibility (n - 3)!! | S_n, S_{50} is divisible by 47!!, so primes p <= 47 divide S_{50} (with multiplicity >= 1), whereas p = 53 gives n = p - 3 with p not dividing 47!! or 49!.

## 2. Summary of Contributions and Honest Novelty Assessment

Status of our results:
1. Fully proved (elementary, self-contained): For every odd prime p, the signed count of orthomorphisms of F_p fixing 0 satisfies
   Phi_p^{(0)} = sum_{phi in S(F_p \ {0}), phi(u)-u distinct} sgn(phi) = -1 (mod p).
   Novelty assessment: This is closely tied to the classic signed transversal / Alon-Tarsi parity for cyclic Latin squares of prime order; it should be treated as a short self-contained lemma, not a new breakthrough.
2. Fully proved (exact reduction) + numerically verified conjecture (NOT yet proved for all p):
   Consider the two-layer (p+1)-regular simple graph on 2p vertices,
   G_p = (C_p disjoint union C_p) union (K_{p,p} - M_0),
   where p is an odd prime, each C_p is a cycle of step 1 on a copy of F_p, and M_0 = {{(x,0),(x,1)} : x in F_p}.
   This family is outside Jafari's G_D family (which requires complete layers K_p disjoint union K_p) and does not follow trivially from Galvin's theorem plus chi'(C_p) = 3 (coloring K_{p,p} - M_0 first leaves 2 colors on C_p, while coloring C_p first leaves p - 2 colors on K_{p,p} - M_0).
   We prove rigorously that weighted Burnside under the diagonal translation tau(x,i) = (x+1,i) yields:
   S(G_p) = T(G_p) = -2 * Omega_p (mod p),
   where
   Omega_p = sum_{phi in S(F_p \ {0,1}), phi(u)-u distinct mod p} sgn(phi).
   Thus, proving Omega_p != 0 (mod p) for all odd primes p would prove chi'_P(G_p) = chi'_l(G_p) = chi'(G_p) = p + 1 for all odd primes p.
   We verified by exact integer enumeration in C and Python that for all p in {3, 5, 7, 11, 13}:
   - Omega_p = (p - 1)/2 (mod p), so S(G_p) = -2 * Omega_p = 1 (mod p).
   - More generally, defining W(a, b) as the signed sum of bijections phi : F_p \ {0,a} -> F_p \ {0,b} with all differences phi(u) - u distinct mod p, we observed W(1, 1) = W(1, -1) = Omega_p and W(1, b) = 0 (over Z!) for every b in {2, ..., p-2}.
   However, we did NOT complete a general proof of Omega_p = (p - 1)/2 (mod p) or W(1, b) = 0 for all odd primes p. Thus the coloring theorem for G_p remains conditional on this single congruence.
3. Fully proved (exact algebraic identity): For the p x p circulant matrix M(x) with M_{ij} = x_{j-i mod p} restricted to the hyperplane sum_{d=0}^{p-1} x_d = 0, and omega a primitive p-th root of unity, setting f(z) = sum_{d=0}^{p-1} x_d z^d and g(z) = f(z)/(z-1), every codimension-2 minor satisfies:
   (-1)^{b+1} * p * det M_{{0,1},{0,b}}(x) = sum_{k=1}^{p-1} (omega^{-k} - omega^{k(b-1)}) * prod_{j != k} g(omega^j).
   This is verified numerically to 1e-15 precision for p in {3, 5, 7} and all b in {1, ..., p-1}.
4. Exploratory observations (negative/partial results recorded honestly):
   - For K_{2p} - (C_p disjoint union C_p), the diagonal translation trace T(d_0, d_1) is divisible by p, with orbit_sign(A, B, phi) = eps(A) eps(B) eps(phi) exactly. However, under independent layer rescaling (a, b), the relabeling sign from Jafari's Lemma 2.1 flips between a and -a (causing W(1, -1) = -W(1, 1) cancellation in the F_p^2 Burnside sum). Removing one cross matching M_0 avoids this cancellation and reduces to Q(p, 1, 1) = Total/p mod p (computed for p = 5, 7, 11: Q = 3, 15, 1143, residues 3, 1, 10 mod p). No closed-form evaluation of Q(p, 1, 1) mod p was found.
   - For K_{q+1} with q = p^r (e.g., q = 9, K_{10}), the additive group F_9 preserves Factorization signs and gives S_{10} = F_+(F_9) (mod 3), but direct enumeration of all 9 starters in F_9 gives F_+(F_9) = 9 = 0 (mod 3) (consistent with 7!! | S_{10}). For K_{50} (q = 49 = 7^2), 7^7 | 47!! | S_{50}, so a mod 7 argument cannot detect S_{50} != 0.
   - For G = (C_p disjoint union C_p) union union_{d in D} M_d with |D| = p - 2 and D = F_p \ {c, -c}, p = 11 and c = 4 gives T = -66 = 0 (mod 11), so individual proper deletions of size 2 do not always have nonzero tau-fixed trace mod p.
   - For s = 3 and s = 4 (partial orthomorphisms on F_p \ {0, ..., s-1}), the residues mod p for p in {5, 7, 11, 13} show no obvious simple closed form (s=3: -1, 3, 2, 6; s=4: 1, -3, -5, 6), indicating that s = 1 and s = 2 are genuinely special.

## 3. Proofs of Verified Results

### 3.1 Lemma (Signed Orthomorphisms of F_p Fixing 0)

Statement: For every odd prime p,
Phi_p^{(0)} = sum_{phi in O_p} sgn(phi) = -1 (mod p),
where O_p = {phi in S(F_p \ {0}) : u -> phi(u) - u is a bijection on F_p \ {0}}.

Proof:
Let (F_p, +) act on O_p by (a . phi)(u) = phi(u + a) - phi(a) for a in F_p, where we extend each phi in O_p to F_p by setting phi(0) = 0.
1. Well-defined: (a . phi)(0) = 0, and (a . phi)(u) - u = (phi(u + a) - (u + a)) - (phi(a) - a), which is a bijection on F_p fixing 0.
2. Group action: (b . (a . phi))(u) = (a . phi)(u + b) - (a . phi)(b) = phi(u + a + b) - phi(a + b) = ((a + b) . phi)(u).
3. Sign invariance: As a permutation of F_p, a . phi = tau_{-phi(a)} o phi o tau_a, where tau_t(x) = x + t. Since p is odd, every translation tau_t is a p-cycle and therefore even. Hence sgn(a . phi) = sgn(phi).
4. Fixed points: phi is fixed by all a in F_p iff phi(u + a) = phi(u) + phi(a) for all u, a in F_p, i.e., phi is an additive homomorphism of F_p. Thus phi(u) = c u for some c in F_p \ {0, 1}.
5. Sign of fixed points: By Zolotarev's lemma, sgn(u -> c u) = (c/p) (the Legendre symbol) on F_p^\times.
Every non-fixed orbit has size p, so:
Phi_p^{(0)} = sum_{c=2}^{p-1} (c/p) = (sum_{c=1}^{p-1} (c/p)) - (1/p) = 0 - 1 = -1 (mod p). QED.

### 3.2 Proposition (Reduction of G_p to Omega_p)

Let p be an odd prime and define V = V_0 disjoint union V_1 with V_i = F_p x {i}, ordered with (0,0) < ... < (p-1,0) < (0,1) < ... < (p-1,1). Let
G_p = (C_p disjoint union C_p) union (K_{p,p} - M_0),
where each C_p has edges {(x,i), (x+1,i)} and M_0 = {{(x,0),(x,1)} : x in F_p}. Then G_p is a simple (p+1)-regular graph on 2p vertices, and it is Class 1.

Statement:
S(G_p) = -2 * Omega_p (mod p),
where Omega_p = sum_{phi in S(F_p \ {0,1}), phi(u)-u distinct mod p} sgn(phi).

Proof:
Let tau(x,i) = (x+1,i) be the diagonal translation of order p.
1. Sign invariance: tau is a product of two p-cycles, so det(P_tau) = 1. It reverses 1 internal edge in each layer (namely {p-1, 0}) and 0 cross edges in the chosen vertex order, so iota_{G_p}(tau) = 2 is even. By Jafari's relabeling law (Lemma 2.1 of arXiv:2608.22895v2), tau preserves the Pfaffian sign eps(F) of every one-factorization F of G_p.
2. Weighted Burnside: Every nonidentity power of tau has the same fixed set of one-factorizations. Hence S(G_p) + (p - 1) T(G_p) = 0 (mod p), so S(G_p) = T(G_p) (mod p), where T(G_p) is the signed sum of tau-fixed one-factorizations of G_p.
3. Classification of tau-fixed factorizations: A tau-invariant perfect matching must be a single p-edge orbit (it has p edges and tau fixes no edge). An internal orbit is a p-cycle (2-regular on an odd layer), not a matching; a cross-edge orbit is M_d for some d in F_p \ {0}. A tau-fixed one-factorization has a = p + 1 = 1 (mod p) fixed factors. Since 0 <= a <= p - 1, this forces a = 1: exactly one matching M_e (e in F_p \ {0}) is fixed, and the remaining p factors form a single free orbit of size p.
4. Structure of the free orbit: Fix the unique factor F in the free orbit containing the edge {(0,0),(1,0)} in V_0. Its edge in V_1 must be {(t,1),(t+1,1)} for some t in F_p, and its cross edges form a bijection phi : U_0 -> U_1 where U_0 = F_p \ {0,1} and U_1 = F_p \ {t, t+1}, using each difference in F_p \ {0, e} exactly once. Summing differences modulo p gives:
   sum_{u in U_0} (phi(u) - u) = sum_{v in U_1} v - sum_{u in U_0} u = -(2t + 1) - (-1) = -2t (mod p),
   while sum_{d in F_p \ {0, e}} d = -e (mod p). Thus 2t = e (mod p) uniquely determines t (and hence e = 2t). Note that phi(u) = 1 - u (for t = 0, e = 0 excluded? Wait: for e = 0 we need t = 0, whereas for e != 0 we need a valid phi with missing pair {0, e}; in particular for p = 3, e = 1 gives t = 2, U_0 = {2}, U_1 = {1}, phi(2) = 1, missing {0,1} and e = 2 gives t = 1, U_0 = {2}, U_1 = {0}, phi(2) = 0, missing {0,2}).
5. Bijection with partial orthomorphisms: Shifting the codomain by -t, set psi(u) = phi(u) - t : F_p \ {0,1} -> F_p \ {0,1}. The differences psi(u) - u = phi(u) - u - t are all distinct and omit {-t, t} (since e = 2t). As e runs over F_p \ {0}, t runs over F_p \ {0}, so each pair {c, -c} with c in {1, ..., (p-1)/2} arises exactly twice (from t = c and t = -c).
6. Sign calculation: Each fixed matching M_e has crossing sign (-1)^m (where m = (p-1)/2), as in Jafari's Lemma 4.3. In the free orbit, each factor F_s (s in F_p) has one chord of length 1 (mod p) in V_0, one chord of length 1 (mod p) in V_1, and p - 2 cross edges. Under shift by s:
   - The cyclic shift of the cross-edge matching changes the number of inversions by p - 3 (even) whenever it wraps around, so its crossing parity is constant across all s in F_p and equals (-1)^{C(p-2, 2)} sgn(psi) (using that moving the codomain by -t is a cyclic shift of p-2 elements, preserving parity since p-3 is even).
   - Summing the number of cross edges straddled by the two layer edges over s = 0, ..., p-1 gives an even total (since each cross edge interacts with the wrap-around chords 0 and p-1 evenly in pairs).
   - Since p is odd, multiplying over s = 0, ..., p-1 gives orbit sign (-1)^{C(p-2,2)} sgn(psi).
   Combining with the fixed factor sign (-1)^m yields T(G_p) = (-1)^{m + C(p-2,2)} * 2 * Omega_p. Finally, for every odd p = 2m + 1,
   m + (2m - 1)(m - 1) = 3m^2 - 2m + 1 = m^2 + 1 = 1 (mod 2)
   Wait: check p = 3 (m = 1): 1 + 0 = 1 (odd). p = 5 (m = 2): 2 + 3 = 5 (odd). In general, (p-2)(p-3)/2 = (2m-1)(2m-2)/2 = (2m-1)(m-1), and m + (2m-1)(m-1) = m + m - 1 = 2m - 1 = 1 (mod 2).
   Therefore (-1)^{m + C(p-2,2)} = -1 for all odd p, giving T(G_p) = -2 * Omega_p and S(G_p) = -2 * Omega_p (mod p). QED.

Note: In step 6 above, the exact formula T(G_p) = -2 * Omega_p was verified directly against full orbit-sign enumeration for p = 3, 5, 7 (values: -2, +6, -6) and against full 1-factorization enumeration and the quantitative Combinatorial Nullstellensatz for G_3 (S(G_3) = -2, [prod x_e^3] P_{L(G_3)} = -48 = -4! * 2).

### 3.3 Exact Codimension-2 Minor Identity for Circulants

Let C = (x_{j-i mod p})_{i,j in F_p} on the hyperplane sum_{d=0}^{p-1} x_d = 0, with f(z) = sum_{d=0}^{p-1} x_d z^d and g(z) = f(z)/(z-1). For a primitive p-th root of unity omega, the eigenvalues of C are f(omega^k) with f(1) = 0. On the generic locus where f(omega^k) != 0 for all k != 0, the Moore-Penrose pseudoinverse is (C^+)_{uv} = (1/p) sum_{k=1}^{p-1} omega^{k(u-v)} / f(omega^k), and the inverse of the principal cofactor M_0 (deleting row 0 and column 0) satisfies
(M_0^{-1})_{b,1} = (C^+)_{b,1} - (C^+)_{0,1} - (C^+)_{b,0} + (C^+)_{0,0} = (1/p) sum_{k=1}^{p-1} (omega^{kb} - 1)(omega^{-k} - 1) / f(omega^k).
Multiplying by det M_0 = (1/p) prod_{j=1}^{p-1} f(omega^j) = prod_{j=1}^{p-1} g(omega^j) and using prod_{j != k} (omega^j - 1) = p / (omega^k - 1) gives:
(-1)^{b+1} * p * det M_{{0,1},{0,b}}(x) = sum_{k=1}^{p-1} (omega^{-k} - omega^{k(b-1)}) * prod_{j != k} g(omega^j).
(Note: the missing factor of 1/p spotted during numerical testing is accounted for on the left-hand side.)

## 4. Exact Verification Table

All values below were computed exactly using integer/rational arithmetic (Python 3.14 and C compiled with cc -O3, zero floating point except for the 1e-15 check of the complex roots-of-unity identity).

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
- Quantitative Combinatorial Nullstellensatz over {1,2,3,4} on L(G_3) (12 vertices, 36 edges) gives exact coefficient [prod x_e^3] P_{L(G_3)} = -48 = 4! * S(G_3), directly confirming 4-paintability of G_3.
- W(1, b) = 0 (exact integer 0) verified for all b in {2, ..., p-2} at p = 5, 7, 11, 13.
- For composite n = 9: W(1, 1) = -45, W(1, 2) = -36, W(1, 3) = 0, W(1, 4) = +36.

### 4.3 Missing-Difference Breakdown of Omega_p

For each phi contributing to Omega_p, its differences miss a pair {c, -c} with 1 <= c <= (p-1)/2:
- p = 3: c=1: 1 (count 1).
- p = 5: c=1: -1 (count 1), c=2: -2 (count 2).
- p = 7: c=1: 3 (count 3), c=2: 2 (count 6), c=3: -2 (count 6).
- p = 11: c=1: -87 (389), c=2: 38 (482), c=3: -54 (478), c=4: -66 (498), c=5: -2 (454).
- p = 13: c=1: -1033 (7161), c=2: 458 (8610), c=3: 214 (8694), c=4: 370 (8674), c=5: -14 (8642), c=6: 50 (8502).

### 4.4 Sign Parity and Zolotarev Verification

- Zolotarev sum sum_{c=2}^{p-1} (c/p) = -1 verified for all odd primes 3 <= p <= 23.
- Parity of m + C(p-2, 2) verified odd for all odd 3 <= p < 50.

## 5. Open Next Step

To upgrade the reduction for G_p = (C_p disjoint union C_p) union (K_{p,p} - M_0) to an unconditional infinite family for the online List Edge-Coloring Conjecture, it suffices to prove:
- Conjecture (verified for p = 3, 5, 7, 11, 13): For every odd prime p,
  Omega_p = (p - 1)/2 (mod p),
  or equivalently W(1, 1) + W(1, -1) = -1 (mod p).
- Stronger structural conjecture (verified for p = 5, 7, 11, 13): For every odd prime p and every b in {2, ..., p-2}, W(1, b) = 0 over Z. Note that for n = 9, W(1, b) = 0 only at b = 3 (and 6), while W(1, 2) = -W(1, 4) = -36; the natural map psi(x) = b^{-1} phi^{-1}(bx) pairs b with b^{-1} (up to reflection -b^{-1}), which explains W(1, 2) = -W(1, 4) at n = 9 and W(1, 2) = 0 at p = 5, 7, but does not by itself explain W(1, b) = 0 for all b in {2, ..., p-2} at p = 11, 13.
- Also open: verify the conjecture for p = 17 via optimized C/meet-in-the-middle computation, or derive the mod p congruence directly from the exact codimension-2 circulant minor identity in Section 3.3.
