# Rota's Basis Conjecture: A One-Singular-Basis Extension in Odd Ranks and Application to Whirls

Date: 2026-12-30
Target: rota-basis-conjecture (G.-C. Rota 1989; R. Huang and G.-C. Rota, Discrete Math. 128 (1994), 225-236)
Primary reference checked: Eren Ercan, "Linear saturation for Rota's basis conjecture in every rank, and two copies in almost every even rank", arXiv:2612.11180v1 (7 Dec 2026).

## 1. Status Verification (through 29 Dec 2026)

Searches were run on the live arXiv API, web search, Hexagon Math (`hexagonmath.org`), and Zenodo. The PDF of arXiv:2612.11180v1 was downloaded to `$RCT_SWARM_TMP/rota-1989`, extracted for exact reference, and deleted immediately after extraction.

- arXiv API latest hits for Rota's basis conjecture: arXiv:2612.37886v1 (22 Dec 2026, Harvey, counterexample to Kahn's conjecture), arXiv:2612.13854v1 (8 Dec 2026, Kühn, random trees), arXiv:2612.11180v1 (7 Dec 2026, Ercan, linear saturation and regular matroids), arXiv:2612.11136v1 (7 Dec 2026, Ercan, dimension and characteristic p).
- Companion comparison with arXiv:2612.11136v1 (Section 6, p. 34, Theorem 33): in prime rank n = p, Theorem 33 already shows that any p - 1 integral bases with determinants prime to p (including any p - 1 bases of a rank-p regular matroid) admit a placement whose integer cofactor matrix H_sigma satisfies det(H_sigma) != 0 mod p, accepting any last basis B_1 over any characteristic-zero field without requiring v_2(det B_1) = 1 or full-support mod-2 right kernel. In composite odd rank n, Corollary 24 of arXiv:2612.11136v1 guarantees only q' - 1 rows where q' <= n + 1 is prime (for example, 6 < 8 rows for n = 9 and 12 < 14 rows for n = 15).
- Hexagon Math: partial results only (two-sums of rank at most 4 and rank 5 without 3-connected simplification; three repeated bases; common colorings with paving matroids).
- Zenodo: partial/computational deposits only (e.g., 5 Dec 2026 exact computation for five sequential bases of F_2^5; 13 Dec 2026 Lean 4 deposit on combinatorial orthogonality paradox).
- Full conjecture remains open for general matroids (and for general vector spaces over characteristic zero in odd ranks n >= 5).

## 2. Main Result

Ercan (arXiv:2612.11180v1, Theorem 14.1 and Corollary 14.6) proves that for n = m + 1 with m >= 2 even and nonzero Alon-Tarsi count AT(m), every tuple of n bases of a regular matroid of rank n admits a partition into n disjoint transversal bases (using common good reduction at p = 2, so every basis lies in GL_n(Z_(2))). Unconditionally, AT(m) != 0 holds for all even m <= 120 and for m = q - 1 and m = q + 1 for every odd prime q, covering all odd ranks n <= 121 and all ranks q and q + 2 for odd primes q.

We observe that Ercan's pivot argument (Lemma 14.3 and Proposition 14.4) does not require all n bases to have good reduction at p = 2. It extends cleanly to tuples in which one input basis B_1 has valuation 1 determinant over a discrete valuation ring of residue characteristic 2, provided every element of B_1 lies in the unique mod-2 circuit of B_1. Compared with arXiv:2612.11180v1 and arXiv:2612.11136v1 (Theorem 33), this gives a new extension in two settings: (i) every covered composite odd rank n = m + 1 with AT(m) != 0 (unconditionally all composite odd n <= 121, such as n = 9, 15, 21, 25, ..., 121, and infinitely many composite odd n = q + 2 for odd primes q == 1 mod 3), even when B_2, ..., B_n are totally unimodular; and (ii) every covered prime odd rank n = p when B_2, ..., B_p lie in GL_p(A) at residue characteristic 2 without having good reduction at p (for instance when p divides det(B_i) while 2 does not). Below, we also illustrate the method on rank-n whirls W^n, while noting in Section 3 that whirls themselves are transversal (hence strongly base-orderable) and therefore already resolved unconditionally by Davies and McDiarmid (1976) and Wild (1994); non-strongly-base-orderable applications instead arise from signed-graphic extensions such as M(K_{n+1}) augmented by a signed cycle basis R, or from non-unimodular tuples in GL_n(Z_(2)).

Theorem 1 (One full-circuit singular basis extension).
Let n = m + 1 with m >= 2 even such that the Alon-Tarsi count AT(m) is nonzero (unconditionally, every odd n <= 121 and every n in {q, q + 2} for odd primes q; every odd n >= 3 under the Alon-Tarsi conjecture). Let K be a field of characteristic zero, and let (A, m_A) be a discrete valuation ring in K with uniformizer pi and residue field k = A / m_A of characteristic 2 (for instance A = Z_(2), pi = 2, k = F_2). Let B_1, ..., B_n be n labelled bases of K^n. Suppose that in some ambient basis of K^n, after nonzero rescalings of individual vectors:
1. B_2, ..., B_n lie in GL_n(A);
2. B_1 lies in M_n(A) and satisfies v_pi(det B_1) = 1;
3. deleting any single vector from B_1 leaves n - 1 vectors that are linearly independent over k (equivalently, the unique nonzero right-kernel vector of the reduction B_1 mod m_A has full support [n]).

Then B_1, ..., B_n admit a partition into n disjoint transversal bases of K^n. Moreover, letting phi in (k^n)* \ {0} span the left kernel of B_1 mod m_A, for any basis vector e in B_n that is not the sole element of B_n on which phi is nonzero, the partition can be chosen to contain a transversal basis T with e in T.

Proof.
Change coordinates so that B_n is the standard basis (e_1, ..., e_n) of A^n. Hypotheses 1-3 are invariant under GL_n(A). Write B_i = (u_i^1, ..., u_i^n) with dual basis (f_i^1, ..., f_i^n) in (K^n)*. For i in {2, ..., m}, we have f_i^a in (A^n)* and the reductions satisfy sum_a bar(u_i^a) bar(f_i^a) = I_{k^n}.

For B_1, the assumption v_pi(det B_1) = 1 implies that B_1 mod m_A has rank n - 1 over k. Hence its left and right kernels over k are both 1-dimensional, spanned by nonzero vectors phi in (k^n)* and w in k^n respectively. Set tilde(f)_1^a = pi f_1^a. Writing B_1 = [u_1^1 ... u_1^n] with columns u_1^a, we have adj(B_1) B_1 = (det B_1) I_n and pi / det(B_1) is a unit in A, so the dual functionals tilde(f)_1^a are the rows of (pi / det B_1) adj(B_1) and therefore lie in (A^n)*. Modulo m_A, the matrix adj(B_1) has rank 1 and factors as a nonzero scalar multiple of w phi (column w in k^n times row phi in (k^n)*), because bar(B)_1 adj(bar(B)_1) = 0 and adj(bar(B)_1) bar(B)_1 = 0. Hence for each a in [n], row a of (pi / det B_1) adj(B_1) mod m_A is bar(tilde(f))_1^a = c w_a phi for a fixed unit c in k^*. By hypothesis 3, every coordinate w_a is nonzero, so c w_a lies in k^* for every a in [n] (when k = F_2, w_a = 1 for all a, so replacing phi by c phi gives bar(tilde(f))_1^a = phi uniformly; for general k of characteristic 2, bar(tilde(f))_1^a is a nonzero k^*-multiple of phi depending on a, which suffices below since only the single index a_1 selected in Step 4 is used).

Step 1 (Choose the pivot element). Since phi != 0 and B_n = (e_1, ..., e_n) is a basis of k^n, there exists l_0 in [n] with phi(e_{l_0}) != 0. Since n >= 2, choose any q in [n] \ {l_0}, and let e_q be the pivot element. Set W_0 = span_k(e_l : l != q), which has dimension m = n - 1. Then e_{l_0} lies in W_0, so phi|_{W_0} != 0. (If |supp(phi)| >= 2, any choice of q in [n] satisfies phi|_{W_0} != 0.)

Step 2 (Project to a hyperplane of W_0). Set v_0 = e_{l_0} in W_0 and W' = ker(phi|_{W_0}) subset W_0. Then dim_k W' = m - 1 >= 1, W_0 = <v_0> direct-sum W', and k^n = <e_q, v_0> direct-sum W'. Let P_tilde : k^n -> W' be the linear projection onto W' with kernel <e_q, v_0>. For each i in {2, ..., m} and every x in W',
  sum_{a=1}^n (P_tilde bar(u_i^a)) bar(f_i^a)(x) = P_tilde( sum_{a=1}^n bar(u_i^a) bar(f_i^a)(x) ) = P_tilde(x) = x.
Thus the m - 1 colour classes C_i = {(P_tilde bar(u_i^a), bar(f_i^a)|_{W'}) : a in [n]} satisfy the hypotheses of Ercan's Lemma 14.3 on W'.

Step 3 (Select from B_2, ..., B_m). By Lemma 14.3, there exist indices a_2, ..., a_m in [n] such that:
(a) (P_tilde bar(u_2^{a_2}), ..., P_tilde bar(u_m^{a_m})) is a basis of W';
(b) (bar(f_2^{a_2})|_{W'}, ..., bar(f_m^{a_m})|_{W'}) is a basis of (W')*.

From (a), the vectors u_2^{a_2}, ..., u_m^{a_m}, e_q are linearly independent over K. Indeed, given any nontrivial linear relation over K, scale so all coefficients lie in A with at least one unit, reduce modulo m_A, and apply P_tilde (which annihilates e_q). By (a) the coefficients of u_2^{a_2}, ..., u_m^{a_m} must vanish modulo m_A, leaving a unit multiple of e_q equal to 0, a contradiction.

From (b), the m functionals (phi|_{W_0}, bar(f_2^{a_2})|_{W_0}, ..., bar(f_m^{a_m})|_{W_0}) form a basis of W_0*. Indeed, if c_1 phi|_{W_0} + sum_{i=2}^m c_i bar(f_i^{a_i})|_{W_0} = 0 on W_0, restricting to W' (where phi vanishes) gives c_2 = ... = c_m = 0 by (b), and then evaluating at v_0 (where phi(v_0) != 0) gives c_1 = 0. Consequently, multiplying phi|_{W_0} by any nonzero scalar in k^* also yields a basis of W_0*.

Step 4 (Select from B_1 by Steinitz exchange). Since {u_2^{a_2}, ..., u_m^{a_m}, e_q} is a linearly independent set of size n - 1 in K^n and B_1 = {u_1^1, ..., u_1^n} is a basis of K^n, there exists a_1 in [n] such that T = (u_1^{a_1}, u_2^{a_2}, ..., u_m^{a_m}, e_q) is a basis of K^n (i.e., det(T) != 0 in K).

Step 5 (Permanent nonvanishing). Form the m x m matrix F with entries F_{il} = f_i^{a_i}(e_l) for 1 <= i <= m and l in [n] \ {q}. Let F_tilde be obtained from F by multiplying the first row by pi. Then F_tilde lies in M_m(A), and its reduction modulo m_A has rows (c w_{a_1}) phi|_{W_0}, bar(f_2^{a_2})|_{W_0}, ..., bar(f_m^{a_m})|_{W_0}. Since c w_{a_1} lies in k^* by hypothesis 3, these rows form a basis of W_0* by Step 3. Hence det(F_tilde) mod m_A != 0 in k. Because char(k) = 2, the permanent and determinant coincide modulo m_A:
  per(F_tilde) mod m_A = det(F_tilde) mod m_A != 0.
Thus per(F_tilde) != 0 in K, and since pi != 0, per(F) != 0 in K.

Step 6 (Apply Proposition 14.4). Because AT(m) != 0 with m even, rank m admits a homogeneous 1-fold determinant certificate over K. Applying Ercan's Proposition 14.4 with k = 1, pivot element e_q, and transversal basis T yields n disjoint transversal bases of B_1, ..., B_n containing T. QED.

## 3. Application to Rank-n Whirls and Parallel Extensions

Let W_n be the wheel graph on n + 1 vertices with spokes s_0, ..., s_{n-1} (connecting the hub to vertex i) and rim edges r_0, ..., r_{n-1} (connecting vertex i to vertex i + 1 mod n). The rank-n whirl W^n is obtained from the graphic matroid M(W_n) by relaxing the single rim circuit-hyperplane R = {r_0, ..., r_{n-1}} to a basis. For n >= 3, W^n is non-regular and ternary; for n >= 4, it is also non-binary and non-paving (it has triangle circuits). However, every whirl W^n (n >= 2) is a transversal matroid, presented on E = {s_0, ..., s_{n-1}, r_0, ..., r_{n-1}} by the n sets A_i = {s_i, r_i, r_{i-1 mod n}} for 0 <= i <= n - 1 (Oxley, Matroid Theory, 2nd ed., Section 8.4; Matthews, Quart. J. Math. Oxford Ser. (2) 28 (1977), 213-227), and every parallel extension of W^n is likewise transversal and therefore strongly base-orderable (Brualdi 1971; Ingleton and Piff 1973; Mason 1972). Consequently, Rota's basis conjecture is already resolved unconditionally for all whirls W^n and all their parallel extensions in every rank n >= 2 and for every t in {0, 1, ..., n} by Davies and McDiarmid (J. London Math. Soc. (2) 14 (1976), Theorem 2) and Wild (Adv. Math. 108 (1994), 336-345). Corollary 3 below is retained only as an illustrative alternative proof via Theorem 1 and Lemma 2 for t in {0, 1, n - 1, n}, not as a new resolution of whirls.

Lemma 2 (Integral representation of W^n).
For every n >= 2, define vectors in Z^n by s_i = e_i (0 <= i <= n - 1), r_i = e_i - e_{i+1} (0 <= i <= n - 2), and r_{n-1} = e_{n-1} + e_0. Then these vectors represent W^n over Q (and over every field of characteristic != 2), with det(R) = 2 and det(B) in {-1, +1} for every spanning tree B of W_n.

Proof.
For R = (r_0, ..., r_{n-1}), the matrix is upper bidiagonal with 1 on the diagonal, -1 on the superdiagonal, and +1 in entry (n - 1, 0). Cofactor expansion along the last row gives det(R) = 1 + (-1)^{n-1} (-1)^{n-1} = 2. For any spanning tree B of W_n, we prove det(B) in {-1, +1} by induction on |B cap R|. If |B cap R| = 0, then B = {s_0, ..., s_{n-1}} = I_n has determinant 1. Otherwise, B cap R is a nonempty proper subset of the rim cycle, hence a disjoint union of paths, each attached to the hub by exactly one spoke of B. Any path of length at least 1 has an endpoint v incident to no spoke of B and to exactly one rim edge r of B. In the matrix of B, column e_v has a single nonzero entry, equal to +-1, in row r. Expanding along column e_v removes r and e_v and reduces |B cap R| by 1; repeating yields a permutation matrix of the |B cap S| spokes, which has determinant +-1 (equal to +1 after matching row order to column order). Finally, any n-subset X containing a cycle of W_n other than R contains a fan cycle (s_a, r_a, ..., r_{b-1}, s_b), which is linearly dependent over Z (with coefficients +-1, since r_{n-1} differs from e_{n-1} - e_0 only in the sign of e_0, which is absorbed by reversing the sign of s_a on that side of the wrap). Thus det(X) = 0. QED.

Corollary 3 (Rota's basis conjecture for whirls with t in {0, 1, n - 1, n} copies of R).
Let W^n be the rank-n whirl (or any parallel extension of W^n).
1. For every even n with AT(n) != 0 (unconditionally, all even n <= 120 and n = q +- 1 for odd primes q), Rota's basis conjecture holds for all n bases of W^n (by Huang-Rota 1994, since W^n is Q-representable).
2. For every odd n = m + 1 with AT(m) != 0 (unconditionally, all odd n <= 121 and n in {q, q + 2} for odd primes q), Rota's basis conjecture holds for any n bases B_1, ..., B_n of W^n containing t in {0, 1, n - 1, n} copies of the rim basis R:
   - t = 0: all inputs lie in the regular matroid M(W_n); covered by Ercan Corollary 14.6.
   - t = 1: apply Theorem 1 with A = Z_(2), pi = 2, and B_1 = R using Lemma 2. Over F_2, the unique right-kernel vector of R is w = (1, ..., 1)^T (full support [n]) since r_0 + ... + r_{n-1} = 2 e_0 == 0 mod 2, and the unique left-kernel vector is phi = (1, ..., 1) in the spoke basis.
   - t = n - 1: write B_n = {c_1, ..., c_n} as row 1. Since B_n is a basis, its elements in R belong to distinct rim parallel classes. Pick a bijection sigma : [n] -> R such that sigma(j) = c_j whenever c_j lies in (parallel to) R, extend the single row (sigma(1), ..., sigma(n)) to an n x n Latin square on R (e.g., by cyclic shifts), and replace its first row by (c_1, ..., c_n). Every column j is either R (if c_j in R) or a spanning path of R plus one spoke (if c_j in S), both bases of W^n.
   - t = n: arrange the n copies of R as an n x n Latin square.

Note on scope of Corollary 3: for n = 3, {0, 1, n - 1, n} = {0, 1, 2, 3} covers all t. For n = 4, AT(4) != 0 covers all t via part 1. For odd rank n = 5 with t in {2, 3} copies of R, two rows of F_tilde both reduce modulo 2 to nonzero multiples of phi|_{W_0}, forcing det(F_tilde) == 0 mod 2; those cases lie outside the mod-2 proof in Corollary 3, though as noted above all whirls W^n and all t in {0, 1, ..., n} are already resolved unconditionally by strong base-orderability (Davies and McDiarmid 1976; Wild 1994).

## 4. Auxiliary Observation: Laplace Obstruction for Valuation-1 Matrices

For any matrix B_1 in M_n(A) with v_pi(det B_1) = 1, let I = supp(phi) and S_1 = supp(w) be the supports of the unique nonzero left- and right-kernel vectors of B_1 mod m_A. Then the submatrix B_1[I, S_1] cannot be identically zero.

Proof.
Suppose B_1[I, S_1] = 0, and put r = |I|. Expand det(B_1) by Laplace along the rows in I:
  det(B_1) = sum_{J in binom([n], r)} +- det(B_1[I, J]) det(B_1[I^c, J^c]).
If J meets S_1, then B_1[I, J] has a zero column and det(B_1[I, J]) = 0. If J is disjoint from S_1, then S_1 subset J^c; the rows of B_1[I, J] satisfy the nontrivial mod-m_A relation given by phi|_I (so det(B_1[I, J]) in m_A), and the columns of B_1[I^c, J^c] satisfy the nontrivial mod-m_A relation given by w|_{S_1} (so det(B_1[I^c, J^c]) in m_A). Hence every term lies in m_A^2, contradicting v_pi(det B_1) = 1. QED.

This obstruction may be useful for removing hypothesis 3 (full support of w) from Theorem 1 in future work.

## 5. Computational Verification

Independent Python scripts were run during this session (no repository files created outside this report):
1. Exhaustive determinant check of the Lemma 2 representation of W^n for n = 3, 4, 5: all 16, 45, 121 spanning trees have det in {-1, +1}, R has det = 2, and all non-bases have det = 0.
2. Constructive end-to-end verification of Steps 1-5 of Theorem 1 on W^3, W^4, W^5 (40 trials each, including the all-spokes and 1-spoke edge cases): 120/120 instances produced T with det(T) != 0 over Q and F_tilde with odd det and odd (hence nonzero) permanent.
3. Preliminary stress test of Theorem 1 without hypothesis 3 (general matrices B_1 with det(B_1) = 2 and random unimodular B_2, ..., B_n): 0/200 failures for n = 3, 4.

## 6. Next Steps

1. Remove hypothesis 3 (full support of w) from Theorem 1 to cover arbitrary B_1 with v_pi(det B_1) = 1 (and test whether the Laplace obstruction in Section 4 suffices).
2. Apply Theorem 1 and Lemma 2 to genuinely non-strongly-base-orderable matroid instances in composite odd ranks (such as signed-graphic extensions M(K_{n+1}) augmented by a signed cycle basis R in rank n = 9, which contain M(K_4) and satisfy det(R) = 2 with full-support mod-2 right kernel) and to non-unimodular tuples in GL_n(Z_(2)).
3. Formalize Theorem 1, Lemma 2, and the Section 4 Laplace obstruction in Lean 4 (building on a Lean formalization of Ercan's Lemma 14.3 and Proposition 14.4).
