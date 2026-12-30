> Priority note (30 December 2026). Earlier work: https://github.com/zxc676767/specht-interchange-comparison (commit of 29 December 2026, under two hours before ours) proves the conjecture for all weighted graphs on n = 4, as in Theorem A here, and for unweighted stars for all shapes. For weighted stars (Theorem B) we found no earlier answer.

# Target Report: alon-specht-comparison-two-thirds (arXiv:2610.22151)

Date: 2026-12-29
Source: Gil Alon, "Spectral comparison on Specht modules and mixing of the interchange process", arXiv:2610.22151v1 [math.PR], 15 Oct 2026 (27 pp.).
Target: Conjecture 1.5 (Section 1, p. 2; restated Section 4, p. 10).

## 1. Verified problem statement and status

For a weighted graph G = ([n], w) with nonnegative edge weights w_{ij} and a partition nu of n, the interchange-process Laplacian on the Specht module V_nu is

    L(G, nu) = rho_nu(sum_{i<j} w_{ij} (id - (ij))),

and lambda_min(G, nu) denotes its smallest eigenvalue. For nontrivial partitions tau, sigma of n, define

    C(tau, sigma) = inf_{G : lambda_min(G, sigma) > 0} lambda_min(G, tau) / lambda_min(G, sigma).

Exact verbatim statement of Conjecture 1.5 (p. 2):

    Conjecture 1.5. For all [n] != sigma >=_dom tau, we have C(tau, sigma) >= 2/3.

Here >=_dom denotes the dominance order on partitions of n.

Known results from arXiv:2610.22151:
- Theorem 1.3 (pp. 2, 9): C(tau, sigma) > 0 exists if and only if sigma >=_dom tau.
- Theorem 1.4 (pp. 2, 9): C(tau, sigma) >= 1 / n^3 for all nontrivial sigma >=_dom tau.
- Theorem 4.4 (p. 12): lambda_min(G, tau) >= (2/3) lambda_min(G, sigma) holds for all quasi-complete weighted graphs G (weights w_{ij} = a_j depending only on max{i, j}). This includes complete graphs and unweighted stars, but not non-uniformly weighted stars.
- Theorem 4.5 (p. 12): Sharpness. For every m >= 2, tau = [2, 1^{2m-2}], sigma = [2^m], and G the unweighted star on 2m vertices, lambda_min(G, tau) / lambda_min(G, sigma) = 2/3.
- Theorem 1.8 (pp. 3, 25): Conjecture 1.5 implies Oliveira's conjecture (Conjecture 1.6) that t_mix(G) <= A (log n) / gamma for every connected weighted graph G on n >= 2 vertices.
- Paper simulations (p. 2): checked all unweighted graphs for n <= 7 and random weighted graphs.

Status check (2026-12-29):
- `swarm5-finder/known.py`: could not read `~/Code/fama/main/proofs/open-problems-solved/problems.json` from the sandbox (permission denied); verified earlier in `swarm6/scout-helium/TARGETS6.md` with zero hits for `2610.22151`.
- Web, Zenodo, and Palomar searches for `2610.22151`, `alon-specht`, and "Spectral comparison on Specht modules" returned only the October 2026 arXiv preprint; no proof or counterexample was found.

## 2. New partial theorems proved

Conjecture 1.5 remains open in general. We found no counterexample, and we prove two exact, self-contained partial theorems not covered by Alon's paper.

Common preliminary identity: for any weighted graph G on [n] with total edge weight W(G) = sum_{i<j} w_{ij}, since [2, 1^{n-2}] is conjugate to [n-1, 1], we have rho_{[2, 1^{n-2}]} = sgn tensor rho_{[n-1, 1]}. Every transposition satisfies sgn((ij)) = -1, so I - rho_{[2, 1^{n-2}]}((ij)) = 2I - (I - rho_{[n-1, 1]}((ij))). Hence

    lambda_min(G, [2, 1^{n-2}]) = 2 W(G) - lambda_max(G),

where lambda_max(G) is the largest eigenvalue of the ordinary weighted graph Laplacian L(G) on R^n.

### Theorem A (Complete resolution of Conjecture 1.5 for all weighted graphs on n = 4)

For every weighted graph G on n = 4 vertices with nonnegative edge weights and all partitions tau, sigma of 4 with [4] != sigma >=_dom tau,

    lambda_min(G, tau) >= (2/3) lambda_min(G, sigma).

Moreover, for the unique pair not covered by the Caputo-Liggett-Richthammer theorem or the sign representation, namely (tau, sigma) = ([2, 1, 1], [2, 2]), equality lambda_min(G, [2, 1, 1]) = (2/3) lambda_min(G, [2, 2]) > 0 holds if and only if G is a positive scalar multiple of the unweighted star S_4.

Proof.
The pairs with sigma = [3, 1] satisfy lambda_min(G, tau) >= lambda_min(G, [3, 1]) by the Caputo-Liggett-Richthammer theorem. The pairs with tau = [1, 1, 1, 1] satisfy lambda_min(G, [1, 1, 1, 1]) = 2 W(G) >= lambda_max(G, sigma) >= lambda_min(G, sigma) since each I - rho_sigma((ij)) has norm at most 2. Pairs with tau = sigma are trivial. The only remaining pair is tau = [2, 1, 1], sigma = [2, 2].

Step 1 (Exact formula for lambda_min(G, [2, 2])). The Klein four-group V_4 is normal in S_4 with quotient S_4 / V_4 isomorphic to S_3. The irreducible representation rho_{[2, 2]} is the pullback of the standard 2-dimensional representation rho_{[2, 1]} of S_3, identifying each pair of opposite transpositions. Set

    a = w_{12} + w_{34},  b = w_{13} + w_{24},  c = w_{14} + w_{23},  W = a + b + c.

Then L(G, [2, 2]) is the Laplacian of the weighted triangle K_3(a, b, c) on the zero-sum subspace of R^3. Its two eigenvalues sum to 2W and have product 3(ab + bc + ca), so they are W +/- R, where

    R = sqrt(W^2 - 3(ab + bc + ca)) = sqrt(a^2 + b^2 + c^2 - ab - bc - ca).

Thus lambda_min(G, [2, 2]) = W - R. If lambda_min(G, [2, 2]) = 0 there is nothing to prove, so assume W > R (at least two of a, b, c are positive).

Step 2 (Reduction to a weighted star). Let x = (x_1, x_2, x_3, x_4) be a unit eigenvector of L(G) with eigenvalue lambda_max(G). Then sum x_i = 0 and sum x_i^2 = 1. By relabeling vertices, assume x_1 >= x_2 >= x_3 >= x_4. Replacing x by -x (and reversing the vertex order) if needed, assume x_1 + x_4 >= 0, so x_2 + x_3 = -(x_1 + x_4) <= 0. Then:
- (x_1 - x_2) - (x_3 - x_4) = 2(x_1 + x_4) >= 0 and x_3 - x_4 >= 0, so (x_1 - x_2)^2 >= (x_3 - x_4)^2.
- (x_1 - x_3) - (x_2 - x_4) = 2(x_1 + x_4) >= 0 and x_2 - x_4 >= 0, so (x_1 - x_3)^2 >= (x_2 - x_4)^2.
- x_1 - x_4 >= x_2 - x_3 >= 0, so (x_1 - x_4)^2 >= (x_2 - x_3)^2.

Let S be the weighted star centered at vertex 1 with edge weights w'_{12} = a, w'_{13} = b, w'_{14} = c (and all other weights 0). Then

    lambda_max(G) = x^T L(G) x = sum_{i<j} w_{ij} (x_i - x_j)^2 <= a (x_1 - x_2)^2 + b (x_1 - x_3)^2 + c (x_1 - x_4)^2 = x^T L(S) x <= lambda_max(S).

Step 3 (Weighted star bound). We must show 2W - lambda_max(S) >= (2/3)(W - R), equivalently

    lambda_max(S) <= mu := (4/3) W + (2/3) R.

By homogeneity, rescale (a, b, c) so that mu = 1. Let e_1 = a + b + c = W, e_2 = ab + bc + ca, and e_3 = abc. From 1 = (4/3) e_1 + (2/3) R with R = sqrt(e_1^2 - 3 e_2) >= 0, we obtain e_1 <= 3/4 and

    (3 - 4 e_1)^2 = 4(e_1^2 - 3 e_2)  ==>  e_2 = 2 e_1 - e_1^2 - 3/4.

Since e_2 >= 0, (2 e_1 - 1)(2 e_1 - 3) = 4 e_1^2 - 8 e_1 + 3 <= 0, so e_1 in [1/2, 3/4]. Moreover, W > R implies e_1 > 1/2. Since a, b, c <= e_1 <= 3/4 < 1, the matrix diag(a, b, c) - I is negative definite. Taking the Schur complement of L(S) - I on this block, lambda_max(S) <= 1 holds if and only if

    1 - e_1 >= a^2 / (1 - a) + b^2 / (1 - b) + c^2 / (1 - c) = (a / (1 - a) + b / (1 - b) + c / (1 - c)) - e_1,

i.e., a / (1 - a) + b / (1 - b) + c / (1 - c) <= 1. Clearing the positive denominator (1 - a)(1 - b)(1 - c) = 1 - e_1 + e_2 - e_3 gives

    e_1 - 2 e_2 + 3 e_3 <= 1 - e_1 + e_2 - e_3  <==>  4 e_3 <= 1 - 2 e_1 + 3 e_2.

Consider the cubic f(u) = (u - a)(u - b)(u - c) = u^3 - e_1 u^2 + e_2 u - e_3, and set u_0 = e_1 - 1/2. Direct substitution of e_2 = 2 e_1 - e_1^2 - 3/4 gives

    f'(u_0) = 3 u_0^2 - 2 e_1 u_0 + e_2 = 0,
    f''(u_0) = 6 u_0 - 2 e_1 = 4 e_1 - 3 <= 0.

Hence u_0 is the local maximum of f (or a triple root when e_1 = 3/4). Since f has three real roots, f(u_0) >= 0. Evaluating f(u_0) yields

    e_3 <= u_0^3 - e_1 u_0^2 + e_2 u_0 = (e_1 - 1/2)^2 (1 - e_1).

Setting t = 2 e_1 - 1 in (0, 1/2], we have

    1 - 2 e_1 + 3 e_2 - 4(e_1 - 1/2)^2 (1 - e_1) = (1/4)(2t - 3t^2 - 2t^2 + 2t^3) = (1/4) t (2 - t)(1 - 2t) >= 0.

This proves lambda_max(S) <= 1, and hence lambda_min(G, [2, 1, 1]) >= 2W - lambda_max(S) >= (2/3)(W - R) = (2/3) lambda_min(G, [2, 2]).

Step 4 (Equality case). For lambda_min(G, [2, 2]) > 0, we have t in (0, 1/2]. Equality requires t = 1/2, i.e., e_1 = 3/4, R = 0, and thus a = b = c = 1/4. For this star S, lambda_max(S) = 1 has unique unit eigenvector x = (3, -1, -1, -1) / sqrt(12) up to sign. On this vector, (x_1 - x_j)^2 = 4/3 for j in {2, 3, 4} while (x_j - x_k)^2 = 0 for j, k in {2, 3, 4}. Thus x^T L(G) x = x^T L(S) x forces all weight of each opposite pair to lie on the edge incident to vertex 1, so G is a positive scalar multiple of the unweighted star S_4. Q.E.D.

---

### Theorem B (All arbitrarily weighted stars, tau = [2, 1^{n-2}], all sigma >=_dom tau, all n >= 4)

For every n >= 4, every weighted star S(w) on [n] with center n and arbitrary nonnegative leaf weights w_1, ..., w_{n-1} >= 0, and every partition sigma of n with [n] != sigma >=_dom [2, 1^{n-2}],

    lambda_min(S(w), [2, 1^{n-2}]) >= (2/3) lambda_min(S(w), sigma).

Proof.
Relabel leaves so that w_1 <= w_2 <= ... <= w_{n-1}, and let W = sum_{i=1}^{n-1} w_i and w_max = w_{n-1}.

Step 1 (Lower bound on lambda_min(S(w), [2, 1^{n-2}])). If W = w_max (at most one positive edge), then lambda_max(S(w)) = 2W and lambda_min(S(w), [2, 1^{n-2}]) = 0. If W > w_max, set mu = W + w_max > w_max. Then

    sum_{i=1}^{n-1} w_i / (mu - w_i) <= sum_{i=1}^{n-1} w_i / W = 1,

so by the Schur complement of L(S(w)) - mu I on diag(w_1, ..., w_{n-1}) - mu I, we have lambda_max(S(w)) <= W + w_max. Hence in all cases,

    lambda_min(S(w), [2, 1^{n-2}]) = 2W - lambda_max(S(w)) >= W - w_max.

Step 2 (Upper bound on lambda_min(S(w), sigma)). If sigma = [2, 1^{n-2}], the theorem is trivial. For sigma != [n], [1^n], [2, 1^{n-2}], we construct a unit vector v in V_sigma (in Young's orthogonal form) satisfying

    (I - rho_sigma((n-1, n))) v = 0   and   <v, L(S_n, sigma) v> <= (3/2)(n - 2),

and moreover such that for every pi in S_{n-2}, the vector rho_sigma(pi) v has the same two expectation values. Here S_n is the unweighted star centered at n, and L(S_n, sigma) = sum_{i=1}^{n-1} (I - rho_sigma((i, n))).

Case 1: sigma has a removable horizontal domino, i.e., there exists a row r with sigma_r >= 2 and sigma_r - sigma_{r+1} >= 2 (taking sigma_{l+1} = 0, where l is the number of rows). Let b_1 = (r, sigma_r) and b_2 = (r, sigma_r - 1). Let v = v_T be any Gelfand-Tsetlin basis vector corresponding to a standard Young tableau T of shape sigma with n in b_1 and n - 1 in b_2. Since n - 1 and n are adjacent in the same row, rho_sigma((n-1, n)) v_T = v_T, so (I - rho_sigma((n-1, n))) v_T = 0. By Alon's Lemma 4.2 (or Jucys-Murphy eigenvalues), L(S_n, sigma) v_T = d v_T with

    d = n - 1 - cont(b_1) = n - 1 + r - sigma_r.

Since sigma_1 >= ... >= sigma_r >= 2, we have n >= r sigma_r >= 2r, so 2r - 2 sigma_r + 4 <= 2r <= n, which rearranges to d <= (3/2)(n - 2). Every pi in S_{n-2} fixes n - 1 and n, so it commutes with rho_sigma((n-1, n)) and preserves the subspace of tableaux with n in b_1 and n - 1 in b_2.

Case 2: sigma has no removable horizontal domino. Then the last row satisfies sigma_l = 1 and sigma_i - sigma_{i+1} <= 1 for all i. Since sigma != [1^n], sigma_1 >= 2. Let r = max{i : sigma_i >= 2}. Then 1 <= r <= l - 1, sigma_r = 2, sigma_{r+1} = 1, and sigma_l = 1. Both b_1 = (r, 2) and b_2 = (l, 1) are removable boxes in distinct rows and columns. Fix a standard Young tableau T_0 of shape mu = sigma \ {b_1, b_2} filled with {1, ..., n - 2}. Let v_1 be the basis vector with n in b_1 and n - 1 in b_2, and let v_2 be the basis vector with n in b_2 and n - 1 in b_1. Set

    rho_1 = 1 / (cont(b_1) - cont(b_2)) = 1 / (l - r + 1) in (0, 1/2],
    d_1 = n - 1 - cont(b_1) = n + r - 3,
    d_2 = n - 1 - cont(b_2) = n + l - 2.

On span{v_1, v_2}, Young's orthogonal form gives

    rho_sigma((n-1, n)) = [[rho_1, sqrt(1 - rho_1^2)], [sqrt(1 - rho_1^2), -rho_1]].

The unit vector v = alpha v_1 + beta v_2 with alpha = sqrt((1 + rho_1)/2) and beta = sqrt((1 - rho_1)/2) satisfies rho_sigma((n-1, n)) v = v, so (I - rho_sigma((n-1, n))) v = 0. Since d_1 - d_2 = -1 / rho_1,

    <v, L(S_n, sigma) v> = alpha^2 d_1 + beta^2 d_2 = (d_1 + d_2)/2 + (rho_1/2)(d_1 - d_2) = (d_1 + d_2 - 1)/2 = n - 3 + (r + l)/2.

Counting boxes by rows, the first r rows each have length at least 2 and the remaining l - r rows have length 1, so n >= 2r + (l - r) = r + l. Hence

    <v, L(S_n, sigma) v> = n - 3 + (r + l)/2 <= (3/2) n - 3 = (3/2)(n - 2).

For every pi in S_{n-2}, rho_sigma(pi) commutes with rho_sigma((n-1, n)) and preserves both V_{sigma \ b_1} and V_{sigma \ b_2}, on which L(S_n, sigma) acts as the scalars d_1 and d_2 respectively. Thus rho_sigma(pi) v has the same expectation values for I - rho_sigma((n-1, n)) and L(S_n, sigma).

Step 3 (S_{n-2} averaging). Define the unit-trace positive semidefinite matrix

    rho_avg = (1 / (n - 2)!) sum_{pi in S_{n-2}} rho_sigma(pi) v v^T rho_sigma(pi)^T.

Then tr((I - rho_sigma((n-1, n))) rho_avg) = 0, and tr(L(S_n, sigma) rho_avg) <= (3/2)(n - 2). Because S_{n-2} acts transitively on {1, ..., n - 2} by conjugation of (i, n), the quantity tr((I - rho_sigma((i, n))) rho_avg) is independent of i in {1, ..., n - 2}. Subtracting the i = n - 1 term gives

    tr((I - rho_sigma((i, n))) rho_avg) <= 3/2   for all i = 1, ..., n - 2.

Consequently,

    lambda_min(S(w), sigma) <= tr(L(S(w), sigma) rho_avg) = sum_{i=1}^{n-2} w_i tr((I - rho_sigma((i, n))) rho_avg) <= (3/2) sum_{i=1}^{n-2} w_i = (3/2)(W - w_max).

Combining Steps 1 and 3 yields lambda_min(S(w), [2, 1^{n-2}]) >= W - w_max >= (2/3) lambda_min(S(w), sigma). Q.E.D.

Note on tightness: in Case 2, equality r + l = n holds precisely for two-column partitions sigma = [2^r, 1^{l-r}] with r >= 1 and l > r, where the upper bound (3/2)(W - w_max) is tight (for example, on the unweighted star S_6 with sigma = [2, 2, 1, 1] or on S_{2m} with sigma = [2^m] in Case 1).

## 3. Numerical checks performed

All Python scripts were run under `$RCT_SWARM_TMP/alon-specht` (temporary files removed after reading the PDF).

1. All non-trivial, non-Aldous pairs (tau, sigma) for n = 4, 5, 6 (random weighted graphs plus Nelder-Mead optimization): minimum observed ratios were all >= 2/3. The tightest pairs were:
   - n = 4, ([2, 1, 1], [2, 2]): 0.666667 (unweighted star S_4).
   - n = 6, ([2, 1, 1, 1, 1], [2, 2, 2]): 0.666974 (near unweighted star S_6).
   - n = 6, ([2, 2, 1, 1], [2, 2, 2]): 0.666854 (near S_4 union K_2).
   - n = 5, ([2, 1, 1, 1], [2, 2, 1]): 0.750000.
   - n = 5, ([3, 1, 1], [3, 2]): 0.798491 (strictly below 4/5 = 0.8).

2. Selected pairs for n = 7 (10 pairs) and n = 8 (tau = [2, 1^6] against [2^4], [2^3, 1^2], [2^2, 1^4], [3, 2^2, 1], [3^2, 2], [4, 4]): no ratio below 2/3 was found.

3. Independent verification of Theorems A and B:
   - Theorem A: verified exact formula lambda_min(G, [2, 2]) = W - R (max error 1.51e-14 over 5,000 graphs), star reduction max_c lambda_max(S_c) >= lambda_max(G) (min gap 3.32e-3 W over 50,000 graphs), star inequality mu >= lambda_max(S) (min gap 9.66e-4 W over 50,000 graphs), and all algebraic identities in Steps 3 and 4 (error <= 2.5e-16).
   - Theorem B: verified S_{n-2} averaging upper bound for all non-trivial sigma up to n = 12 (max bound = 1.500000), and verified lambda_min(S(w), sigma) / (W - w_max) <= bound on 500 random weighted stars each for sigma in {(2,2), (3,2), (2,2,1), (3,2,1), (2,2,2), (2,2,1,1), (2,2,2,1)}.

## 4. Open directions for follow-up

- Full Conjecture 1.5 for general weighted graphs on n >= 5 remains open.
- Can Theorem B's S_{n-2} density-matrix averaging be extended to arbitrary weighted trees (using a leaf with smallest or largest incident edge weight), or to tau = [2, 1^{n-2}] on general weighted graphs?
- Note that the exact proofs of Theorems A and B are elementary and short, making them good candidates for Lean formalization if desired.
- For n = 5, ([3, 1, 1], [3, 2]) achieves a ratio strictly below 4/5 (0.798491); characterizing its exact infimum C([3, 1, 1], [3, 2]) could reveal the mechanism behind non-star minimizers.
