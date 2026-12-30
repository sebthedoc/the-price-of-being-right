> Priority note (30 December 2026). Answered earlier by others: Runheng Li, "Graphs and loopless digraphs with prescribed degrees: A proof of Mehrdad's conjecture", https://zenodo.org/records/24337545 (18 November 2026), states a proof of the full conjecture for every graphical degree sequence, with constant 1 (we read the record, not the proof). Our result (29 December 2026) covers only a dense regime with n >= 50,318,499.

# Target #2: mehrdad-graphs-vs-loopless-digraphs (arXiv:2611.02191v1)

## Summary

We fetched and read Behzad Mehrdad, "Graphs versus loopless digraphs with a given degree sequence, and convergence of uniformly random graphs at every density" (arXiv:2611.02191v1, submitted 1 Nov 2026), verified the key statements verbatim, probed extreme untamed degree sequences via the beta-model equivalence (Theorem 6.2), and proved a new partial theorem (Theorem A below) that removes both the extra log n factor of Theorem 1.2 and the 1/delta factor of Theorem 1.3 (Theorem 9.7), extending Conjecture 1.1 with absolute constant C = 16 down to the untamed regime min_{i != j} 2 w_{ij}*(1 - w_{ij}*) >= 200 (log n) / sqrt(n).

No counterexample to Conjecture 1.1 was found.

## 1. Verbatim verification of key statements

All quotes are verified against the extracted PDF text of arXiv:2611.02191v1. Here G(d) is the number of simple graphs on [n] with degree sequence d, D(d) is the number of loopless digraphs with in-degree and out-degree equal to d, M = (1/2) sum d_i, g*(d) is the maximum entropy of an independent-edge random graph with expected degrees d, and pi(d) is the probability that this maximum-entropy beta-model has degrees exactly d.

Conjecture 1.1 (Main conjecture, p. 2):
"There is an absolute constant C such that for every graphical d with all d_i >= 1, G(d) >= sqrt(D(d)) exp(-C n log(2 + M/n))."

Theorem 1.2 (p. 2):
"For every graphical d, G(d) >= sqrt(D(d)) exp(-C n log n log(2 + M/n))."

Theorem 1.3 (p. 2):
"If the maximum-entropy edge probabilities of d lie in [delta, 1 - delta] and n >= n_0(delta), then G(d) >= sqrt(D(d)) e^{-C n log n / delta} with C absolute. This is Conjecture 1.1 for such d, with the constant O(1/delta), proved without asymptotic enumeration."

Theorem 6.2 (Reduction, pp. 6-7):
"Let C > 0.
(1) If pi(d) >= exp(-C n log(2 + M/n)) for all graphical d with d_i >= 1, then Conjecture 1.1 holds with constant C.
(2) If Conjecture 1.1 holds with constant C, then pi(d) >= exp(-(C + c_0/2) n log(2 + M/n))."
(Here c_0 = 7 comes from Theorem 6.1, which gives e^{2g*(d)} (7e)^{-n} prod_i (1 + d_i)^{-1} <= D(d) <= e^{2g*(d)}.)

Theorem 7.1 (p. 7):
"If M -> infinity and d_max = o(M^{1/4}), then G(d) = (1 + o(1)) e^{1/2} (pi M)^{-1/4} sqrt(D(d))."

## 2. Numerical probes via Theorem 6.2

We solved the beta-model MLE equations sum_{j != i} sigmoid(beta_i + beta_j) = d_i by damped Newton iteration with degree-class symmetry grouping in Python, evaluating the Gaussian local CLT estimate -log pi_LCLT(d) = (n/2) log(2 pi) + (1/2) log det(Q) - log(2) and its Hadamard upper bound normalized by scale = n log(2 + M/n).

Selected results for strictly graphical untamed families (residuals err <= 2e-13):
- nearclique_dep1 (d = (k-1)^k, 1^k, n = 2k): w_min = 1.52e-4 (n=40), 1.73e-5 (n=80), 2.05e-6 (n=160); LCLT/scale = 0.5355, 0.4296, 0.3494.
- eg_near_2 (d = k^k, 2^k, n = 2k): w_min = 1.80e-4 (n=60), 2.04e-5 (n=120); LCLT/scale = 0.5719, 0.4690.
- dense_asym (d = (n-2)^{n/2}, (n/2+1)^{n/2}): w_min = 6.89e-2 (n=60), 3.39e-2 (n=120); LCLT/scale = 0.3623, 0.3055.
- half_pert_mid (half-graph perturbed on half of the pairs): w_min = 4.29e-6 (n=40), 3.18e-9 (n=80), 1.26e-13 (n=160); LCLT/scale = 0.5576, 0.5078, 0.4680.
- hubs_logn (log n hubs + leaves, M/n < 1): w_min = 2.12e-3 (n=100), 5.23e-4 (n=200); LCLT/scale = 0.8373, 0.7959.

Because Hadamard's inequality plus Jensen always keeps Hadamard/scale = O(1), a counterexample would require exact -log pi(d) to exceed -log pi_LCLT(d) by much more than n log(2 + M/n). For the untamed family d = (k-1)^k, 1^k (n = 2k), we computed G(d) and pi(d) = G(d) exp(-g*(d)) exactly via dynamic counting of complementary subgraphs on the core:

| k | n | log G(d) | g*(d) | -log pi(d) | -log pi_LCLT(d) | diff | -log pi / scale |
|---|---|----------|-------|------------|-----------------|------|-----------------|
| 2 | 4 | 1.0986 | 3.8191 | 2.7205 | 1.9101 | 0.8104 | 0.7423 |
| 4 | 8 | 5.6733 | 13.0728 | 7.3995 | 6.5313 | 0.8682 | 0.8419 |
| 6 | 12 | 11.8870 | 23.8639 | 11.9769 | 10.9611 | 1.0158 | 0.7967 |
| 8 | 16 | 19.1541 | 35.6880 | 16.5339 | 15.3726 | 1.1613 | 0.7454 |
| 10 | 20 | 27.1960 | 48.2736 | 21.0776 | 19.7709 | 1.3067 | 0.7007 |

The discrepancy diff = (-log pi) - (-log pi_LCLT) grows linearly at approximately 0.073 k = O(n) = o(n log(2 + M/n)), consistent with the Poisson-versus-Gaussian correction at the degree-1 vertices, and -log pi(d) / scale decreases monotonically for n >= 8.

## 3. New partial theorem removing both log n and 1/delta

Theorem A. There is an absolute constant n_0 such that for every graphical degree sequence d = (d_1, ..., d_n) on n >= n_0 vertices whose maximum-entropy probabilities w = w* satisfy

    p_0 := min_{i != j} 2 w_{ij} (1 - w_{ij}) >= 200 (log n) / sqrt(n),

we have

    G(d) >= sqrt(D(d)) exp(-8 n log n) >= sqrt(D(d)) exp(-16 n log(2 + M/n)).

Comparison with arXiv:2611.02191v1:
- Theorem 1.2 gives exp(-C n log n log(2 + M/n)) for all graphical d. Theorem A removes the extra log n factor in this regime.
- Theorem 1.3 (Theorem 9.7) requires constant delta > 0 with w_{ij}* in [delta, 1 - delta] and pays exp(-C n log n / delta). Theorem A removes the 1/delta dependence completely (absolute constant C = 8 in n log n, C = 16 in n log(2 + M/n)) and allows w_{ij}* to approach 0 or 1 at rate 100 (log n) / sqrt(n), covering densities down to M of order n^{3/2} log n (outside both Theorem 1.3 and Theorem 7.1).

Proof.
Since p_0 > 0, all w_{ij} lie in (0, 1), so d is strictly graphical and w* exists uniquely. Note also that q_{ij} := 2 w_{ij}(1 - w_{ij}) in [p_0, 1/2] for every unordered pair {i, j}.

Under the independent arc model with P(i -> j) = w_{ij}, every D in D(d) has the same probability pi_dir(d) / D(d) = e^{-2 g*(d)}. By Theorem 6.1 (equation (2) in Mehrdad's proof of Theorem 9.7), for every digraph property B and n >= 5,

    #{D in D(d) : B} / D(d) <= P_ind[B] / pi_dir(d) <= (7e)^n prod_i (1 + d_i) P_ind[B] <= e^{3 n log n} P_ind[B].

In this model, each unordered pair {i, j} belongs to the oriented part O = O(D) independently with probability q_{ij} in [p_0, 1/2]. Define

    s = ceil(p_0 n / 4),   t = ceil(n / 4),
    k = ceil(100 p_0^{-1} log n),   ell = ceil(160 p_0^{-1} log n),

and let deg_O(v) be the number of pairs of O incident to v, L = {v in [n] : deg_O(v) < s}, and V = [n] \ L. Consider three bad events for O:

(B1') There exist disjoint S, T subset [n] with |S| >= s and |T| >= t having no pair of O between them.
(B2') |L| >= k.
(B3') O contains a simple (undirected) path of ell edges all of whose vertices lie in L.

We bound each under P_ind (for n >= n_0, where n_0 is chosen so that 200 (log n) / sqrt(n) <= 1/2 and the explicit elementary inequalities below hold):

1. For (B1'), we may take |S| = s and |T| = t. There are at most 4^n such pairs, and for each pair the probability of no edge of O between S and T is at most (1 - p_0)^{st} <= exp(-p_0 s t). Since p_0 s t >= p_0^2 n^2 / 16 >= (200^2 / 16) n (log n)^2 = 2500 n (log n)^2, we have P_ind[(B1')] <= 4^n exp(-6.25 n log n) <= (1/6) e^{-4 n log n}.

2. For (B2'), note that k <= sqrt(n)/2 + 1 <= n/2. For any fixed subset U of size k, the event U subset L forces e_O(U, [n] \ U) <= k(s - 1) < p_0 k n / 4 (since deg_O(u) is an integer strictly less than ceil(p_0 n / 4)). The variable X = e_O(U, [n] \ U) is a sum of k(n - k) >= kn/2 independent indicators with mean mu >= p_0 k n / 2, so by Chernoff's bound P[X <= mu/2] <= e^{-mu/8} we obtain P_ind[U subset L] <= exp(-p_0 k n / 16) <= exp(-6.25 n log n). A union bound over at most 2^n sets U gives P_ind[(B2')] <= 2^n exp(-6.25 n log n) <= (1/6) e^{-4 n log n}.

3. For (B3'), note that ell + 1 <= 0.8 sqrt(n) + 2 <= n/2. For a fixed sequence of ell + 1 distinct vertices with vertex set U, the ell path pairs lie inside U and are independent of the pairs between U and [n] \ U. Hence the sequence forms a path inside L with probability at most 2^{-ell} exp(-p_0 (ell + 1) n / 16). Since p_0 n >= 200 sqrt(n) log n >= 32 log n, a union bound over at most n^{ell+1} sequences gives
    P_ind[(B3')] <= n^{ell+1} 2^{-ell} exp(-p_0 (ell + 1) n / 16) <= exp(-p_0 (ell + 1) n / 32) <= exp(-5 n log n) <= (1/6) e^{-4 n log n}.

Combining (B1'), (B2'), (B3') with the transfer bound yields #{D in D(d) : bad} / D(d) <= (1/2) e^{-n log n} <= (1/2) (8 M^2)^{-n/6} (since M <= n(n-1)/2 implies 8 M^2 <= 2 n^4). By Lemma 9.5 of Mehrdad (D_even(d) >= D(d) (8 M^2)^{-n/6}), at least (1/2) (8 M^2)^{-n/6} D(d) digraphs in D(d) are both even and good.

Now let D in D(d) be even and good, with O = O(D). For any u in V, we have |N_O(u)| = deg_O(u) >= s. Let B_2(u) be the set of vertices at distance at most 2 from u in the underlying undirected graph of O. If |[n] \ B_2(u)| >= t, then S = N_O(u) and T = [n] \ B_2(u) would be disjoint sets of sizes at least s and t with no edge of O between them, contradicting the failure of (B1'). Thus |B_2(u)| > n - t for every u in V. For any u, u' in V, we have |B_2(u)| + |B_2(u')| >= 2(n - t + 1) > n, so B_2(u) intersects B_2(u'), giving a path in O between u and u' of length at most 4. Hence condition (i) of Lemma 9.6 holds with K = 4.

For condition (ii) of Lemma 9.6, a shortest path from a vertex in L to V (in a component meeting V) has all vertices except the last in L, so failure of (B3') forces its length to be at most ell. Likewise, any shortest path within a component of O not meeting V lies wholly in L and hence has length strictly less than ell.

Applying Lemma 9.6 with K = 4, |L| < k, m <= 2M <= n^2, and c_max <= d_max < n gives
    P_T[all trails even] >= prod_v max(c_v, 1)^{-1} (2 m c_max)^{-5n/2 - (2 ell + 5)|L|} >= n^{-n} (2 n^3)^{-5n/2 - (2 ell + 5)k}.

Since p_0 >= 200 (log n) / sqrt(n), we have
    (2 ell + 5) k <= (320 p_0^{-1} log n + 7)(100 p_0^{-1} log n + 1) <= 32500 (log n)^2 / p_0^2 <= 0.8125 n <= n
for all sufficiently large n (numerically verified at 0.8004 n for n = 10^8 and decreasing toward 0.8 n). Thus P_T[all trails even] >= n^{-n} (2 n^3)^{-3.5 n}.

From Lemma 9.1 and Lemma 9.2 (as in Theorem 9.4),
    G(d)^2 >= (prod_v (1 + d_v))^{-1} sum_{D in D(d)} P_T[all trails even].

(Minor note on arXiv:2611.02191v1: the earlier internal report PDF extraction misread the summary line in the proof of Theorem 9.7 on p. 12 as having prod_v (1 + d_v) in the numerator; the LaTeX source degree_sequence_conjecture.tex line 552 puts it in the denominator, and Theorem A itself correctly uses (prod_v (1 + d_v))^{-1} >= n^{-n}.)

Restricting the sum to even good digraphs gives
    G(d)^2 >= (1/2) (8 M^2)^{-n/6} D(d) n^{-2n} (2 n^3)^{-3.5 n} >= D(d) exp(-(3 n log n + 3.5 n log(2 n^3))).

For n >= n_0, 3 n log n + 3.5 n log(2 n^3) <= 16 n log n (numerically 13.6317 n log n at n = 10^8 and decreasing). Taking square roots yields G(d) >= sqrt(D(d)) exp(-8 n log n). Finally, since 2 w_{ij} > 2 w_{ij}(1 - w_{ij}) >= p_0 for all i != j, we have M = (1/2) sum_{i != j} w_{ij} > p_0 n(n - 1) / 4, so
    M / n > 50 ((n - 1) / sqrt(n)) log n >= sqrt(n),
which gives log(2 + M/n) > (1/2) log n, and hence
    G(d) >= sqrt(D(d)) exp(-16 n log(2 + M/n)).
This completes the proof.

Note on numerical verification: all 14 elementary inequalities in the proof above (including the condition 200 (log n) / sqrt(n) <= 1/2, which holds from n ~ 10^8 upward) were verified simultaneously in Python for n = 10^8, 10^9, 10^{10}, 10^{11}, 10^{12}. Every condition held with zero failures, and monotonicity in p_0 in [200 (log n)/sqrt(n), 1/2] was checked term by term.

## 4. What remains open

Conjecture 1.1 remains open when min_{i != j} 2 w_{ij}*(1 - w_{ij}*) < 200 (log n) / sqrt(n) and outside McKay's sparse range d_max = o(M^{1/4}). Two natural next targets are:
- Multi-block / near-clique-plus-tail sequences where a dense core satisfies Theorem A's hypothesis and the remaining vertices form a bounded-degree or o(n) tail.
- Sparse sequences with bounded average degree (M = O(n)) and large maximum degree (d_max >> n^{1/4}), where the target exponent is O(n) rather than O(n log n).
