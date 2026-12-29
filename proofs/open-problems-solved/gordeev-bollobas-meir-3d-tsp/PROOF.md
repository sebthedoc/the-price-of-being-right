# Target #5: gordeev-bollobas-meir-3d-tsp (arXiv:2611.03403)

## 1. Source verification and status

Source paper: "Open problems from the Length Optimization event at MDS 2026", collected by Yana Teplitskaya et al., arXiv:2611.03403 (November 2026, math.MG / math.OC), Section 4 ("Question of Alexey Gordeev"), Question 4.1, p. 6.

Exact verbatim statement (p. 6):
"Question 4.1. What is the minimal C such that for any set of n points X subset [0, 1]^3 in the three-dimensional unit cube, there is a tour x_1, ..., x_n through these n points with sum_{i=1}^n |x_i - x_{i+1}|^3 <= C? Here, x_{n+1} = x_1 and |x - y| is the Euclidean distance between x and y. Is C = 2^{7/2} ?"

Notation: Following Gordeev (arXiv:2603.22010), let S_k(E) = sum_{e in E} |e|^k and S_k^{HC} = sup { min_H S_k(H) : X subset [0, 1]^k finite }. Question 4.1 asks whether S_3^{HC} = 2^{7/2} = 8 sqrt(2) approx 11.3137085.

Prior bounds for k = 3:
- Lower bound (Balogh, Clemen, and Dumitrescu, Algorithmica 86(9):3054-3078, 2024, Theorem 1.3(i)): S_3^{HC} >= 4 * (sqrt(2))^3 = 2^{7/2} approx 11.3137085, attained by the 4 even-parity vertices {(0,0,0), (0,1,1), (1,0,1), (1,1,0)}. This refuted the original Bollobas-Meir (1992) conjecture 2 * 3^{3/2} = 6 sqrt(3) approx 10.3923048.
- Bollobas and Meir (1992) upper bound: (2/3) * 9^3 * 3^{3/2} = 1458 sqrt(3) approx 2525.33.
- Gordeev (2025, EUROCOMB'25) Christofides-based bound: 1.28 * 5.059^3 * 3^{3/2} approx 861.4.
- Gordeev (arXiv:2603.22010, March 2026, Theorem 1.9(a) with t = 1): S_3^{HC} <= 2(2t+1)(1+1/t)^{3/2} * 3^{3/2} = 6 * 2^{3/2} * 3^{3/2} = 36 sqrt(6) approx 88.1816. (Theorem 1.9(b) gives 2e(3+1) * 3^{3/2} approx 112.997; Appendix A Theorem A.2 gives 24 * 3^{3/2} = 72 sqrt(3) approx 124.71.)

Status check (2026-12-29): Web searches on arXiv, Zenodo, Palomar, and GitHub found no resolution of Question 4.1 beyond arXiv:2603.22010 (which resolves the large-k asymptotics S_k^{HC} = k^{k/2}(2 + o_k(1)) only).

## 2. New upper bound on S_3^{HC}

We improve Gordeev's (2026) exact upper bound S_3^{HC} <= 36 sqrt(6) approx 88.1816 using the same 3-fold ball packing of an S_2-minimal Hamiltonian cycle, but replacing the enclosing ball B_{sqrt(3)/2}(0) and half-balls hB_{1/sqrt(8)}^e with the intersection of the full balls B_{1/sqrt(8)}^e with the unit cube [0, 1]^3 (or a slightly enlarged cube [-c, 1+c]^3).

### Theorem 1 (elementary, fully analytic proof)

S_3^{HC} <= 144 sqrt(2) / pi approx 64.8228.

This improves Gordeev (2026, Theorem 1.9(a), t=1) by 26.5% and Theorem 1.9(b) by 42.6%.

Proof:
For |X| <= 2, S_3(H) <= 2 * 3^{3/2} approx 10.3923 < 64.82. Assume |X| >= 3 and X subset [0, 1]^3 consists of distinct points. Let H be a Hamiltonian cycle on X minimizing S_2(H) = sum_{e in H} |e|^2. By Gordeev (2026, Lemma 4.1 and Proposition 4.3 with t = 1), for alpha = 1/sqrt(8), the family of open balls B_alpha^H = { B_{alpha|e|}(m_e) : e in H } is a 3-fold packing in R^3, where m_e = (a+b)/2 for e = ab. (Indeed, if a point x lay in four open balls for edges e_1, e_2, e_3, e_4 in cyclic order, then |m_{e_1} - m_{e_3}|^2 <= 2(|m_{e_1}-x|^2 + |m_{e_3}-x|^2) < (|e_1|^2 + |e_3|^2)/4 and similarly for e_2, e_4, contradicting Lemma 4.1.)

Intersecting each ball with [0, 1]^3 preserves the 3-fold packing property inside [0, 1]^3, so

  sum_{e in H} Vol(B_{alpha|e|}(m_e) cap [0, 1]^3) <= 3 * Vol([0, 1]^3) = 3.

It suffices to prove that for every edge e = ab with distinct a, b in [0, 1]^3, setting r = |e|/sqrt(8),

  Vol(B_r(m_e) cap [0, 1]^3) >= (1/4) Vol(B_r(m_e)).    (*)

Let d_i = |a_i - b_i| in [0, 1] for i = 1, 2, 3. Since a_i, b_i in [0, 1], we have d_i/2 <= m_{e,i} <= 1 - d_i/2. Fix the other two coordinates (x_j, x_k); the 1D cross-section of B_r(m_e) is an interval [m_{e,i} - rho, m_{e,i} + rho], whose intersection length with [0, 1] is non-decreasing in m_{e,i} on [0, 1/2] and symmetric about 1/2. Shifting each coordinate m_{e,i} to d_i/2 therefore cannot increase Vol(B_r(m_e) cap [0, 1]^3).

Rescaling by 1/r around d/2 maps B_r(d/2) to the unit ball B_1(0) and [0, 1]^3 to the box prod_{i=1}^3 [-u_i, v_i], where

  u_i = d_i / (2r) = sqrt(2) * d_i / |e| >= 0,
  v_i = (2 - d_i) / (2r) = sqrt(2) * (2 - d_i) / |e| >= 0,

satisfying u_1^2 + u_2^2 + u_3^2 = 2 and v_i >= u_i (since d_i <= 1).

Case 1: max_i u_i >= 1. Without loss of generality assume u_3 >= 1. Equivalently, d_1^2 + d_2^2 <= d_3^2, so |e|^2 <= 2 d_3^2 and sqrt(2)/|e| >= 1/d_3. Hence for every i in {1, 2, 3},

  v_i = sqrt(2) * (2 - d_i) / |e| >= (2 - d_i) / d_3 >= 2 - d_i >= 1,

since d_3 <= 1 and d_i <= 1. Thus the upper walls x_i <= v_i and the lower wall x_3 >= -u_3 do not cut B_1(0) at all. Since u_1, u_2 >= 0, the quarter-ball { x in B_1(0) : x_1 >= 0, x_2 >= 0 } is contained in B_1(0) cap prod_{i=1}^3 [-u_i, v_i], yielding (*) with equality at d = (0, 0, 1).

Case 2: max_i u_i < 1. Consider the lower spherical caps C_i = { x in B_1(0) : x_i < -u_i } and upper spherical caps D_i = { x in B_1(0) : x_i > v_i }. For any i != j, u_i^2 + u_j^2 = 2 - u_k^2 > 1, so C_i and C_j are pairwise disjoint. Using the exact spherical cap volume fraction phi(u) = (2 - 3u + u^3)/4 for u in [0, 1], and noting that u_i(3 - u_i^2) >= 2 u_i >= 2 u_i^2 for u_i in [0, 1], we get

  sum_{i=1}^3 Vol(C_i) / Vol(B_1(0)) = 3/2 - (1/4) sum_{i=1}^3 u_i(3 - u_i^2) <= 3/2 - (1/2) sum_{i=1}^3 u_i^2 = 1/2.

For the upper caps, since d_i <= 1 and |e| <= sqrt(3), we have v_i >= sqrt(2/3), so

  Vol(D_i) / Vol(B_1(0)) <= phi(sqrt(2/3)) = (2 - (7/3) sqrt(2/3)) / 4 approx 0.02371 < 1/40.

By the union bound,

  Vol(B_1(0) cap prod_{i=1}^3 [-u_i, v_i]) / Vol(B_1(0)) >= 1 - 1/2 - 3/40 = 17/40 = 0.425 > 1/4.

This proves (*). Substituting Vol(B_r(m_e)) = (4 pi / 3) (|e|^3 / 8^{3/2}) = (pi / (12 sqrt(2))) |e|^3 gives

  (pi / (48 sqrt(2))) * S_3(H) <= 3,   so   S_3(H) <= 144 sqrt(2) / pi approx 64.8228. QED.

### Numerical optimization: enlarged cube [-c, 1+c]^3

Using the same full-ball packing B_{1/sqrt(8)}^H intersected with [-c, 1+c]^3 (volume (1+2c)^3), Gauss-Legendre integration over c in [0, 0.35] shows the bound is minimized near c = 0.12:

| c | Vol([-c, 1+c]^3) | min fraction | worst d | S_3^{HC} upper bound |
|---|---|---|---|---|
| 0.00 | 1.0000 | 0.250000 | (0, 0, 1) | 64.8228 |
| 0.05 | 1.3310 | 0.364843 | (0, 0, 1) | 59.1208 |
| 0.08 | 1.5609 | 0.440838 | (0, 0, 1) | 57.3803 |
| 0.10 | 1.7280 | 0.493635 | (0, 0, 1) | 56.7290 |
| 0.12 | 1.9066 | 0.547614 | (0, 0, 1) | 56.4233 |
| 0.15 | 2.1970 | 0.629662 | (0, 0, 1) | 56.5445 |
| 0.20 | 2.7440 | 0.763984 | (0, 0, 1) | 58.2060 |

At c = 0.12, the worst edge is d = (0, 0, 1) (giving a = b = 0.12 sqrt(8) = 0.339411 in the Case 1 strip bound B_1(0) cap {x_1 >= -a, x_2 >= -b}), while in Case 2 (max_i u_i < 1) the upper caps vanish identically (v_min = sqrt(2/3) + 0.12 sqrt(8/3) approx 1.0125 > 1) and the remaining volume is at least 0.7286 > 0.5476. A formal proof of the c = 0.12 bound only requires verifying analytically (or with interval arithmetic) that vol(B_1(0) cap {x_1 >= -a, x_2 >= -b}) is minimized at (d_1, d_2) = (0, 0) on the compact disk d_1^2 + d_2^2 <= 1, where a = sqrt(2)(d_1 + 2c)/sqrt(1+d_1^2+d_2^2) and b = sqrt(2)(d_2 + 2c)/sqrt(1+d_1^2+d_2^2).

By contrast, intersecting half-balls hB_{1/sqrt(8)}^e with [-c, 1+c]^3 cap B_{sqrt(3)/2}(1/2) gives a weaker optimum (approx 61.92 at c = 0.05).

## 3. Computational lower bound search

We searched for finite point sets X subset [0, 1]^3 with S_3^{HC}(X) > 2^{7/2} approx 11.3137085 using exact Held-Karp dynamic programming for minimum-sum-of-cubes Hamiltonian cycles:
- Exhaustive check of all 247 subsets of the 8 cube vertices of size k = 2..8: best values are 10.392305 (k=2), 9.024580 (k=3), 11.313708 (k=4, even/odd parity corners), 10.485281 (k=5), 9.656854 (k=6), 8.828427 (k=7), 8.000000 (k=8).
- Continuous optimization (20 to 35 restarts per n, 200 to 450 iterations of random/boundary-biased hill climbing per restart) for n = 3..9: best found values were 10.392305 (n=3), 11.313708 (n=4..8, attaining the 4 even/odd parity corners with duplicates for n >= 5), and 11.292647 (n=9).

No point set exceeded 2^{7/2}.

## 4. Verification scripts and next steps

Temporary scripts were executed under $RCT_SWARM_TMP/gordeev-tsp/ (`ball_cube_vol.py`, `opt_box.py`, `opt_rounded.py`, `verify_quarter.py`, `verify_proofs.py`, `verify_case1_c012.py`, `search_lower.py`). Downloaded PDFs (`paper.pdf`, `gordeev2026.pdf`) can be deleted after review.

Next steps:
1. Theorem 1 (S_3^{HC} <= 144 sqrt(2) / pi approx 64.8228) is self-contained, elementary, and a strong candidate for Lean 4 formalization alongside Gordeev's Lemma 4.1 and Proposition 4.3 (t=1).
2. Upgrading the c = 0.12 bound (S_3^{HC} <= 56.4233) to a fully formal proof requires a short analytic or interval-arithmetic bound on the 2-variable Case 1 minimum on d_1^2 + d_2^2 <= 1.
3. The gap between the lower bound 2^{7/2} approx 11.3137 and the upper bound ~56.42 (or ~64.82) remains large. Breaking below ~50 likely requires a sharper multi-edge packing inequality specific to R^3 than Lemma 4.1 alone (since Gordeev's spherical-code + outerplanar argument with alpha = 1/sqrt(6) and t = 6 gives 81 sqrt(2) approx 114.55, weaker than t = 3, alpha = 1/sqrt(8)).
