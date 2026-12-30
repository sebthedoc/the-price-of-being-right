> Priority note (30 December 2026). Prior work: the authors of the question had already observed, from numerical checks, that the known conditions are not sufficient (arXiv:1512.03232v3, Section 5, Open Question (i)). What is added here is the exact characterisation of the uniform-plus-atom family, exact certificates for three densities and Lean checks (the Wang-Wang theorem assumed).

# Complete Mixability of Bounded Unimodal Distributions (n = 3)

Target: puccetti-wang-bounded-unimodal-cm (Giovanni Puccetti and Ruodu Wang, "Extremal Dependence Concepts", Statistical Science 30(4), 2015, pp. 485-517; arXiv:1512.03232, Section 5, Open Question (i), PDF p. 32).
Date: 2026-12-29.

## 1. Exact Problem Statement and Status

From arXiv:1512.03232 (PDF downloaded to `$RCT_SWARM_TMP/puccetti-wang-cm`, extracted with `pdftotext -layout`, verified verbatim, and deleted together with the extracted text afterwards):

Section 5(i), p. 32:
"(i) Characterization of complete/joint mixability. Despite of some recent significant progress, a full characterization of complete/joint mixability is still open. In particular, even in the homogeneous case, necessary and sufficient conditions for complete mixability of bounded unimodal distributions is a long standing open problem. It was observed that the conditions in Proposition 3.4 are not sufficient for such classes; see for example some numerical verifications given in Puccetti and Wang (2015)."

In the homogeneous case on [0, 1] with mean mu, Proposition 3.4 of arXiv:1512.03232 gives only the mean inequality 1/n <= mu <= 1 - 1/n (the norm inequality in Proposition 3.4(b) is trivial for identical marginals when n >= 2). Known positive characterizations in Theorem 3.5 and Proposition 3.6 cover monotone densities (Wang and Wang 2011, iff the mean inequality holds), unimodal-symmetric densities (Ruschendorf and Uckelmann 2002, n >= 2), concave densities on [a, b] (Puccetti, Wang, and Wang 2012, n >= 3), and densities bounded below by 3/(n(b - a)) (Puccetti et al. 2013).

Status check (29 December 2026): Web searches covering 2024-2026 literature and arXiv preprints confirm that no full necessary and sufficient characterization for general bounded unimodal distributions has been established. Recent 2026 work in complete mixability focuses instead on uniform distributions on convex bodies (Wang's Open Problem 5, arXiv:1411.6190).

## 2. Main Results

We obtain three elementary, completely self-contained analytic results at n = 3:
1. A new three-parameter universal dual witness function Phi_{a,b,L} yielding a sharp, scale-free necessary condition for 3-CM of any distribution with finite mean, strictly stronger than the mean inequality.
2. Exact rational analytic proofs certifying non-3-CM for explicit bounded step unimodal densities and a strictly positive continuous piecewise-linear unimodal density on [0, 1] satisfying the mean condition 1/3 <= mu <= 2/3.
3. An exact necessary and sufficient characterization of 3-CM for the mixed uniform-plus-atom unimodal family F_{p,m} = (1 - p) U([0, 1]) + p delta_m, where Phi_{a,a,0^+} is tight, together with a constructive sufficient condition for the bounded-density family (1 - p) U([0, 1]) + p U([s, t]).

## 3. Universal 3-Variable Dual Witness Lemma

Lemma 1. For every 0 < a <= b and every L > 0, define the continuous piecewise-linear function Phi_{a,b,L} : R -> [-1, 2] by
- Phi(v) = -1 for v <= -2b - L,
- Phi(v) = 2 + (3/L)(v + 2b) for -2b - L < v < -2b,
- Phi(v) = 2 for -2b <= v <= -2a,
- Phi(v) = -v/a for -2a < v < a,
- Phi(v) = -1 for a <= v <= b,
- Phi(v) = -1 + (3/L)(v - b) for b < v < b + L,
- Phi(v) = 2 for v >= b + L.

Then for all v_1, v_2, v_3 in R with v_1 + v_2 + v_3 = 0,
  Phi_{a,b,L}(v_1) + Phi_{a,b,L}(v_2) + Phi_{a,b,L}(v_3) >= 0.

Proof. By symmetry, assume v_1 <= v_2 <= v_3. Since Phi >= -1 everywhere, the sum is nonnegative if any Phi(v_i) = 2. Assume therefore that Phi(v_i) < 2 for all i, so each v_i belongs to one of
  I_1 = (-inf, -2b),  I_2 = (-2a, a),  I_3 = [a, b],  I_4 = (b, b + L).
Note that v_1 <= 0 <= v_3, so v_1 in I_1 or I_2.

Case 1: v_1 in I_2. Then v_1, v_2, v_3 all satisfy v >= -2a. On I_2 we have Phi(v) = -v/a, and on I_3 union I_4 we have v >= a so Phi(v) >= -1 >= -v/a. Summing gives Phi(v_1) + Phi(v_2) + Phi(v_3) >= -(v_1 + v_2 + v_3)/a = 0.

Case 2: v_1 in I_1. Then v_2 + v_3 = -v_1 > 2b, so v_3 > b and hence v_3 in I_4. In particular, Phi(v_3) = -1 + (3/L)(v_3 - b).
- Subcase 2a: v_2 in I_1. Then v_1, v_2 < -2b. If v_1 <= -2b - L, then v_3 = -(v_1 + v_2) > 4b + L > b + L, contradicting v_3 in I_4. Thus v_1, v_2 > -2b - L, so Phi(v_i) = 2 + (3/L)(v_i + 2b) for i = 1, 2. Summing gives
    Phi(v_1) + Phi(v_2) + Phi(v_3) = 3 + (3/L)(v_1 + v_2 + v_3 + 3b) = 3 + 9b/L > 0.
- Subcase 2b: v_2 in I_2 union I_3. Then v_2 <= b. Using Phi(v_1) >= 2 + (3/L)(v_1 + 2b) (which holds on all of I_1 since the right-hand side is <= -1 for v_1 <= -2b - L) and Phi(v_2) >= -1 gives
    Phi(v_1) + Phi(v_2) + Phi(v_3) >= 1 + (3/L)(v_1 + v_3 + b) - 1 = (3/L)(b - v_2) >= 0.
- Subcase 2c: v_2 in I_4. Then Phi(v_2) + Phi(v_3) = -2 + (3/L)(v_2 + v_3 - 2b) = -2 + (3/L)(-v_1 - 2b). If v_1 > -2b - L, then Phi(v_1) = 2 + (3/L)(v_1 + 2b), so the sum is 0. If v_1 <= -2b - L, then -v_1 - 2b >= L, so Phi(v_2) + Phi(v_3) >= 1 and Phi(v_1) = -1, giving sum >= 0. QED.

Corollary 1. If a random variable X with finite mean mu is 3-CM, then for all 0 < a <= b and all L > 0,
  E[Phi_{a,b,L}(X - mu)] >= 0   and   E[Phi_{a,b,L}(mu - X)] >= 0.

Proof. For any 3-CM coupling (X_1, X_2, X_3) with X_1 + X_2 + X_3 = 3 mu a.s., set v_i = X_i - mu and take expectation in Lemma 1. The second inequality follows by replacing X with -X. QED.

Origin of Phi_{a,b,L}: The piecewise-linear profile was read directly from the LP duals of exact outer-relaxation multi-marginal optimal transport LPs (bins I_i = [i/M, (i+1)/M) with i + j + k in [floor(3 mu M - 3) + 1, floor(3 mu M)]) on the family (1 - p) U([0, 1]) + p U([s, t]). Stress-testing across 30 random parameter triples (a, b, L) and 200,000 zero-sum triples each yielded minimum sum 0.000000000000 (`swarm6/puccetti-wang-cm/test_phi_bound.py`).

For comparison, the elementary step-function dual witness for disjoint intervals A = [s, t] and B = [3 mu - 2t, 3 mu - 2s] gives
  1_A(x_1) + 1_A(x_2) + 1_A(x_3) - 1_B(x_1) - 1_B(x_2) - 1_B(x_3) <= 1
on {x_1 + x_2 + x_3 = 3 mu}, yielding the necessary condition P(A) - P(B) <= 1/3. For F = (1 - p) U([0, 1]) + p U([s, t]) with w = t - s and B subset [0, 1] disjoint from A, this reads p <= (1/3 + w)/(1 + w). On the cases tabulated in Section 5 where A and B are disjoint, the optimised Phi bound is smaller than this step bound.

## 4. Exact Analytic Certificates for Non-3-CM Bounded Unimodal Densities

All integrals below are evaluated in exact rational arithmetic via `swarm6/puccetti-wang-cm/verify_exact.py`.

1. Step unimodal density F_1 = (1/2) U([0, 1]) + (1/2) U([13/20, 3/4]).
   Mean: mu = 3/5 in [1/3, 2/3] (satisfies Proposition 3.4).
   Elementary interval check: A = [13/20, 3/4], B = [3/10, 1/2] (disjoint), P(A) - P(B) = 9/20 = 0.45 > 1/3.
   Dual witness Phi_{7/100, 13/100, 3/10}: E[Phi(X - 3/5)] = -6467/28000 (approx -0.230964) < 0.
   Simpler witness Phi_{1/20, 3/20, 3/10}: E[Phi(X - 3/5)] = -33/160 = -0.206250 < 0.
   Hence F_1 is not 3-CM.

2. Step unimodal density F_2 = (3/5) U([0, 1]) + (2/5) U([13/20, 3/4]).
   Mean: mu = 29/50 = 0.58 in [1/3, 2/3].
   Elementary interval check: A = [13/20, 3/4], B = [6/25, 11/25] (disjoint), P(A) - P(B) = 17/50 = 0.34 > 1/3.
   Dual witness Phi_{9/100, 3/25, 3/10}: E[Phi(X - 29/50)] = -451/9000 (approx -0.050111) < 0.
   Hence F_2 is not 3-CM.

3. Continuous, strictly positive bounded unimodal density F_3 on [0, 1]:
   f_3(x) = 1/2 + (1/2) tri(x; m = 7/10, h = 1/10), where tri(x; m, h) = (1 - |x - m|/h)_+ / h has support [3/5, 4/5] and peak height 10.
   Mean: mu = 3/5 in [1/3, 2/3].
   Dual witness Phi_{1/10, 1/10, 3/10} (so v = x - 3/5):
   - E_{U([0,1])}[Phi(X - 3/5)] = 7/20.
   - On [0, 1/10]: Phi(v) = -10v, tri = 100v, integral = -1/3.
   - On [1/10, 2/10]: setting u = v - 1/10, Phi = 10u - 1, tri = 10 - 100u, integral = -1/3.
   - Thus E_{tri}[Phi(X - 3/5)] = -2/3.
   - Total: E[Phi(X - 3/5)] = (1/2)(7/20) + (1/2)(-2/3) = -19/120 (approx -0.158333) < 0.
   Hence F_3 is not 3-CM. (Moreover, the set of 3-CM laws is weakly closed, so any C^infty unimodal smoothing of F_3 sufficiently close in weak topology is also not 3-CM. Paper argument, not formalised: if 3-CM laws tend weakly to F_3, their couplings are tight, so the centres are bounded, and a subsequential limit is a 3-CM coupling of F_3, a contradiction. In Lean this is proved only for supports in a fixed compact interval.)

## 5. Exact Comparison on (1 - p) U([0, 1]) + p U([m - w/2, m + w/2])

In `swarm6/puccetti-wang-cm/opt_phi_compare.py` we compare the mean bound p_mean = min(1, 1/(6(m - 0.5))), the step-function bound p_step = min(1, (1/3 + w)/(1 + w)) (valid when B is disjoint from A), the optimized Phi_{a,b,L} upper bound p_Phi, and the M = 80 outer-LP upper bound p_outer80:

| w | m | p_mean | p_step | p_Phi | p_outer80 | near-boundary (a, b, L) |
| --- | --- | --- | --- | --- | --- | --- |
| 0.05 | 0.60 | 1.0000 | 0.3651 | 0.3567 | 0.3574 | (0.046, 0.048, 0.44) |
| 0.05 | 0.70 | 0.8333 | 0.3651 | 0.3518 | 0.3636 | (0.123, 0.123, 0.32) |
| 0.05 | 0.80 | 0.5556 | 0.3651 | 0.3536 | 0.3608 | (0.198, 0.199, 0.21) |
| 0.10 | 0.60 | 1.0000 | 0.3939 | 0.3748 | 0.3796 | (0.018, 0.021, 0.49) |
| 0.10 | 0.70 | 0.8333 | 0.3939 | 0.3705 | 0.3837 | (0.108, 0.109, 0.36) |
| 0.10 | 0.80 | 0.5556 | 0.3939 | 0.3711 | 0.3855 | (0.198, 0.198, 0.21) |
| 0.15 | 0.60 | 1.0000 | (overlaps) | 0.4492 | 0.5120 | (0.030, 0.030, 0.48) |
| 0.15 | 0.70 | 0.8333 | 0.4203 | 0.3923 | 0.4047 | (0.084, 0.085, 0.41) |
| 0.15 | 0.80 | 0.5556 | 0.4203 | 0.3924 | 0.4026 | (0.194, 0.195, 0.23) |
| 0.20 | 0.60 | 1.0000 | (overlaps) | 0.5740 | 0.6223 | (0.077, 0.077, 0.40) |
| 0.20 | 0.70 | 0.8333 | 0.4444 | 0.4171 | 0.4264 | (0.041, 0.042, 0.50) |
| 0.20 | 0.80 | 0.5556 | 0.4444 | 0.4167 | 0.4287 | (0.187, 0.188, 0.25) |
| 0.30 | 0.60 | 1.0000 | (overlaps) | 0.7991 | 0.8333 | (0.148, 0.148, 0.28) |
| 0.30 | 0.70 | 0.8333 | (overlaps) | 0.5247 | 0.5573 | (0.128, 0.128, 0.35) |
| 0.30 | 0.80 | 0.5556 | 0.4872 | 0.4761 | 0.4871 | (0.071, 0.072, 0.50) |

Two structural observations stand out:
- At the boundary, the optimal dual witness collapses to the two-parameter family a = b with 2a + L = mu (so the left ramp runs from x = 0 to x = mu - 2a).
- Even when A and B overlap (e.g. w = 0.15, m = 0.60, w = 0.20, m = 0.60 or w = 0.30, m = 0.70), where the naive step-function witness does not apply, Phi_{a,b,L} remains tighter than the M = 80 outer LP relaxation (whose bin-width slack allows a mean shift of about 1/M). For example, at w = 0.15, m = 0.60, p = 0.48, mu = 0.5480, Corollary 1 certifies non-3-CM with E[Phi_{0.0321, 0.0455, 0.4540}] = -0.023508 (Monte Carlo cross-check -0.023597).

## 6. Exact IFF Theorem (Uniform + Atom) and Constructive Sufficient Condition

Theorem 2. For p in [0, 1] and m in [0, 1], the unimodal distribution F_{p,m} = (1 - p) U([0, 1]) + p delta_m is 3-CM if and only if m = 1/2, p <= 1/3, or p = 1.

Proof. For m = 1/2, F_{p,m} is symmetric and unimodal, hence 3-CM (Ruschendorf and Uckelmann 2002; note the atom can be coupled as (1/2, 1/2, 1/2) and the uniform part as a 3-CM coupling on [0, 1]). For p = 1, F_{1,m} = delta_m is trivially 3-CM via (m, m, m).
Now suppose m != 1/2 and p in (0, 1); by reflection x |-> 1 - x assume m in (1/2, 1]. Then mu = (1 - p)/2 + pm.

Necessity: Since m > 1/2 and p in (0, 1), we have mu < m, so 3m > 3 mu and the triple (m, m, m) cannot occur. A triple (m, m, x) forces x = 3 mu - 2m != m, which carries zero mass under the atomless component (1 - p) U([0, 1]). Therefore every triple in a 3-CM coupling contains at most one copy of m, which implies 3p <= 1, i.e., p <= 1/3.

(Remark on tightness of Corollary 1: For p = 1/3, mu = (1 + m)/3, and a = b = m - mu = (2/3)(m - 1/2), letting L -> 0^+ gives E_{U([0,1])}[Phi_{a,a,0}(X - mu)] = 2 - 3 mu + (3/2) a = 1/2, so E[Phi_{a,a,0}(X - mu)] = (1/3)(-1) + (2/3)(1/2) = 0 identically for all m in (1/2, 1].)

Sufficiency (for p in [0, 1/3]): Set c_2 = 3 mu - m = 1 - (1 - 3p)(m - 1/2). Since m in (1/2, 1] and p in [0, 1/3], we have c_2 in [(1 + 3p)/2, 1].
- With weight 3p, sample X_1 = m, X_2 ~ U([0, c_2]), X_3 = c_2 - X_2 ~ U([0, c_2]), and apply a uniformly random permutation. The sum is m + c_2 = 3 mu, and each marginal contribution is p delta_m + 2p U([0, c_2]).
- If p = 1/3, the construction is complete.
- If p < 1/3, the remaining weight 1 - 3p must have marginal G_rem with density
    g(x) = (1 - p - 2p/c_2)/(1 - 3p) on [0, c_2],  and  (1 - p)/(1 - 3p) on (c_2, 1].
  Using c_2 >= (1 + 3p)/2, we have (1 - p) c_2 - 2p >= (1 - 3p)(1 + p)/2 > 0, so g(x) > 0 on all of [0, 1]. Clearly g integrates to 1 and is non-decreasing on [0, 1]. Its mean equals mu (since both the full distribution and the weight-3p part have mean mu), and since p <= 1/3, mu <= (1 + p)/2 <= 2/3 and mu >= (1 - p)/2 >= 1/3. By Wang and Wang (2011) (Theorem 3.5(a) in arXiv:1512.03232, applied to 1 - X), G_rem is 3-CM with center mu. Mixing the two 3-CM couplings yields a 3-CM coupling for F_{p,m}. QED.

Proposition 3 (Constructive sufficient condition for bounded-density uniform-plus-box).
Let F = (1 - p) U([0, 1]) + p U([s, t]) with 0 <= s < t <= 1, p in (0, 1/3), and mean mu = (1 - p)/2 + p(s + t)/2. If
  3 mu - t > 0,   3 mu - s <= 1,   and   2p ln((3 mu - s)/(3 mu - t)) <= (1 - p)(t - s),
then F is 3-CM.

Proof. With weight 3p, draw X_1 ~ U([s, t]), then conditionally draw X_2 ~ U([0, 3 mu - X_1]) and set X_3 = 3 mu - X_1 - X_2, and apply a uniformly random permutation. Because 0 < 3 mu - X_1 <= 1 a.s., the marginal density of X_2 (and X_3) is
  h(y) = (1/(t - s)) int_s^t (1_{y <= 3 mu - x} / (3 mu - x)) dx,
which is non-increasing on [0, 1] with maximum h(0) = (1/(t - s)) ln((3 mu - s)/(3 mu - t)). The leftover weight 1 - 3p has density g(y) = ((1 - p) - 2p h(y))/(1 - 3p), which is nonnegative by assumption, non-decreasing on [0, 1], and has mean mu in [1/3, 2/3] (automatic for p <= 1/3). By Wang and Wang (2011), the remainder is 3-CM. Mixing completes the proof. QED.

## 7. Files Produced and Reproducibility

- `swarm6/puccetti-wang-cm/explore_3cm.py`: exact outer-relaxation LP solver and dual witness extraction.
- `swarm6/puccetti-wang-cm/test_phi_bound.py`: stress test of Lemma 1 and initial comparison of p_mean, p_step, p_Phi, and p_outer.
- `swarm6/puccetti-wang-cm/opt_phi_compare.py`: Nelder-Mead optimization of Phi_{a,b,L} vs outer LP at M = 80.
- `swarm6/puccetti-wang-cm/verify_exact.py`: exact rational arithmetic verification of all counterexample certificates and the w -> 0^+ tightness check.

## 8. Open Directions

1. Extend the exact 3-CM characterization of (1 - p) U([0, 1]) + p U([s, t]) by closing the gap between Corollary 1 (p_Phi) and Proposition 3 (mixing in a (U([s, t]), U([s, t]), U([3 mu - 2t, 3 mu - 2s])) component, which by Gaffke and Ruschendorf 1981 is 3-JM with widths (w, w, 2w)).
2. Check whether the two-parameter subfamily Phi_{a, a, mu - 2a} (plus reflection) is already sufficient for 3-CM of (1 - p) U([0, 1]) + p U([s, t]), or whether a strictly stronger dual witness exists.
3. Generalize Lemma 1 to n >= 4 (where at most n - 2 copies of a mode m != mu can be used in the mixed uniform-plus-atom family, giving a corresponding piecewise-linear dual function on R with values in [-1, n - 1]).
