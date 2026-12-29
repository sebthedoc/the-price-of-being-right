# Target #4 Report: bressan-chiri-marchini-disc-slicing-cost

Source paper: Alberto Bressan, Maria Teresa Chiri, and Elsa M. Marchini, "On the Value Function for a Class of Set Motion Problems", arXiv:2609.36133 (submitted 28 September 2026, math.OC, 24 pp.), with companion paper "Optimal Slicing Problems", arXiv:2609.36149 (submitted 28 September 2026, math.OC).

Status check (29 December 2026): No proof, disproof, counterexample, or follow-up was found on arXiv, web search, Zenodo, Palomar, or GitHub for arXiv:2609.36133 or arXiv:2609.36149. The conjecture remains open.

Note: This problem is distinct from Bourgain's slicing conjecture in convex geometry.

## 1. Exact definitions and Conjecture 5.1

From arXiv:2609.36133 (`eradicost-24.tex`, Section 1, lines 306-322):

Definition: Let G subset R^2 be a bounded open set with finite perimeter, and call T = L^2(G) its area. By a slicing of G we mean a set-valued map t -> Omega(t) subseteq G, t in [0, T], satisfying
1. 0 <= t_1 < t_2 <= T implies Omega(t_1) subset Omega(t_2),
2. L^2(Omega(t)) = t for all t in [0, T].

Optimal Slicing Problem (OSP): Among all slicings t -> Omega(t) of G, minimize the integral
J(Omega) = int_0^T H^1(G cap partial Omega(t)) dt.

The infimum is denoted V(G).

Verbatim conjecture (Section 5, p. 15, lines 857-866):

"Conjecture 5.1 (slicing conjecture). Among all bounded open sets G subset R^2 with unit area, the disc has the maximum slicing cost.
More precisely, calling V(G) the minimum slicing cost of the set G and V(D) the minimum slicing cost of a disc D with unit area, we conjecture that
V(G) <= V(D) = (2 / (3 sqrt(pi))) * (1 + log 4),
where equality is achieved if and only if G is a disc."

For arbitrary area T = L^2(G), scaling gives V(G) <= T^{3/2} * (2 / (3 sqrt(pi))) * (1 + log 4).

Numerical verification of the closed form: Using `scipy.integrate.quad` on the Appendix integral in sigma = arcsin(sqrt(1 - x^2/R^2)) over (0, pi/2) gives J(R=1) = 4.997843222798337 (error bound 5.5e-14) versus (2*pi/3)*(1 + log 4) = 4.997843222797998 (difference 3.38e-13). For unit area:
- V(D) = 0.897548281215
- d_D = diam(D) = 2 / sqrt(pi) = 1.128379167096
- Straight-line slicing of the unit disc: 16 / (3 * pi^{3/2}) = 0.957797984668

Results proved in arXiv:2609.36133:
- Lemma 4.1: If G_1 subset G_2 are bounded open sets with finite perimeter, then V(G_1) <= V(G_2).
- Theorem 4.1: Continuous dependence of V(G) w.r.t. Hausdorff distance of boundaries within strongly Lipschitz domains.
- Proposition 5.1: V(G) <= V(D) holds for all ellipses (by proving the orthogonal circular arcs form a monotone foliation achieving the isoperimetric profile I_G(t), then applying the result of Wang-Weinberger / [WW] for Conjecture 5.2).
- Proposition 5.2: V(G) <= V(D) holds for all triangles (explicit suboptimal slicing built from circular arcs and vertical segments).
- Commented-out draft in Section 5 (`eradicost-24.tex`, lines 1154-1180): Straight-line foliation yields V(G) <= 2 T^2 / d, giving V(G) <= V(D) for convex sets with d / d_D >= 3*pi / (2*(1 + log 4)) = 1.9747727092 (written as 1.98 d_B in the draft).

Relation to the isoperimetric profile conjecture (Conjecture 5.2): If a unit-area domain G admits a monotone slicing achieving H^1(partial Omega(t) cap G) = I_G(t) for all t in [0, 1], then I_G <= I_D implies V(G) <= V(D). However, monotonicity can prevent a slicing from attaining I_G(t) for all t.

## 2. New exact result: Improved diameter threshold for convex sets

Theorem. Let G subset R^2 be a bounded open convex set with area T = L^2(G) and diameter d = diam(G). Then
V(G) <= (4 / (3 d)) * T^2.
Consequently, Conjecture 5.1 holds for every bounded open convex set G satisfying
diam(G) / diam(D) >= pi / (1 + log 4) = 1.3165151394,
where D is the disc of area T (for unit area, diam(G) >= 2*sqrt(pi) / (1 + log 4) = 1.4855282565). The inequality V(G) < V(D) is strict whenever diam(G) / diam(D) > pi / (1 + log 4). This improves the commented-out bound d / d_D >= 1.9747727092 in arXiv:2609.36133 by an exact factor of 3/2.

For example, every unit-area rectangle L x W with aspect ratio L / W >= 1.569750 (i.e., L >= 1.252897) satisfies diam(G) >= 1.4855282565 and hence V(G) <= V(D).

Proof. Choose p, q in closure(G) with |q - p| = d, and set e = (q - p)/d. Because p and q maximize Euclidean distance on closure(G), the supporting lines to closure(G) at p and q are perpendicular to e, so the projection {x . e : x in G} is an open interval (a, b) with b - a = d. Let l(s) = H^1({x in G : x . e = s}). By convexity of G, l is non-negative and concave on [a, b], and by Fubini's theorem int_a^b l(s) ds = T. The straight-line slicing Omega(t) = {x in G : x . e < s(t)} with int_a^{s(t)} l(u) du = t satisfies
V(G) <= int_0^T l(s(t)) dt = int_a^b l(s)^2 ds.

It remains to show that every non-negative concave function l on [a, b] satisfies
int_a^b l(s)^2 ds <= (4 / (3*(b - a))) * (int_a^b l(s) ds)^2.
By translation and rescaling, assume [a, b] = [0, 1]. For t in [0, 1], define the unit-integral tent function tau_t(s) = 2s/t on [0, t] and 2(1-s)/(1-t) on [t, 1], with tau_0(s) = 2(1-s) and tau_1(s) = 2s. Direct integration gives
int_0^1 tau_t(s) ds = 1,   int_0^1 tau_t(s)^2 ds = 4/3   for all t in [0, 1].
Let l_m be the piecewise-linear interpolant of l on a uniform partition 0 = s_0 < s_1 < ... < s_m = 1. Then l_m is non-negative and concave, so the coefficients
c_0 = l_m(0)/2,   c_m = l_m(1)/2,
c_j = (s_j*(1 - s_j)/2) * ((l_m(s_j) - l_m(s_{j-1}))/(s_j - s_{j-1}) - (l_m(s_{j+1}) - l_m(s_j))/(s_{j+1} - s_j))
(for 1 <= j <= m - 1) are all non-negative. At each interior node s_j, the left-minus-right slope jump of tau_{s_j} is 2/s_j + 2/(1 - s_j) = 2/(s_j*(1 - s_j)), while tau_{s_k} has zero slope jump for k != j. Thus f = sum_{j=0}^m c_j tau_{s_j} matches l_m in slope jump at every interior node and matches l_m at s = 0 and s = 1, which implies f = l_m identically. Hence int_0^1 l_m(s) ds = sum_{j=0}^m c_j, and by Minkowski's inequality in L^2[0, 1],
||l_m||_2 <= sum_{j=0}^m c_j ||tau_{s_j}||_2 = (2 / sqrt(3)) * sum_{j=0}^m c_j = (2 / sqrt(3)) * ||l_m||_1.
Squaring and passing to the limit m -> infinity by dominated convergence (as l is bounded and continuous on (0, 1)) gives int_0^1 l(s)^2 ds <= (4/3)*(int_0^1 l(s) ds)^2. Setting 4*T^2 / (3*d) <= T^{3/2} * (2 / (3*sqrt(pi))) * (1 + log 4) yields d / d_D >= pi / (1 + log 4). QED.

Numerical sanity check: Over 200 random non-negative concave functions on [0, 1], max d*I_2/I_1^2 was 1.29073146 < 4/3 = 1.33333333. The piecewise-linear reconstruction identity was checked to machine precision (max error 1.11e-16).

## 3. Why a tiny central hole does not yield a counterexample

A natural candidate non-convex counterexample is a punctured disc G_rho = D_1 \ B_rho(0) (rescaled to unit area), because removing a hole of area delta = pi*rho^2 increases the rescaled cost of straight chord cuts by
delta * ((3/2)*V(D) - I_D(1/2)) = delta * (log 4 - 1) / sqrt(pi) = +0.2179432547 * delta.
However, this does not beat V(D): bending a straight cut into a V-shape passing through (+-rho, 0) saves length 2*rho while paying only O(y^2) in bending length, so the saving remains positive for all |y| <= sqrt(2*rho). Integrating this saving over the sweeping interval reduces the slicing cost by Theta(rho^{3/2}) = Theta(delta^{3/4}), which dominates the O(delta) area-rescaling gain as rho -> 0.

This scaling was confirmed numerically with an explicit complete monotone V-cut slicing of D_1 \ B_rho(0) (compared against the straight-line disc baseline 0.95779798):
- rho = 0.0005, y0_opt = 0.0894: cost = 0.95776440, delta = -0.00003359, delta / rho^{3/2} = -3.004
- rho = 0.0010, y0_opt = 0.1265: cost = 0.95770660, delta = -0.00009138, delta / rho^{3/2} = -2.890
- rho = 0.0050, y0_opt = 0.2828: cost = 0.95684557, delta = -0.00095242, delta / rho^{3/2} = -2.694
- rho = 0.0100, y0_opt = 0.4000: cost = 0.95531992, delta = -0.00247807, delta / rho^{3/2} = -2.478

## 4. Numerical upper bounds via intersected disc arcs

No counterexample to Conjecture 5.1 was found. Intersecting the unit disc's optimal orthogonal circular-arc foliation with a domain G yields a valid monotone slicing of G and therefore a rigorous upper bound on V(G). At eps = 0 with n_s = 1200 arcs per half-disc, the discrete baseline gives 0.897548088975 (error -1.92e-7 vs exact V(D) = 0.897548281215).

### Smooth Fourier perturbations r(theta) = 1 + eps * cos(k*(theta - phi))

At eps = 0.03 (n_s = 500, baseline c0 = 0.8975475123), taking the best alignment angle phi in [0, pi/k] gives strictly negative second-order coefficients for every tested mode:
- k = 2: min = 0.87804488 (-21.6696 * eps^2), max = 0.91898932 (+23.8242 * eps^2)
- k = 3: min = 0.89730681 (-0.2674 * eps^2), max = 0.89853803 (+1.1006 * eps^2)
- k = 4: min = 0.89191928 (-6.2536 * eps^2), max = 0.90516391 (+8.4627 * eps^2)
- k = 5: min = 0.89729832 (-0.2769 * eps^2), max = 0.89854585 (+1.1093 * eps^2)
- k = 6: min = 0.89544862 (-2.3321 * eps^2), max = 0.90164358 (+4.5512 * eps^2)
- k = 8: min = 0.89666547 (-0.9801 * eps^2), max = 0.90025631 (+3.0098 * eps^2)

High-precision scaling for odd modes (n_s = 1000, baseline c0 = 0.8975480890) confirms clean O(eps^2) behavior:
- k = 3: (min - c0)/eps^2 = -0.2680 (eps=0.01), -0.2673 (eps=0.02), -0.2671 (eps=0.04)
- k = 5: (min - c0)/eps^2 = -0.2774 (eps=0.01), -0.2767 (eps=0.02), -0.2765 (eps=0.04)
- k = 7: (min - c0)/eps^2 = -0.2801 (eps=0.01), -0.2794 (eps=0.02), -0.2793 (eps=0.04)
- k = 9: (min - c0)/eps^2 = -0.2812 (eps=0.01), -0.2806 (eps=0.02), -0.2804 (eps=0.04)

### Regular n-gons (normalized to unit area)

Using unscaled intersected disc arcs (circumradius 1, n_s = 800):
- n = 4: V(P_4) <= 0.8828069554 (diff vs V(D): -0.01474133)
- n = 6: V(P_6) <= 0.8951200100 (diff vs V(D): -0.00242827)
- n = 8: V(P_8) <= 0.8968398652 (diff vs V(D): -0.00070842)
- n = 12: V(P_12) <= 0.8974186895 (diff vs V(D): -0.00012959)
- n = 20: V(P_20) <= 0.8975321042 (diff vs V(D): -0.00001618)
- n = 40: V(P_40) <= 0.8975469039 (diff vs V(D): -0.00000138)

For n = 5, unscaled circumradius 1 gave 0.8997481103 (above V(D)), while intersecting a larger disc's arc foliation (scale = 1.15, n_s = 400, full pentagon covered) gave V(P_5) <= 0.897221 < V(D) = 0.897548. The triangle (n = 3) is already proved in Proposition 5.2 of arXiv:2609.36133.

### Reuleaux triangle

The Reuleaux triangle (constant width, three corners of angle 2*pi/3) is the tightest convex test case encountered so far:
- Straight-line slicing: 0.93573952 (above V(D)).
- Radial slicing from a vertex: 1.0080328388 (above V(D)).
- Intersected disc arcs (phi = 0, scale = 1.20, n_s = 400): 0.898197 (only +0.000649 above V(D)).

The disc-arc upper bound was not yet optimized over translation/rotation or true perpendicular circular arcs; doing so is the most natural next numerical test for the Reuleaux triangle.

## 5. Open next steps

1. Optimize a monotone circular-arc slicing specifically for the Reuleaux triangle (centered shift + curvature adjustment) to determine whether it falls strictly below V(D) = 0.89754828.
2. Analytic second-variation theorem: prove that for any C^2 perturbation r(theta) = 1 + eps * f(theta) of the disc with f not in span{1, cos(theta), sin(theta)}, there exists an alignment angle phi such that the intersected disc-arc slicing has strictly negative O(eps^2) term (our numerics suggest the odd-mode coefficient approaches -0.282 as k -> infinity).
3. Lean formalization potential: The improved diameter bound lemma (concave L^2/L^1 <= 4/(3*(b-a))) is completely elementary and self-contained, and could be formalized in Lean independently of the GMT machinery needed for the full conjecture.

## 6. Files

- Report: `swarm6/bressan-slicing/REPORT.md`
- Scratch scripts were run under `$RCT_SWARM_TMP/bressan-slicing` (`explore.py`, `second_variation.py`, `highprec.py`, `reuleaux_exact.py`, `reuleaux_exact2.py`, `reuleaux_acnb.py`, `reuleaux_opt.py`, `reuleaux_opt2.py`). Downloaded PDF/tarballs were deleted after reading.
- `~/Code/fama/main` was not touched.

## 7. Follow-up: Optimal slicing of the Reuleaux triangle

Result: The optimal slicing cost V(R) of the unit-area Reuleaux triangle drops strictly and decisively below V(D) = 0.897548281215. With explicit, verified monotone circular-arc slicings from one corner to another, we obtain
V(R) <= 0.8226256701,
which is 0.07492261 (8.35%) below V(D).

### Why the earlier upper bound (0.898197) was above V(D)

Place the Reuleaux triangle R of width w = 1 (area A = (pi - sqrt(3))/2 = 0.704770923010) with vertices A, B, C. The target value for V(D) is J_target = V(D) * A^{3/2} = 0.531043119796.

Slicing along the symmetry axis from the midpoint M of the bottom circular arc BC up to the opposite vertex A forces the early slices to sit on a flat-ish arc of radius 1 rather than inside a 2*pi/3 corner:
- An explicit 3-stage orthogonal/transition slicing (Stage 1: orthogonal arcs on BC up to a0 = 0.1433475689 where the arc peak hits chord BC; Stage 2: circular arcs through (0, 0) up to chord BC; Stage 3: orthogonal arcs on AB and AC shrinking into vertex A) gives J1 = 0.0079617779, J2 = 0.0427955498, J3 = 0.4900663027, total J = 0.5408236304, so V(R) <= 0.914078917226 (+0.0165306360 above V(D)).
- By contrast, the family orthA of circular arcs orthogonal to AB and AC starting from the 2*pi/3 corner A has length strictly smaller than both corner sectors centered at A and orthogonal arcs on BC at every area t in (0, A/2]. Integrating twice over [0, A/2] gives the symmetric candidate profile value 2 * int_0^{A/2} L_orthA(t) dt / A^{3/2} = 0.796692032760 (-0.1008562485 below V(D)).

### Corner-to-corner monotone slicing (A -> CN -> B)

The large gap comes from using two corners instead of one. Let C = (0, 0), N = (0, 1) (midpoint of arc AB), A = (-0.5, sqrt(3)/2), B = (0.5, sqrt(3)/2). Reflection across the vertical segment CN (x = 0, length 1) divides R into two congruent halves R_left and R_right of area A/2 = 0.352385461505.

We slice R_left from A to CN using curves connecting
P(s) = (cos phi(s), sin phi(s)) on arc AB,  phi(s) = 2*pi/3 - (pi/6)*s,
Q(s) = (0.5 + cos psi(s), sqrt(3)/2 + sin psi(s)) on arc AC,  psi(s) = pi + (pi/3)*s^p,
for s in [0, 1], bowing outward toward C as a circular arc with half-angle theta(s) = c_th * (1 - s^r) (theta = 0 is the straight chord PQ; theta = pi/3 matches the corner angle at A). Reflecting across CN completes the slicing from CN into corner B.

Exact verification:
- The closed-form area formula was cross-checked against a Green's-theorem polygon (diff 1.17e-6 on a curved test arc; exact chord CN area matches A/2 to 2.22e-16).
- All configurations below were verified with n_s = 2000 steps and pairwise segment-intersection and containment checks on 200 evenly spaced curves (50 points each): every case passed with strict containment (in = True), no crossings (nc = True), and strictly positive area increments (min_dA > 0).

Pure straight chords (c_th = 0, non-crossing also guaranteed directly by convexity of R_left since P(s) and Q(s) move monotonically on disjoint boundary arcs):
- p = 1.0: V(R) <= 0.8971394155 (diff vs V(D): -0.00040887, min_dA = +5.97e-8)
- p = 2.0: V(R) <= 0.8734082018 (diff vs V(D): -0.02414008, min_dA = +3.14e-11)
- p = 3.0: V(R) <= 0.8699782218 (diff vs V(D): -0.02757006, min_dA = +1.52e-12)
- Limit p -> infinity (A -> chord AN -> chord CN -> B): V(R) <= 0.8954952013 (diff vs V(D): -0.00205308)

Outward-bowed circular arcs (c_th = pi/3 = 1.0472):
- p = 2.0, r = 1.0: V(R) <= 0.8398183889 (diff vs V(D): -0.05772989, min_dA = +1.41e-8)
- p = 2.5, r = 1.0: V(R) <= 0.8407570793 (diff vs V(D): -0.05679120, min_dA = +1.41e-8)
- p = 2.5, r = 1.5: V(R) <= 0.8330803054 (diff vs V(D): -0.06446798, min_dA = +1.41e-8)
- p = 2.5, r = 2.0: V(R) <= 0.8280275896 (diff vs V(D): -0.06952069, min_dA = +1.41e-8)
- p = 2.5, r = 3.0: V(R) <= 0.8226256701 (diff vs V(D): -0.07492261, min_dA = +1.41e-8)
- p = 3.0, r = 2.0: V(R) <= 0.8300830060 (diff vs V(D): -0.06746528, min_dA = +1.41e-8)
- p = 3.0, r = 3.0: V(R) <= 0.8241249155 (diff vs V(D): -0.07342337, min_dA = +1.41e-8)

Note on an earlier unmonotone candidate: A quick 4-parameter search with b1 = 0.5 reached 0.824487 but failed the fine area-monotonicity check (min_dA = -3.54e-4) and was discarded. Only the strictly monotone, verified configurations above are claimed.

### Smoothed/rounded Reuleaux triangles

For the C^1 constant-width parallel bodies R_eps = R_1 + B_eps(0) (width 1 + 2*eps, Barbier area A + pi*eps + pi*eps^2), pure straight-line slicing increases smoothly from 0.935740 (eps = 0) through 0.936223 (eps = 0.02), 0.937751 (eps = 0.05), 0.940109 (eps = 0.10), 0.943957 (eps = 0.20), 0.947897 (eps = 0.35), and 0.950414 (eps = 0.50) toward the disc straight-line baseline 0.957798. By Theorem 4.1 of arXiv:2609.36133 (continuity of V w.r.t. Hausdorff distance of boundaries within strongly Lipschitz domains), the strict gap V(R_1) <= 0.822626 < V(D) ensures V(R_eps) < V(D) for all sufficiently small eps > 0.

### Conclusion on Conjecture 5.1

The Reuleaux triangle is not a counterexample and is in fact far below the disc: V(R) lies below 0.822626 (at least 0.074923 below V(D)), with the symmetric orthA profile suggesting a value near or above 0.796692. Moreover, the pure straight-chord family (p = 3.0, c_th = 0) already proves V(R) <= 0.869978 < V(D) with a one-line convexity argument for non-crossing.


## 8. Gate audit notes (29 December 2026)

From the independent gate review in `swarm6/gate/bressan-slicing/GATE.md` (verdict: `PASS`):

1. Boundary behavior and equality case in Section 2: by non-negativity and concavity, `l(s) <= 2 l((a+b)/2)` for all `s in (a, b)`, so `l` is uniformly bounded and its one-sided limits at `a+` and `b-` exist. Because `closure(G)` lies in the intersection of the closed balls of radius `d` centered at `p` and `q`, the supporting lines at `p` and `q` meet `closure(G)` only at single points, so `l(a+) = l(b-) = 0` and `l` extends continuously to `[a, b]`. Equality in `int_0^1 l^2 <= (4/3) (int_0^1 l)^2` holds if and only if at most one coefficient `c_j` is nonzero, i.e., `l = c * tau_t` for some `c >= 0` and `t in [0, 1]`.
2. Reuleaux triangle admissibility and fine-grid check: the straight-chord family (`c_th = 0`, `p = 3.0`) gives `V(R) <= 0.8699782220` with an analytic convexity proof of admissibility (endpoints move strictly monotonically along disjoint boundary arcs of the strictly convex half `R_left`, so chords are strictly disjoint and enclosed areas strictly increase from `0` to `A/2`). The outward-bowed circular-arc family (`c_th = pi/3`, `p = 2.5`, `r = 3.0`) gives `V(R) <= 0.8226256702` at `N = 2000` and `0.8226257201` at `N = 10000` (difference `-0.0749226` vs `V(D) = 0.897548281215`, `min_dA = +5.613e-10`), with numerical admissibility verification.
3. No Lean 4 formalisation exists yet.
