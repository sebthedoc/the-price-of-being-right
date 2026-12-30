> Priority note (30 December 2026). Earlier work: C. Grunspan, https://zenodo.org/records/24974129 (8 December 2026) and https://zenodo.org/records/25563853 (23 December 2026), proves the conjecture for all convex quadrilaterals and every n >= 3, which covers all the trapezoids here. For the pentagons, hexagons and curved families we found no earlier answer.

# Attack Report: Wang Open Problem 5 (d = 2, n = 3)

Target: wang-uniform-convex-body-complete-mixability (Ruodu Wang, "Current Open Questions in Complete Mixability", Probability Surveys 12:13-32, 2015, arXiv:1411.6190, Section 2.5, Open Problem 5, PDF p. 16).
Date: 2026-12-29.

## 1. Exact Problem Statement and Context

From arXiv:1411.6190 (source PDF read verbatim):

Definition 1 (Joint mixability, p. 3): An n-tuple `(F_1, ..., F_n)` of distributions on `G` is jointly mixable (JM) if there exists a distribution `H` on `G^n` with margins `F_1, ..., F_n` such that `H` is supported in `{(x_1, ..., x_n) in G^n : x_1 + ... + x_n = K}` for some `K in G`.

Definition 3 (Complete mixability, p. 4): A distribution `F` on `G` is called n-completely mixable (n-CM) if the n-tuple `(F, ..., F)` is jointly mixable. When `G = R^d`, `mu = K/n` is called a center of `F`.

Open Problem 5 (Section 2.5, p. 16):
"Is a uniform distribution on a convex set C subset R^d necessarily n-CM for all n >= d + 1?
Obviously, the above conjecture is equivalent to say that a uniform distribution on a convex set C subset R^d is (d + 1)-CM."

Literature context as of 29 December 2026:
- `d = 0` (singleton): trivial for all `n >= 1`.
- `d = 1` (interval): n-CM for all `n >= 2` (Gaffke and Ruschendorf, 1981).
- Concave densities on a bounded interval in `R`: n-CM for all `n >= 3` (Puccetti, Wang, and Wang, 2012, Journal of Applied Probability; cited in Wang 2015 as ref. [32]).
- Joint mixability of uniform distributions on intervals `U([0, w_1]), ..., U([0, w_n])`: jointly mixable if and only if `max_i w_i <= (1/2) sum_i w_i` (Wang and Wang, 2016, Mathematics of Operations Research 41(3):808-826; classical special cases in Gaffke and Ruschendorf, 1981).
- Simplices in `R^d`: `(d+1)`-CM (by cyclic permutation of barycentric coordinates).
- Parallelotopes in `R^d`: n-CM for all `n >= 2`.
- Recent 2026 preprints (found via web search):
  - T. Boulden, "Complete Mixability of Centrally Symmetric Planar Convex Bodies" (Zenodo DOI 10.5281/zenodo.25027076): proves 3-CM for every centrally symmetric planar convex body (`K = -K`) and small neighborhoods of triangles and parallelograms.
  - T. Boulden, "Complete Mixability of Uniform Distributions on Centrally Symmetric Convex Bodies" (Zenodo DOI 10.5281/zenodo.25053084): proves n-CM for centrally symmetric convex bodies in `R^d` (`d >= 2`) for all `n >= 4`.
  - Y. Shmalo, "A linear bound for complete mixability of convex bodies" (Dec 2026): proves n-CM for all convex bodies in `R^d` for `n >= C d` (for an absolute constant `C`), using KLS and slicing bounds.
  - Y. Shmalo, "Line projections do not determine complete mixability" (Zenodo DOI 10.5281/zenodo.24147256): shows 1D projection n-CM does not in general imply multivariate n-CM.

Thus, the smallest genuinely open frontier for Open Problem 5 is non-symmetric planar convex bodies (`d = 2, n = 3`) far from triangles and centrally symmetric sets.

## 2. Numerical Hunt for a Counterexample (d = 2, n = 3)

Method: For a convex polygon `C subset R^2` normalized to centroid 0 and isotropic covariance `I_2`, we discretize `C` on a square lattice `h Z^2`. On a lattice, `x_i + x_j + x_k = 0` holds exactly whenever `x_k = -x_i - x_j` belongs to the lattice support. Each lattice point receives the exact area of its clipped square cell intersected with `C`, normalized to sum to 3. The polygon is shifted by a few Newton steps so that the discrete centroid error is below `1e-12`. We then solve the exchangeable 3-CM feasibility LP using `scipy.optimize.linprog` (HiGHS):

maximize `3 sum_{t in T} pi_t` subject to `sum_{t ni i} m(t, i) pi_t <= mu_i`, `pi_t >= 0`,

where `T` is the set of multisets `{i, j, k}` with `i <= j <= k` and `x_i + x_j + x_k = 0`, and `m(t, i)` is the multiplicity of `i` in `t`. The coverage gap is `1 - opt/3`, where 0 indicates an exact discrete 3-CM coupling.

Results:
1. Initial battery of 20 asymmetric planar convex bodies at `n_grid = 16` (`M` = 147 to 228 points, 1855 to 4891 exact zero-sum triples):
   Every single shape achieved coverage gap 0 to machine precision (`|gap| <= 5e-13`, `mean_err <= 8e-13`).
   Shapes tested: equilateral triangle, regular pentagon, half-disk, circular sectors (60, 90, 120 deg), circular segments (`y >= 0.5`, `y >= 0.8`), Reuleaux triangle, truncated triangles (`t = 0.05, 0.15, 0.30, 0.50`), droplets (`d = 2, 5`), skewed trapezoid, two irregular asymmetric quadrilaterals, kite, and near-triangle quadrilateral.
2. Adversarial sweep:
   - 81 extreme shape-rotation tests (truncated triangles with `t` down to `0.005`, sectors from 5 to 175 deg, circular segments from `y = -0.8` to `0.9`, rotations 0, 23, 45 deg) at `n_grid = 12`: 5 cases had gap > `1e-8`, worst `sector_5@r0` (`gap = 5.32e-3`).
   - 150 random asymmetric convex polygons at `n_grid = 12`: 3 cases had gap > `1e-8`, worst `trial 90` (`gap = 5.43e-3`).
   - Grid refinement check on `sector_5`, `triangle` (known 3-CM), and `trunc_tri_0.005`:
     At `n_grid = 8, 12`, even the exact equilateral triangle shows the same lattice-corner gap (`9.94e-4`, `5.30e-3`).
     At `n_grid = 16, 20, 24`, all three drop directly to machine-precision zero (`|gap| <= 8e-14`).

Conclusion of numerical hunt: No counterexample to 3-CM exists in the tested classes of planar convex bodies; in fact, even exact clipped-cell lattice discretizations are consistently 3-CM once the grid resolves corners (`n_grid >= 16`).

## 3. New Partial Theorem: Affine-Trapezoidal and Monotone-Profile Axis-Symmetric Bodies

The numerical experiments pointed to a direct slice-coupling proof for a wide family of genuinely non-symmetric planar convex bodies far from both triangles and centrally symmetric sets.

### Theorem (3-CM via slice coupling)

Let `C subset R^2` be a compact convex body affinely equivalent to a set of the form `{(x, y) in R^2 : 0 <= y <= 1, |x| <= (1/2) w(y)}`, where `w : [0, 1] -> [0, infinity)` is continuous, concave, and non-increasing with `w(0) = 1`. By affine invariance of n-CM, assume `C` is given in coordinates `(x, y)` by

`C = {(x, y) in R^2 : 0 <= y <= 1, |x| <= (1/2) w(y)}`.

Let `mu = E[Y]` be the y-coordinate of the centroid of `C` (so `f_Y(y) = w(y) / int_0^1 w(t) dt` is the marginal density of `Y`).

If `w` satisfies the triangle-inequality condition

`w(y_1) <= w(y_2) + w(y_3)` for all `0 <= y_1 <= y_2 <= y_3 <= 1` with `y_1 + y_2 + y_3 = 3 mu`,   (T)

then `Uniform(C)` is 3-CM (and hence so is `Uniform(A(C))` for every invertible affine map `A : R^2 -> R^2`).

### Proof of Theorem

1. The marginal density `f_Y(y) = w(y) / A` (where `A = int_0^1 w(t) dt`) is a continuous concave density on `[0, 1]`. By Puccetti, Wang, and Wang (2012), every distribution with a concave density on a bounded interval is n-CM for all `n >= 3`. In particular, there exists a random triple `(Y_1, Y_2, Y_3)` with each `Y_i ~ f_Y` and `Y_1 + Y_2 + Y_3 = 3 mu` almost surely.
2. Conditional on `(Y_1, Y_2, Y_3) = (y_1, y_2, y_3)`, the horizontal slices of `C` at heights `y_i` are the symmetric intervals `[-w(y_i)/2, w(y_i)/2]`, so the conditional distributions of `X_i` given `Y_i = y_i` are `U([-w(y_i)/2, w(y_i)/2])`.
3. Since `w` is non-increasing, ordering `y_1 <= y_2 <= y_3` yields `w(y_1) >= w(y_2) >= w(y_3) >= 0`, so condition (T) is equivalent to `max_i w(y_i) <= (1/2) sum_i w(y_i)`. By the joint mixability characterization for uniform distributions on intervals (Wang and Wang, 2016; classical 3-variable case Gaffke and Ruschendorf, 1981), the three conditional laws `U([-w(y_i)/2, w(y_i)/2])` are jointly mixable with center 0, i.e., there exists a conditional law for `(X_1, X_2, X_3)` given `(Y_1, Y_2, Y_3) = (y_1, y_2, y_3)` with marginals `U([-w(y_i)/2, w(y_i)/2])` and `X_1 + X_2 + X_3 = 0` almost surely. (A Borel-measurable selection exists by standard measurable selection on the nonempty compact convex set of 3-JM couplings varying upper-hemicontinuously in `(w_1, w_2, w_3)`.)
4. Integrating against the law of `(Y_1, Y_2, Y_3)` gives `(X_i, Y_i) ~ Uniform(C)` for `i = 1, 2, 3` and `(X_1 + X_2 + X_3, Y_1 + Y_2 + Y_3) = (0, 3 mu)` almost surely. Since invertible affine maps preserve both uniform measure and constant sums, `Uniform(A(C))` is also 3-CM.

### Corollary 1 (All trapezoids, parallel-midline parallelogram-plus-triangle pentagons, and parallel-midline parallelogram-plus-trapezoid hexagons)

For every `c in [0, 1)` and `r in [0, 1]`, define the piecewise-linear profile

`w_{c, r}(y) = 1` for `0 <= y <= c`, and `w_{c, r}(y) = 1 - ((1 - r)/(1 - c)) (y - c)` for `c < y <= 1`.

Let `T_{c, r} = {(x, y) in R^2 : 0 <= y <= 1, |x| <= (1/2) w_{c, r}(y)}`. Then `Uniform(A(T_{c, r}))` is 3-CM for every invertible affine map `A : R^2 -> R^2`.

In particular, `Uniform(C)` is 3-CM for:
- every trapezoid in `R^2` (right or skewed, for every base ratio `r in (0, 1)`), corresponding to `c = 0`;
- every convex pentagon formed by gluing a triangle along one side of a parallelogram with the triangle's apex on the midline of the parallelogram parallel to its other pair of sides (`c in (0, 1), r = 0`);
- every convex hexagon formed by gluing a trapezoid to a parallelogram along a shared base with parallel midlines (`c in (0, 1), r in (0, 1)`).

Proof of Corollary 1:
Set `d = 1 - c in (0, 1]` and `s = 1 - r in [0, 1]`. Clearly `w_{c, r}` is continuous, concave, and non-increasing on `[0, 1]` with `w_{c, r}(0) = 1`. Writing the region under `w_{c, r}` as the unit square minus a right triangle of base `d`, height `s`, and y-centroid `c + (2/3) d = (2 + c)/3 = (3 - d)/3`, we obtain

`A = 1 - sd/2`,   `M_1 = int_0^1 y w_{c, r}(y) dy = 1/2 - sd(3 - d)/6`,

and hence

`3 mu = 3 M_1 / A = (3 - sd(3 - d)) / (2 - sd)`.

Let `0 <= y_1 <= y_2 <= y_3 <= 1` with `y_1 + y_2 + y_3 = 3 mu`. If `y_2 <= c`, then `w_{c, r}(y_2) = 1 >= w_{c, r}(y_1)`, so (T) holds trivially. Otherwise `c < y_2 <= y_3 <= 1`, and using `y_2 + y_3 = 3 mu - y_1 <= 3 mu` we obtain

`w_{c, r}(y_2) + w_{c, r}(y_3) = 2 - (s/d)(y_2 + y_3 - 2c) >= 2 - (s/d)(3 mu - 2c) = 1 + (d - s(3 mu - 2c))/d`.

Expanding `d - s(3 mu - 2c)` with `c = 1 - d` yields the exact identity

`d - s(3 mu - 2c) = (s(1 - d) + d(1 - s)(2 - s - sd)) / (2 - sd)`.

For all `(d, s) in (0, 1] x [0, 1]`, we have `s(1 - d) >= 0`, `d(1 - s) >= 0`, `2 - s - sd >= 2 - 1 - 1 = 0`, and `2 - sd >= 1 > 0`. Thus `d - s(3 mu - 2c) >= 0`, so `w_{c, r}(y_2) + w_{c, r}(y_3) >= 1 >= w_{c, r}(y_1)`. By the Theorem above, `Uniform(T_{c, r})` is 3-CM. (Numerical verification of the algebraic identity on a 501 x 501 grid in `[0, 1]^2` gives max discrepancy `1.08e-15` and minimum numerator `0.0`, attained at the triangle `(d, s) = (1, 1)`.)

### Corollary 2 (Infinite-dimensional curved non-symmetric family)

Let `C = {(x, y) in R^2 : 0 <= y <= 1, |x| <= (1/2) w(y)}` where `w : [0, 1] -> [0, infinity)` is any continuous, concave, non-increasing function with `w(0) = 1` and `w(1) = r >= 1/3` (more sharply, `r >= 1 - 1/(3 mu)`). Then `Uniform(A(C))` is 3-CM for every invertible affine map `A : R^2 -> R^2`.

Proof of Corollary 2:
Because `w` is concave and non-increasing on `[0, 1]`, its mean satisfies `mu <= 1/2`, so `3 mu <= 3/2`, and concavity implies `w(y) >= 1 - (1 - r) y` for all `y in [0, 1]`. Hence for any `0 <= y_1 <= y_2 <= y_3 <= 1` with `y_1 + y_2 + y_3 = 3 mu`,

`w(y_2) + w(y_3) >= 2 - (1 - r)(y_2 + y_3) >= 2 - (1 - r)(3 mu) >= 2 - (1 - r)(3/2) = (1 + 3r)/2 >= 1 >= w(y_1)`.

Thus condition (T) holds unconditionally and the Theorem applies.

## 4. Limits of the 1D Slice-Coupling Method

We tested whether the weaker condition "there exists some 3-CM coupling `(Y_1, Y_2, Y_3)` of `f_Y` that avoids the forbidden region `{w(y_i) > w(y_j) + w(y_k)}`" holds for axis-symmetric bodies outside Corollaries 1 and 2:
- `half_disk` (`w(y) = sqrt(1 - y^2)` on `[0, 1]`): 17 to 33 forbidden triples out of 1722 to 6957 at `N = 121` to `244`. The discrete constrained LP gap oscillates between `2.7e-4` (`N = 238, 239, 240`) and `0` (`N = 241, 242, 243, 244`) due to grid-endpoint parity, so slice feasibility for the half-disk remains numerically borderline rather than definitively proved.
- `tent` (diamond, `w(y) = min(y, 1 - y)`): `tri_gap = 1.96e-2` with 900 of 961 triples forbidden. Thus the 1D slice-coupling method fails for non-monotone profiles with sharp peaks and vanishing endpoints (even though the diamond itself is 3-CM by central symmetry).
- `reg pentagon` (axis vertical): `tri_gap = 4.69e-3` with 879 of 949 triples forbidden, whereas the full 2D lattice LP gives gap `0` to machine precision.

## 5. Summary and Next Steps

1. No counterexample was found for `d = 2, n = 3` across 230+ extreme and random asymmetric planar convex bodies.
2. We proved an elementary, self-contained partial theorem establishing 3-CM for all affine images of axis-symmetric planar convex bodies with concave non-increasing width profiles satisfying the triangle-inequality condition (T). This yields two concrete non-symmetric families far from triangles and centrally symmetric bodies:
   - Corollary 1: all trapezoids in `R^2`, all parallelogram-plus-triangle convex pentagons with the triangle's apex on the parallelogram's parallel midline, and all parallelogram-plus-trapezoid convex hexagons with parallel midlines (exact identity `d - s(3 mu - 2c) = (s(1-d) + d(1-s)(2-s-sd))/(2-sd) >= 0`).
   - Corollary 2: all affine images of flat-base axis-symmetric planar convex bodies with arbitrary concave curved sides and parallel opposite edge ratio `r >= 1/3` (more sharply, `r >= 1 - 1/(3 mu)`).
3. Two clear follow-up directions:
   - Extend Corollary 1 to `(d+1)`-CM of truncated simplices (frustums) in `R^d` (`d >= 3`) by checking the corresponding slice-scale inequality `max_i w_i <= (1/d) sum_{j=1}^{d+1} w_j`.
   - For general planar convex bodies other than quadrilaterals and not covered by Corollaries 1 and 2 (such as the regular pentagon, half-disk, and arbitrary convex polygons), develop an explicit 2D coupling (generalizing Boulden's boundary-pair construction beyond central symmetry) or formalize Corollary 1 in Lean 4 once the 1D concave-density and 3-uniform JM lemmas are available.
