# Release notes: v53.226

> Priority note added in v53.242 (Problem 290). Earlier work: C. Grunspan, https://zenodo.org/records/24974129 (8 December 2026) and https://zenodo.org/records/25563853 (23 December 2026), proves the conjecture for all convex quadrilaterals and every n >= 3, which covers all the trapezoids here. For the pentagons, hexagons and curved families we found no earlier answer.

Date: 29 December 2026, 20:14 UTC

Problem 290 (`part`, `q-fin`/`math.PR`, Sig 5/5): `wang-uniform-convex-body-complete-mixability`.
Source: Ruodu Wang, "Current Open Questions in Complete Mixability", Probability Surveys 12:13-32, 2015, `arXiv:1411.6190`, Section 2.5, Open Problem 5 (p. 16).

- Slice-Coupling Theorem: compact planar convex bodies affinely equivalent to `{(x, y) : 0 <= y <= 1, |x| <= (1/2) w(y)}` with continuous, concave, non-increasing `w` (`w(0) = 1`) satisfying the triangle-inequality condition (T) are 3-CM.
- Corollary 1: proves 3-CM for `Uniform(A(T_{c, r}))` for all `c in [0, 1)`, `r in [0, 1]`, and invertible affine maps `A : R^2 -> R^2`, via the exact identity `d - s(3 mu - 2c) = (s(1 - d) + d(1 - s)(2 - s - sd)) / (2 - sd) >= 0` (`d = 1 - c`, `s = 1 - r`). Covers all trapezoids in `R^2` (`c = 0, r in (0, 1)`), all convex pentagons formed by gluing a triangle along one side of a parallelogram with apex on the parallel midline (`c in (0, 1), r = 0`), and all convex hexagons formed by gluing a trapezoid to a parallelogram along a shared base with parallel midlines (`c in (0, 1), r in (0, 1)`).
- Corollary 2: proves 3-CM for the infinite-dimensional curved non-symmetric family with continuous, concave, non-increasing `w`, `w(0) = 1`, and `w(1) = r >= 1/3` (more sharply, `r >= 1 - 1/(3 mu)`), and its affine images.
- Numerical hunt: no counterexample found across 230+ extreme and random asymmetric planar convex bodies.
- What remains open: general non-symmetric planar convex bodies outside Corollaries 1 and 2 (such as the regular pentagon, half-disk, and arbitrary convex polygons) and higher dimensions (`d >= 3`).
- Verification: independently audited in `swarm6/gate/wang-cm/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11337`. No Lean 4 formalisation yet.
- Counts: 279 entries = 276 solved open problems (194 in full, 82 in part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

Links:
- [Problem 290 page](https://sebthedoc.github.io/the-price-of-being-right/solved/wang-uniform-convex-body-complete-mixability.html)
- [PROOF.md](../proofs/open-problems-solved/wang-uniform-convex-body-complete-mixability/PROOF.md)
- [README.md](../proofs/open-problems-solved/wang-uniform-convex-body-complete-mixability/README.md)
