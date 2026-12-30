> Priority note (30 December 2026). Earlier work: C. Grunspan, https://zenodo.org/records/24974129 (8 December 2026) and https://zenodo.org/records/25563853 (23 December 2026), proves the conjecture for all convex quadrilaterals and every n >= 3, which covers all the trapezoids here. For the pentagons, hexagons and curved families we found no earlier answer.

# Problem 290: Complete mixability of uniform distributions on non-symmetric planar convex bodies (d = 2, n = 3)

- Status: solved in part (`part`, `q-fin`/`math.PR`, Sig 5/5)
- Source: Ruodu Wang, "Current Open Questions in Complete Mixability", Probability Surveys 12:13-32, 2015, `arXiv:1411.6190`, Section 2.5, Open Problem 5 (p. 16)
- Edition: `v53.226`
- Verification: independently audited in `swarm6/gate/wang-cm/GATE.md` (verdict `PASS`, 29 December 2026; ledger `V-11337`). No Lean 4 formalisation yet.

## Files

- `PROOF.md`: complete proof of the slice-coupling theorem, Corollary 1 (exact algebraic identity and geometric families), Corollary 2 (curved non-symmetric concave-width family), numerical counterexample hunt across 230+ asymmetric planar convex bodies, and limits of the 1D slice-coupling method.

## Summary

Ruodu Wang's Open Problem 5 (2015) asks whether the uniform distribution on every convex body C in R^d is n-completely mixable (n-CM) for all n >= d + 1 (equivalently, (d + 1)-CM). Recent work by Boulden (Dec 2026) covers centrally symmetric planar bodies and small neighborhoods of triangles and parallelograms, and Shmalo (Dec 2026) proves a linear bound n >= C d. Thus non-symmetric planar convex bodies (d = 2, n = 3) far from triangles and centrally symmetric sets form the smallest open frontier.

We prove a slice-coupling theorem establishing 3-CM for compact planar convex bodies affinely equivalent to {(x, y) : 0 <= y <= 1, |x| <= (1/2) w(y)} with continuous, concave, non-increasing w (w(0) = 1) satisfying the triangle-inequality condition (T): w(y_1) <= w(y_2) + w(y_3) for all 0 <= y_1 <= y_2 <= y_3 <= 1 with y_1 + y_2 + y_3 = 3 mu. This yields two non-symmetric families:

- Corollary 1: all affine images of T_{c,r} for c in [0, 1) and r in [0, 1], via the exact identity d - s(3 mu - 2c) = (s(1 - d) + d(1 - s)(2 - s - sd)) / (2 - sd) >= 0 (d = 1 - c, s = 1 - r). This covers every trapezoid in R^2 (c = 0, r in (0, 1)), every convex pentagon formed by gluing a triangle along one side of a parallelogram with apex on the parallel midline (c in (0, 1), r = 0), and every convex hexagon formed by gluing a trapezoid to a parallelogram along a shared base with parallel midlines (c in (0, 1), r in (0, 1)).
- Corollary 2: all affine images of flat-base axis-symmetric planar bodies with any continuous, concave, non-increasing width profile w(0) = 1, w(1) = r >= 1/3 (more sharply, r >= 1 - 1/(3 mu)).

General non-symmetric planar convex bodies outside Corollaries 1 and 2 (such as the regular pentagon and arbitrary convex polygons) and higher dimensions (d >= 3) remain open.
