# Release notes: v53.207

Date: 29 December 2026

New open problem 271 (solved in part; `math.OC`, Sig 4/5): Alberto Bressan, Maria Teresa Chiri, and Elsa M. Marchini (2026), in arXiv:2609.36133 (submitted 28 September 2026), Section 5, Conjecture 5.1, p. 15. Distinct from Bourgain's slicing conjecture in convex geometry.

- Convex diameter bound (fully proved, elementary analytic proof): `V(G) <= (4 / (3 d)) * T^2` for every bounded open convex set `G subset R^2` with area `T = L^2(G) > 0` and diameter `d = diam(G)`, via the sharp concave `L^2/L^1` inequality `int l^2 <= (4 / (3 d)) (int l)^2` (tent-function decomposition + Minkowski's inequality). This proves Conjecture 5.1 for all bounded open convex sets with `diam(G) / diam(D) >= pi / (1 + log 4) = 1.3165151394` (for unit area, `diam(G) >= 1.4855282565`), an exact factor of `3/2` sharper than the commented-out draft bound `3 pi / (2 (1 + log 4)) = 1.9747727092` (`1.98 d_B`) in `eradicost-24.tex`.
- Reuleaux triangle upper bounds (strictly below `V(D) = 0.897548281215`): straight-chord corner-to-corner slicing (`c_th = 0`, `p = 3.0`) gives `V(R) <= 0.8699782220` with an analytic convexity proof of admissibility; outward-bowed circular-arc slicing (`c_th = pi/3`, `p = 2.5`, `r = 3.0`) gives `V(R) <= 0.8226257201` at `N = 10000` (`min_dA = +5.613e-10`) with numerical admissibility verification.
- Still open: full Conjecture 5.1 across general bounded open sets with finite perimeter, and across bounded open convex sets with `1 < diam(G) / diam(D) < 1.316515`.
- Verification: independently audited in `swarm6/gate/bressan-slicing/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11318`. No Lean 4 formalisation yet.
- Counts: 257 solved open problems (191 in full, 66 in part).

Links:
- [Problem 271 page](https://sebthedoc.github.io/the-price-of-being-right/solved/bressan-chiri-marchini-disc-slicing-cost.html)
- [PROOF.md](../proofs/open-problems-solved/bressan-chiri-marchini-disc-slicing-cost/PROOF.md)
- [README.md](../proofs/open-problems-solved/bressan-chiri-marchini-disc-slicing-cost/README.md)
