# Release notes: v53.212

Date: 29 December 2026

New open problem 276 (solved in full, disproof; `math.AG` / `math.CO`, Sig 4/5): Kefeng Liu, Kaige Wei, and Hao Xu (2026), in arXiv:2612.38730v1 (submitted 23 Dec 2026), Conjecture 1.1, p. 3.

- Conjecture 1.1 (Mixed Lorentzianity of Witten r-spin polynomials) is false at `r = 6`, the smallest spin order left open by Theorem 6.1(3).
- Counterexample 1 (primary): `r = 6, g = 0, n = 7, a = (2,2,2,2,2,2,4), c = 2, d = 2, l = 0, kappa_0 = 5`. Under the nonnegative linear specialization `x_1 = ... = x_6 = u/5`, `x_7 = v/5`, `y_1 = ... = y_s = w/s`, the 3 x 3 reduced Gram matrix has exact determinant `det(G_s) = 25(594 - s)/(1296 s)`, with `det(G_594) = 0` and `det(G_595) = -5/154224 < 0`. For every integer `s >= 595`, `G_s` has signature `(2, 1)` (leading entries `27 > 0` and leading 2 x 2 minor `-15/4 < 0`), so the full Hessian has at least two positive eigenvalues. Explicit orthogonal positive pair at `s = 595`: `e_0 = (1, 0, 0)`, `w = (13487/21417, 1, -10710/7139)`, giving `q(e_0, e_0) = 27`, `q(e_0, w) = 0`, `q(w, w) = 5/257004`.
- Counterexample 2: `r = 6, g = 0, n = 8, a = (1,3,3,3,3,3,3,3), c = 3, d = 2, l = 0, kappa_0 = 6`. Breaks for every integer `s >= 714`, with `s_crit = 102009/143`, `det(G_713) = 30625/449087328 > 0`, `det(G_714) = -5425/42830208 < 0`, and leading 2 x 2 minor `-1190105/46656 < 0`.
- Scope note: pure genus-0 descendant polynomials (`s = l = 0`) remained unrefuted across the tested range (1,585 admissible lists, 1,874 Hessians, 0 counterexamples).
- Verification: independently audited in `swarm6/gate/liu-wei-xu/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11323`. Exact Python verifier included; no Lean 4 formalisation yet.
- Counts: 262 solved open problems (192 in full, 70 in part).

Links:
- [Problem 276 page](https://sebthedoc.github.io/the-price-of-being-right/solved/liu-wei-xu-witten-mixed-lorentzianity.html)
- [PROOF.md](../proofs/open-problems-solved/liu-wei-xu-witten-mixed-lorentzianity/PROOF.md)
- [verify_counterexample.py](../proofs/open-problems-solved/liu-wei-xu-witten-mixed-lorentzianity/verify_counterexample.py)
- [README.md](../proofs/open-problems-solved/liu-wei-xu-witten-mixed-lorentzianity/README.md)
