# Liu, Wei, and Xu (2026): Mixed Lorentzianity for Witten r-spin numbers (Problem 276)

Status: solved in full (`whole`, disproof), independently audited in `swarm6/gate/liu-wei-xu/GATE.md` (verdict `PASS`, 29 December 2026; ledger `V-11323`). The companion repository has a partial Lean formalisation (the arithmetic of the two counterexamples, not the full argument).

Source: Kefeng Liu, Kaige Wei, and Hao Xu, "Two conjectures on Lorentzian polynomial and balancing inequality for Witten r-spin numbers", `arXiv:2612.38730v1` (`math.AG`, cross-listed `math.CO`, submitted 23 Dec 2026, 46 pp.), Conjecture 1.1, p. 3.

## Summary of the disproof

Conjecture 1.1 (Mixed Lorentzianity) asserts that the generating polynomial `F_{g,a;s,l}^{(r)}(x_1, ..., x_n, y_1, ..., y_s, z_1, ..., z_l)` of mixed intersection numbers of Witten's r-spin class with psi-, kappa-, and Hodge classes is Lorentzian for all `s, l >= 0`. It is false.

- Counterexample 1 (primary): `r = 6, g = 0, n = 7, a = (2, 2, 2, 2, 2, 2, 4), c = 2, d = 2, l = 0, kappa_0 = 5`. Under the nonnegative linear specialization `x_1 = ... = x_6 = u/5`, `x_7 = v/5`, `y_1 = ... = y_s = w/s`, the 3 x 3 reduced Gram matrix of `kappa_0^{2-s} H_s` has exact determinant `det(G_s) = 25(594 - s)/(1296 s)`, with `det(G_594) = 0` and `det(G_595) = -5/154224 < 0`. For every integer `s >= 595`, `G_s` has signature `(2, 1)` (leading entries `G_s[0][0] = 27 > 0`, leading 2 x 2 minor `-15/4 < 0`, `det(G_s) < 0`), so by Cauchy interlacing / Sylvester's law of inertia the full `(7 + s) x (7 + s)` Hessian has at least two positive eigenvalues. At `s = 595`, the explicit orthogonal positive pair `e_0 = (1, 0, 0)` and `w = (13487/21417, 1, -10710/7139)` satisfies `q(e_0, e_0) = 27 > 0`, `q(e_0, w) = 0`, and `q(w, w) = 5/257004 > 0`.
- Counterexample 2: `r = 6, g = 0, n = 8, a = (1, 3, 3, 3, 3, 3, 3, 3), c = 3, d = 2, l = 0, kappa_0 = 6`. The reduced Gram matrix has critical threshold `s_crit = 102009/143` (about `713.349650`), with `det(G_713) = 30625/449087328 > 0`, `det(G_714) = -5425/42830208 < 0`, and leading 2 x 2 minor `-1190105/46656 < 0`, so Conjecture 1.1 fails for every integer `s >= 714`.

## Scope note

Pure genus-0 descendant polynomials (`s = l = 0`) remained unrefuted across the tested range (1,585 admissible lists, 1,874 Hessians, 0 counterexamples). Both counterexamples occur at `r = 6`, the smallest spin order left open by Theorem 6.1(3) (which proves Conjecture 1.1 for `2 <= r <= 5` in genera 0 and 1).

## Reproduction

```bash
python3 verify_counterexample.py
```

Uses Python 3 standard library only and runs in under 1 second with exact `fractions.Fraction` arithmetic. See [`PROOF.md`](PROOF.md) for the full writeup.

Companion package: [github.com/sebthedoc/liu-wei-xu-disproof](https://github.com/sebthedoc/liu-wei-xu-disproof) (Zenodo DOI [10.5281/zenodo.25767781](https://doi.org/10.5281/zenodo.25767781)).
