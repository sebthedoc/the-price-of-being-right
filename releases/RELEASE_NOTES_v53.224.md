# Release notes: v53.224

Date: 29 December 2026, 19:53 UTC

Problem 288 (`whole`, disproof, `math.OC`, Sig 4/5): `pirau-hildebrand-chares-3d-p-norm-cone-barrier`.
Source: Vitali Pirau and Roland Hildebrand, "Improving the lower bound on the barrier parameter", `arXiv:2612.13010v1` (`math.OC`, 8 December 2026), Theorem 2 (eq. (12), p. 12) and Section 4.1 (p. 14).

- Analytic disproof for every `p` in `(1, inf) \ {2}`: shows that Chares's scaled universal barrier `kappa(p) U_p` on the 3-dimensional `p`-norm cone `P_{p,2}` violates self-concordance strictly in the interior of `P_{p,2}`, using null coordinates, an exact two-order comparison kernel `g_q`, strict sign of `Delta_q`, dominated convergence, and the leading asymptotic expansion of `R_p^+` in both regimes (`s -> 0^+` for `2 < p < inf` and `S -> +inf` for `1 < p < 2`).
- Interval certification (`verify_chares.py`, `mpmath.iv`, 50 digits): certifies the rational counterexample at `p = 3/2` (`q = 3`), `kappa(3/2) = 3/4`, `w = (5, 4, 0)`, `h = (1, 1, 0)` with `R_{3/2}(w, h) in [0.75146793514537, 0.75534508824955]`, so `R_{3/2} - 3/4 >= +0.001467935145 > 0`. At `p = 3` and `p = 4` with `n_left = 2400`, `verify_chares.py` returns `INCONCLUSIVE` (intervals straddle `kappa`).
- Independent check (`verify_independent.py`, 50-digit `mpmath`): compares 4th-order central finite differences against analytic moments (`p = 2` yields `R = 2/3` to `1.6e-13`; `p = 3, 3/2, 4` agree to better than `2e-13`).
- Literature note: a separate prior disproof in the literature refuted Chares's conjecture for the 3-dimensional power cone, which is a distinct cone from `P_{p,2}`.
- What remains open: whether some other barrier (or a larger multiple of `U_p`) achieves the Theorem 2 lower bound `b_p = 3 kappa(p)`.
- Verification: independently audited in `swarm6/gate/pirau-chares/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11335`. No Lean 4 formalisation yet.
- Counts: 277 entries = 274 solved open problems (194 in full, 80 in part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

Links:
- [Problem 288 page](https://sebthedoc.github.io/the-price-of-being-right/solved/pirau-hildebrand-chares-3d-p-norm-cone-barrier.html)
- [PROOF.md](../proofs/open-problems-solved/pirau-hildebrand-chares-3d-p-norm-cone-barrier/PROOF.md)
- [verify_chares.py](../proofs/open-problems-solved/pirau-hildebrand-chares-3d-p-norm-cone-barrier/verify_chares.py)
- [verify_independent.py](../proofs/open-problems-solved/pirau-hildebrand-chares-3d-p-norm-cone-barrier/verify_independent.py)
- [README.md](../proofs/open-problems-solved/pirau-hildebrand-chares-3d-p-norm-cone-barrier/README.md)
