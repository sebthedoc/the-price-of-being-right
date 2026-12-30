# pirau-hildebrand-chares-3d-p-norm-cone-barrier (Problem 288, whole)

Source: Vitali Pirau and Roland Hildebrand, "Improving the lower bound on the barrier parameter", `arXiv:2612.13010v1` (`math.OC`, 8 Dec 2026), Theorem 2 (eq. (12), p. 12) and Section 4.1 (p. 14).

Status: solved in full (`whole`, disproof, `math.OC`, Sig 4/5, Edition `v53.224`). Independently audited in `swarm6/gate/pirau-chares/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11335`. No Lean 4 formalisation yet.

Result: Chares's conjecture is false for every `p` in `(1, inf) \ {2}`. The scaled universal barrier `kappa(p) U_p` on the 3-dimensional `p`-norm cone `P_{p,2}` violates the self-concordance inequality `D^3 F[h, h, h] <= 2 (D^2 F[h, h])^(3/2)` strictly in the interior of `P_{p,2}` for every `p != 2`.

Scope of analytic proof vs interval certification:
- The exact analytic proof in `PROOF.md` covers all `p` in `(1, inf) \ {2}` via null coordinates `G_p(s)`, an exact two-order comparison kernel `g_q(w) = (2q)^alpha w^alpha (1 - w)^(1 - alpha)`, strict sign of `Delta_q = f_q - g_q`, dominated convergence, and the leading asymptotic expansion of the self-concordance ratio `R_p^+`.
- `verify_chares.py` uses rigorous interval arithmetic (`mpmath.iv`, 50 digits, 2nd-order interval jet midpoint rule with exact second-derivative error term and closed-form endpoint bounds) to certify the rational counterexample at `p = 3/2` (`q = 3`), `kappa(3/2) = 3/4`, `w = (5, 4, 0)`, `h = (1, 1, 0)`: `R_{3/2}(w, h) in [0.75146793514537, 0.75534508824955]`, so `R_{3/2} - 3/4 >= +0.001467935145 > 0`. At `p = 3` and `p = 4` with `n_left = 2400`, `verify_chares.py` returns `INCONCLUSIVE` (intervals straddle `kappa`).
- `verify_independent.py` runs an independent 50-digit `mpmath` check comparing 4th-order central finite differences against analytic moments (`p = 2` gives `R = 2/3` to `1.6e-13`; `p = 3, 3/2, 4` agree to better than `2e-13`).

Prior literature note:
- A separate prior disproof in the literature refuted Chares's conjecture for the 3-dimensional power cone, which is a distinct cone from `P_{p,2}`. `arXiv:2612.13010v1` (8 Dec 2026) states Chares's conjecture on `P_{p,2}` as open and matching its Theorem 2 lower bound.

What remains open:
- Theorem 2 proves the necessary lower bound `nu_opt(P_{p,2}) >= b_p = 3 kappa(p)`. This disproof refutes self-concordance of the particular scaled universal barrier `kappa(p) U_p`, but does not determine whether some other barrier (or a larger multiple of `U_p`) achieves `nu_opt(P_{p,2}) = b_p`.

Files:
- `PROOF.md`: complete analytic disproof for all `p` in `(1, inf) \ {2}` and numerical summary.
- `verify_chares.py`: interval-arithmetic (`mpmath.iv`) certification script (certifies `p = 3/2`; `p = 3, 4` return `INCONCLUSIVE` at `n_left = 2400`).
- `verify_independent.py`: independent 50-digit `mpmath` check comparing 4th-order central finite differences against analytic moments.

Companion package: [github.com/sebthedoc/pirau-chares-disproof](https://github.com/sebthedoc/pirau-chares-disproof) (Zenodo DOI [10.5281/zenodo.25768751](https://doi.org/10.5281/zenodo.25768751)).
