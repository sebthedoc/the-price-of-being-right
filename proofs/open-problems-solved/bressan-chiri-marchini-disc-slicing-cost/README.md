# Bressan, Chiri, and Marchini: Disc Slicing Conjecture (Partial Result)

Problem 271 in *The Price of Being Right* (Edition v53.207, status: `part`, `math.OC`, Sig 4/5).

Source: Alberto Bressan, Maria Teresa Chiri, and Elsa M. Marchini, "On the Value Function for a Class of Set Motion Problems", arXiv:2609.36133 (submitted 28 September 2026, `math.OC`, 24 pp.), Section 5, Conjecture 5.1, p. 15; companion paper "Optimal Slicing Problems", arXiv:2609.36149 (submitted 28 September 2026, `math.OC`).

## Summary

Conjecture 5.1 asks whether among all bounded open sets `G subset R^2` with finite perimeter and unit area, the disc `D` maximizes the optimal slicing cost `V(G)`, with `V(D) = (2 / (3 sqrt(pi))) * (1 + log 4) = 0.897548281215` and equality if and only if `G` is a disc. (This problem is distinct from Bourgain's slicing conjecture in convex geometry.)

We prove a sharper diameter threshold theorem for convex sets and establish strict upper bounds for the unit-area Reuleaux triangle, while leaving full Conjecture 5.1 open:

- Theorem (fully proved, elementary analytic proof): For every bounded open convex set `G subset R^2` with area `T = L^2(G) > 0` and diameter `d = diam(G)`, `V(G) <= (4 / (3 d)) * T^2`. The proof establishes the sharp concave `L^2/L^1` inequality `int_a^b l(s)^2 ds <= (4 / (3 (b - a))) * (int_a^b l(s) ds)^2` via a non-negative tent-function decomposition of piecewise-linear interpolants and Minkowski's inequality in `L^2[0, 1]`. Consequently, Conjecture 5.1 holds for all bounded open convex sets with `diam(G) / diam(D) >= pi / (1 + log 4) = 1.3165151394` (for unit area, `diam(G) >= 1.4855282565`; e.g., unit-area rectangles with aspect ratio `L / W >= 1.569750`). This improves the commented-out draft bound `d / d_D >= 3 pi / (2 (1 + log 4)) = 1.9747727092` (written as `1.98 d_B`) in `eradicost-24.tex` by an exact factor of `3/2`.
- Reuleaux triangle upper bounds (strictly below `V(D) = 0.897548281215`):
  - Pure straight-chord corner-to-corner slicing (`c_th = 0`, `p = 3.0`) yields `V(R) <= 0.8699782220` (`-0.02757006` below `V(D)`), with an analytic convexity proof of admissibility.
  - Outward-bowed circular-arc slicing (`c_th = pi/3`, `p = 2.5`, `r = 3.0`) yields `V(R) <= 0.8226257201` at `N = 10000` (`0.8226256702` at `N = 2000`; `-0.0749226` below `V(D)`, `min_dA = +5.613e-10`), with numerical admissibility verification.
- Also included in `PROOF.md`: scaling analysis showing why a small central hole `D_1 \ B_rho(0)` gives an `O(rho^{3/2})` V-cut saving that dominates the `O(rho^2)` area-rescaling gain, and upper bounds via intersected disc arcs for Fourier perturbations and regular `n`-gons (no counterexample found).
- Still open: full Conjecture 5.1 across general bounded open sets with finite perimeter, and across bounded open convex sets in the gap `1 < diam(G) / diam(D) < pi / (1 + log 4) = 1.3165151394`.

## Files

- [`PROOF.md`](PROOF.md): complete technical report with verbatim Conjecture 5.1 from arXiv:2609.36133, self-contained proof of the convex diameter bound theorem, Reuleaux triangle constructions and verification summary, punctured-disc analysis, Fourier/polygon tests, and gate audit notes.

## Verification Status

Independently audited in `swarm6/gate/bressan-slicing/GATE.md` (verdict `PASS`, 29 December 2026: all source citations verified verbatim against `arXiv:2609.36133`, novelty confirmed against both active and commented TeX, tent-function + Minkowski proof verified line by line and on adversarial concave functions with max `I_2 / I_1^2 = 4/3` and reconstruction error `<= 2.44e-15`, and both Reuleaux triangle bounds independently verified) and recorded in `verification/ledger/` as `V-11318`. No Lean 4 formalisation yet. Literature searches as of 29 December 2026 found no proof, disproof, counterexample, or follow-up for `arXiv:2609.36133` or `arXiv:2609.36149`. The report and independent gate check were performed by AI agents; no human expert has reviewed this result.
