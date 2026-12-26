# Edition v53.70: Oki and Sato (2026) Problem 6.2 disproved (with convex hull)

Published 26 December 2026, 15:44:39 UTC (building on commit `1365337`).

## New open problem solved in v53.70 (Whole: negative answer)

- **Problem 198:** *No polyhedral convex potential for ascending auctions with payment frictions (with convex hull)* (Taihei Oki and Ryosuke Sato, *Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis*, `arXiv:2604.10563v3`, accepted at EC'26, Section 6, Problem 6.2, pp. 22-23).
  - **Answer:** **No (whole).** Even with the convex hull explicitly included in condition (i), and even without assuming continuity of `d`, non-negativity of `L`, or condition (ii), no polyhedral convex potential function `L` and positive direction map `d` exist in general. An explicit two-good, three-buyer market with normalized, monotone, `M^natural`-concave valuations and linear non-separable payment functions (`det [[1, 2], [2, 1]] = -3 != 0`) gives a 2-row Farkas contradiction (`3b <= 0` vs `b > 0`).
  - **Lean vs. paper split:** `proofs/open-problems-solved/oki-sato-frictions-potential/Main.lean` (423 lines, pure Lean 4.36, zero Mathlib, exit 0, 0 errors, zero `sorry`/`admit`/`native_decide`/custom axioms, standard axioms only) verifies the finite/rational market properties and cleared-denominator Farkas algebra. The real-analysis bridge (polyhedrality plus singleton subdifferential on the connected open triangle `W` implies a constant affine piece on its closure and tangent orthogonality along `C1` and `C2`, plus rational-to-real extension) is proved on paper.
  - **Verification:** Independent statement check passed (`VERDICT: YES`); independent second prior-answer search found no earlier answer (`VERDICT: YES`).
  - **Open questions sync:** Updated item `T2-47` in `OPEN_QUESTIONS.md` and `docs/open-questions.html` to mark Problem 6.2 solved (with the convex hull) and link to [Problem 198](https://sebthedoc.github.io/the-price-of-being-right/solved/oki-sato-frictions-potential.html).

## Counts

- Published open problems solved: **185** (**145** in full, **40** in part), plus **2** answered earlier by others and excluded from the count (`187` entries in total).

All proofs were found, written, and checked by AI systems; no independent human referee has examined them.
