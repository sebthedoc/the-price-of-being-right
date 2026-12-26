# Problem 215 (Whole): Counterexample to Learning Convergence in Quint and Weretka (2022)

**Paper:** Daniel Quint and Marek Weretka, *Slope-Takers in Anonymous Markets*, January 31, 2022 draft (GRAPE WP 64), Section 3.2 ("Learning with Random Endowments"), p. 10, Idea 1 (published as *American Economic Journal: Microeconomics* 15(4), 306-318, 2023, DOI `10.1257/mic.20220078`; paywalled version not opened).

**Status:** Whole (refutes Idea 1 as printed in the January 31, 2022 draft via an explicit counterexample satisfying every printed hypothesis).

## What Lean checks (`Main.lean`)

`Main.lean` (commit `95c8dc48b`, 1,522 lines, 75,663 bytes, Lean 4.36 + Mathlib, zero errors/warnings/`sorry`, standard axioms only) proves in namespace `QuintWeretka2022`:

- Unique equilibrium (`unique_equilibrium`) and exact `C^2`, strictly concave utility construction with `u''' >= 0` wherever defined and strictly positive marginal utilities on `(0, 9.1]`.
- Exact 2-period price-impact learning cycle with `I = 3` traders (two identical sellers with mean endowment `4`, one buyer with mean endowment `1`): `(3, 3, 6) -> (3, 3, 2) -> (3, 3, 6)` at prices `16` and `22` and holdings `(2, 2, 5)` and `(1, 1, 7)`.
- Local constancy of residual-supply slope and exact IV regression ratio inside explicit endowment and belief boxes (`learningStep_on_A`, `learningStep_on_B`).
- Log-space `l_inf` contraction factor `<= 4/5` per period (`contract_A_to_B`, `contract_B_to_A`, `orbit_contracts_to_cycle`), proving non-convergence (`orbit_not_convergent`, `quint_weretka_2022_counterexample`) from an open set `N_A union N_B` of initial beliefs, plus `nonvacuous_witness`.

## Scope caveats

- The exact piecewise-quadratic utility is not globally DARA (absolute risk aversion rises slightly on flat-curvature segments).
- The example uses heterogeneous utilities (two identical sellers and one buyer); the printed conjecture does not require identical utilities.
- Non-convergence is proved on an open neighborhood `N_A union N_B` around the 2-cycle rather than from every starting point in `R_+^3`.
- Tested strictly against the January 31, 2022 draft (the paywalled *AEJ:Micro* 2023 version was not opened).

## Verification

- Independent statement check (`STATEMENT_CHECK.md`): `PASS`.
- Independent second prior-answer search (`SECOND_SEARCH.md`): no prior answer found across DataCite (15 depositors), Zenodo, arXiv, Crossref, Semantic Scholar (1 citing survey), and web searches.
