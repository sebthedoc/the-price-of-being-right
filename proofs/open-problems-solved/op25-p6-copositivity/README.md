# Problem 214 (Part): Strict Interior `tau > 0` Copositivity for Monograph OP-2.5 (`P6`, `M = 3`, Rank-2 & Rank-3)

**Source:** Monograph open problem `OP-2.5` (`P6`, `M = 3`, rank-2 and rank-3 correlation matrices).

**Status:** Part only (`STATEMENT_CHECK.md`: `VERDICT: PARTIAL | SCOPE: part`). Unconditionally closes the entire strict interior `tau > 0` copositivity core across all eight sign patterns of `(d1, d2, d3)`. The `tau < 0` regime (`Pi_Lambda >= 0` and the excess bound) remains open.

## What Lean checks (`Main.lean`)

`Main.lean` (from `Main_r5.lean`, commit `01cf1047b`, 3,029 lines, 186,202 bytes, Lean 4.36 + Mathlib, exit 0, zero errors/warnings/`sorry`/`native_decide`, 45/45 audited main theorems and certificate lemmas strictly `[propext, Classical.choice, Quot.sound]`) proves in namespace `OP25.P6M3`:

- Master theorem `tau_pos_copositive`: for every strictly ordered spectrum `0 < l3 < l2 < l1 < 1/2`, every positive correlation triple `(r12, r13, r23) in (0, 1]^3` with `detCorr >= 0` (covering both rank-2 and rank-3 correlation matrices), and every `v in R^3` with `v_i >= 0`, the reduced `P6` quadratic form `symQuad3` (with the positive `A_ij` terms omitted) is nonnegative across all eight sign patterns of `(d1, d2, d3)`.
- Exact cubic-in-`u` simplex decompositions (`r5_Nc1_split`, `r5_Nt2_split`, `r5_Nc3_split`) closing the formerly open `(1, 1, 0)` and `(0, 1, 1)` Schur-minor branches (`schur_110_unconditional`, `schur_011_unconditional`).
- Supporting lemmas for `tau < 0` (`limitN_quad_nonneg` at `lambda -> 1/2^-`, `piLambda_c1_num_pos`, `piLambda_c3_num_pos`).

## What remains open

- The `tau < 0` case (`Pi_Lambda >= 0` and the excess bound `(1/2) Pi_{Lambda^2} + Pi_{Lambda^3} <= (1/4)(lambda_1 Pi_I + Pi_Lambda)`).
- Formalizing in Lean the matrix-trace-to-`symQuad3` reduction (verified in exact Python `Fraction` arithmetic), sign-flip symmetry for two-negative `tau > 0` triples, and degenerate boundary cases (`l_i = l_j`, `l_3 = 0`, `l_1 = 1/2`, `tau = 0`).

## Verification

- Independent statement check (`STATEMENT_CHECK.md`): `VERDICT: PARTIAL | SCOPE: part`, concrete rank-2 witness at `detCorr(0.9, 0.9, 0.62) = 0`.
- Independent second prior-answer search (`SECOND_SEARCH.md`): `VERDICT: YES` (no prior answer found across arXiv, Crossref, OpenCitations, Zenodo, DataCite including 15 frequent depositors, and GitHub `lefttosolve2/open-math-agents`).
