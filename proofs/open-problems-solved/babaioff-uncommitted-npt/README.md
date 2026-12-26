# Problem 213 (Part): Exact Peeling Optimum for Uncommitted Buyers with No Positive Transfers (BKL EC 2012, Example 5.3)

**Paper:** Moshe Babaioff, Robert Kleinberg, and Renato Paes Leme, *Optimal Mechanisms for Selling Information*, *Proceedings of the 13th ACM Conference on Electronic Commerce (EC '12)*, pp. 92-109, DOI `10.1145/2229012.2229024`, `arXiv:1204.5519 [cs.GT]`, Open Problem 5.1 / Example 5.3.

**Status:** Part only. Determines the exact peeling optimum `R* = -5/2 - (3/2) W_{-1}(-(9/5) e^{-17/9}) ~ 0.4826981285` on Example 5.3 and proves the convex dual bound `R <= R*` via `L_full` / `L_peel`. General Open Problem 5.1 (arbitrary contexts `(u, mu)` and algorithmic decidability of target revenue `R`) remains open, and ruling out arbitrary randomized early-exit / partial-information leaves inside `T_1` in the full analytical bridge remains on paper / partially open.

## What Lean checks (`Main.lean`)

`Main.lean` (commit `95c8dc48b`, 1,091 lines, 48,732 bytes, Lean 4.36 + Mathlib, zero errors/warnings/`sorry`/`native_decide`, 32/32 audited declarations strictly `[propext, Classical.choice, Quot.sound]`) proves in namespace `BKL53`:

- Exact rational verification over `Q` of the height-6 (`k = 2`) peeling protocol witness achieving `R = 47/100 > 7/15` (`witness47_valid`, `witness47_revenue`, `witness47_gt_bkl`, `exists_height6_witness_47_100`) and the BKL Fig. 2 baseline (`bklFig2_valid`, `bklFig2_revenue`).
- Existence and uniqueness of `rho* in (3/20, 1/6)` satisfying `yTilde(rho*) = 1/5` and the transcendental equation `exp((9/5) x - 17/9) = x` for `x = 1 + 2 rho* / 3 > 1` (`exists_unique_rhoStar`, `rhoStar_exp_eq`, `RStar_bounds`).
- Complete convex dual certificate `L_peel` and extended `L_full` with positive homogeneity, subadditivity, convexity, finite-sum closure, base case, early-exit leaf closure, payment-step closure, monotonicity, and root revenue bound `dual_root_bound_Lfull : y0 + y1 <= RStar`.

## Verification

- Independent statement check (`STATEMENT_CHECK.md`): exact `Q` verification of BKL Fig. 2 (`7/15`), height-6 witness (`47/100`), all 11 uniform peeling ladder rows (`k = 1..500`), 80-digit `mpmath` evaluation of `R*`, and transcendence via Hermite-Lindemann.
- Independent second prior-answer search (`SECOND_SEARCH.md`): no prior answer found across DataCite (15 depositors), Zenodo, arXiv, Crossref, OpenAlex, Semantic Scholar (100 citing papers screened), and web searches.
