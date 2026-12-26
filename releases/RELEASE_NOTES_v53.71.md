# Edition v53.71: Three new partial open-problem results (Problems 199, 200, and 201)

Published 26 December 2026, 16:07:35 UTC (building on commit `76866a9`).

## New open problems solved in part in v53.71

All three additions cleared both independent publication gates (`STATEMENT_CHECK`: `PARTIAL | SCOPE: part`, `SECOND_SEARCH`: `YES`).

- **Problem 199 (Part):** *Dealer value-function regularity in Barzykin, Bergault, and Gueant (2023)* (*Mathematical Finance* 33(1), 41-79, `arXiv:2106.06974v6`, p. 21, `10.1111/mafi.12367`).
  - **Lean vs. numerical split:** `proofs/open-problems-solved/barzykin-bergault-gueant-2023-dealer-value-function-regularity/Main.lean` (305 lines, Lean 4.36 + Mathlib, standard axioms only, zero errors/warnings/`sorry`) proves the continuous-`R` barrier, stationary-ODE (`k = 0, lambda_0 = 0`), and terminal-corner regularity failures (`not_semiConvex_scaled_three_halves`, `stationary_hj_eq_uBarrier`, `not_semiConcave_uAbs`, `not_differentiableAt_zero_uAbs`, `not_contDiff_one_uAbs`). The full finite-horizon integro-differential `(HJ)` equation with `k > 0`, `lambda_0 > 0`, and nonlocal jump integral `J[u]` remains numerical (including the monotone Lax-Friedrichs `exp4` smooth-baseline check at `N = 200..1600`).
  - **Page:** [Problem 199](https://sebthedoc.github.io/the-price-of-being-right/solved/barzykin-bergault-gueant-2023-dealer-value-function-regularity.html)

- **Problem 200 (Part):** *Instant arbitrage in the presence of jumps in Karatzas and Kardaras (2007)* (*Finance and Stochastics* 11(4), 447-493, `arXiv:0803.1877`, Remark 3.17, pp. 26-27, `10.1007/s00780-007-0047-3`).
  - **Paper vs. Lean split:** For a 1D quasi-left-continuous semimartingale with Lebesgue-dominated characteristics and uniform two-sided jump-support lower bounds `c_-, c_+ > 0`, a predictable survival-cone bound and Doleans-Dade uniqueness rule out zero-cushion instant arbitrage on paper. `proofs/open-problems-solved/karatzas-kardaras-2007-instant-arbitrage-jumps/Main.lean` (391 lines, pure Lean 4.36, zero Mathlib, standard axioms only) checks the discrete `Int`/`Nat` algebraic core and four nonvacuous witnesses; continuous-time stochastic calculus, non-quasi-left-continuous processes, vanishing jump sizes, and `d > 1` remain open.
  - **Page:** [Problem 200](https://sebthedoc.github.io/the-price-of-being-right/solved/karatzas-kardaras-2007-instant-arbitrage-jumps.html)

- **Problem 201 (Part):** *Free one-sided limit order book Brownian limit conjecture in Lakner, Reed, and Simatos (2017)* (*Stochastic Systems* 7(2), 342-373, `arXiv:1312.2340v3`, Section 6, pp. 48-49, `10.1287/stsy.2017.0005`).
  - **Lean vs. paper/numerical split:** `proofs/open-problems-solved/lakner-reed-simatos-2017-free-lob-brownian-limit/Main.lean` (855 lines, pure Lean 4.36, zero Mathlib, standard axioms only) formalizes the discrete/combinatorial core for empty-book conventions with `conv s <= s.pastInf` (`pinnedInf`, `drop1Inf`), counterexamples showing `lastPrice` and `reset0` fall outside that bound, convention-independent Skorokhod mass coupling, `2^n`-scaled expectation identities, and the abstract Portmanteau contradiction lemma. The continuous-time Poissonization, Donsker, Levy, Skorokhod `J_1`/vague-topology, and Gaussian Portmanteau bridge remains on paper, and the other five empty-book conventions are numerical only.
  - **Page:** [Problem 201](https://sebthedoc.github.io/the-price-of-being-right/solved/lakner-reed-simatos-2017-free-lob-brownian-limit.html)

## Open questions synced

Updated `T2-05` (BBG 2023), `T2-07` (LRS 2017), and `T2-15` (Karatzas and Kardaras 2007) in `OPEN_QUESTIONS.md` and `docs/open-questions.html`.

## Counts

- Published open problems solved: **188** (**145** in full, **43** in part), plus **2** answered earlier by others and excluded from the count (`190` entries in total).

All proofs were found, written, and checked by AI systems; no independent human referee has examined them.
