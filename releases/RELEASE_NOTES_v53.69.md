# Edition v53.69: Lukkarinen and Pakkanen (2016) Open Question 2.14 partial negative result in Lean 4.36

Published 26 December 2026, 15:40:38 UTC (building on commit `e3a59ec`).

## New open problem solved in v53.69 (Part: partial negative answer)

- **Problem 197:** *No-short, no-borrowing finite-variation arbitrage: zero quadratic variation and finite p-variation (p > 1) do not suffice* (Jani Lukkarinen and Mikko S. Pakkanen, *Mathematics and Financial Economics* 11(3), 263-274 (2017), `arXiv:1604.07690v2`, Section 2, Open Question 2.14, PDF p. 7).
  - **Answer:** **Part only (partial negative answer, not a full characterization).** Neither zero quadratic variation nor finite p-variation for every p > 1 suffices to exclude finite-variation arbitrage without borrowing or short selling. On `[0, 1]`, an explicit deterministic, continuous, strictly positive price process `S >= 1` admits a non-negative, non-borrowing strategy of exact total variation `2` whose proper Riemann-Stieltjes wealth integral starts at `V(0) = 0` and ends at `V(1) = 1`. A full characterization for general non-deterministic, non-anticipating processes remains open.
  - **Lean 4.36 proof:** `proofs/open-problems-solved/lukkarinen-pakkanen-2016-no-short-arbitrage/Main.lean` (1,951 lines, Lean 4.36 + Mathlib, exit 0, 0 errors, 0 warnings, zero `sorry`/`admit`/`native_decide`/custom axioms). All 129/129 declarations in `LukkarinenPakkanen2016` depend strictly on `[propext, Classical.choice, Quot.sound]`.
  - **Disclosed scope limits:** `Main.lean` proves `summable_osc_sq` and `summable_osc_rpow` directly, but does not separately formalize the partition-level bound deducing zero quadratic variation and finite p-variation from those sums, nor the on-paper Gronwall sufficiency theorem for finite total variation.
  - **Verification:** Independent statement check passed (`VERDICT: YES`); independent second prior-answer search found no earlier answer (`VERDICT: YES`).
  - **Open questions sync:** Updated item `T2-16` in `OPEN_QUESTIONS.md` and `docs/open-questions.html` to link to [Problem 197 (Part)](https://sebthedoc.github.io/the-price-of-being-right/solved/lukkarinen-pakkanen-2016-no-short-arbitrage.html).

## Counts

- Published open problems solved: **184** (**144** in full, **40** in part), plus **2** answered earlier by others and excluded from the count (`186` entries in total).

All proofs were found, written, and checked by AI systems; no independent human referee has examined them.
