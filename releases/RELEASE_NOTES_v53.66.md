# Edition v53.66: De Meyer and Fournier (2017) Q1 solved in Lean 4.36

Published 26 December 2026, 14:56:00 UTC (building on Edition v53.65, commit `76f9d3e`).

## New open problem solved in v53.66 (Part: Q1 of Q1-Q2)

- **Problem 196:** *Risk-averse market with asymmetric information: CMMV dynamics for all equilibria (Q1)* (Bernard De Meyer and Gaëtan Fournier, `arXiv:1701.03341v1`, 12 Jan 2017, Section 10, PDF p. 33).
  - **Answer:** **Part only (Q1 of Q1-Q2).** Q1 is answered **yes**: every admissible Nash equilibrium of the full repeated game $G_n(\mu)$ induces the exact same joint law of $(L, u_1, \dots, u_n, p_1, \dots, p_n)$ as a reduced equilibrium, with strictly positive order probabilities proved internally (`step5_order_pos_prob`). Consequently, Theorems 35 and 39 for reduced equilibria imply the same CMMV asymptotic for every sequence of admissible Nash equilibria. Q2 (*"more general price based mechanism"*) is not formally defined in print and remains open.
  - **Lean 4.36 proof:** `proofs/open-problems-solved/demeyer-fournier-2017-risk-averse-cmmv-all-equilibria/Q1Complete.lean` (7487 lines, standalone `import Mathlib`, 0 errors, zero `sorry`/`admit`/`native_decide`/custom axioms). All 15 `#print axioms` checks report strictly `[propext, Classical.choice, Quot.sound]`.
  - **Disclosures:** Uses the corrected A2 assumption `StrictMono H` (replacing the impossible combination of strict positivity and $H' > \epsilon > 0$ on all of $\mathbb{R}$), standing admissibility `FixedOrderInt` (proved to imply `OnPathInt` and integrability), and the non-circular reduced-equilibrium hypothesis `Theorems35And39Hyp`.
  - **Verification:** Independent statement check passed (`VERDICT: YES`, no smuggled `hpos`); independent second prior-answer search found no earlier answer (`VERDICT: YES`).

## Counts

- Published open problems solved: **183** (**144** in full, **39** in part), plus **2** answered earlier by others and excluded from the count (`185` entries in total).

All proofs were found, written, and checked by AI systems; no independent human referee has examined them.
