# De Meyer and Fournier (2017), Q1: CMMV dynamics for all equilibria

Standalone Lean 4.36 formalization (`import Mathlib`) answering **Q1** of the two open questions in Bernard De Meyer and Gaëtan Fournier, *"Price dynamics on a risk-averse market with asymmetric information"*, `arXiv:1701.03341v1` (Section 10, PDF p. 33).

- **Status:** Part (Q1 of Q1-Q2). Q1 is answered **YES** in Lean 4.36. Q2 (*"more general price based mechanism"*) is not formally defined in the paper and remains open.
- **File:** `Q1Complete.lean` (7487 lines, 0 errors, zero `sorry`, `admit`, `native_decide`, or custom axioms).
- **Axioms:** All 15 `#print axioms` checks report strictly `[propext, Classical.choice, Quot.sound]`.

## Key theorems checked in Lean

1. `DeMeyerFournierQ1.fixedOrderInt_implies_onPathInt`
2. `DeMeyerFournierQ1.integrable_totalGain`
3. `DeMeyerFournierQ1.integrable_H_totalGain`
4. `DeMeyerFournierQ1.step1_g2_le_pureJ`
5. `DeMeyerFournierQ1.hmarg_eq`
6. `DeMeyerFournierQ1.step123_totalGain_eq_pureM_ae`
7. `DeMeyerFournierQ1.step5_order_pos_prob` (proves strictly positive order probabilities without assuming `hpos`)
8. `DeMeyerFournierQ1.step6_prices_eq_avgPure_ae`
9. `DeMeyerFournierQ1.step7_cond_foc`
10. `DeMeyerFournierQ1.exists_reduced_strat_matching_law`
11. `DeMeyerFournierQ1.reduced_eq_of_abcd`
12. `DeMeyerFournierQ1.finiteNEquivalence`
13. `DeMeyerFournierQ1.emmPriceLaw_eq_reducedUniform`
14. `DeMeyerFournierQ1.q1LimitTheorem`
15. `DeMeyerFournierQ1.nonvacuous_n1`

## Disclosed modeling assumptions

- **A2 typo fix:** The printed text requires both strict positivity and `H'(x) > epsilon > 0` for all real `x`, which cannot both hold. `AssumptionA2` uses `StrictMono H`, matching the paper's intended convex increasing function.
- **Admissibility (`FixedOrderInt`):** Player 2's price has a finite mean in every round against every fixed order sequence, proved to imply `OnPathInt` and integrability of `totalGain` and `H ∘ totalGain`.
- **Non-circular limit hypothesis (`Theorems35And39Hyp`):** The continuous-time CMMV limit theorems (Theorems 35 and 39 of De Meyer and Fournier 2017) are assumed strictly for reduced equilibria, never for general Nash equilibria. The finite-`n` equivalence, positive order probabilities, and the reduction of the limit theorem to `Theorems35And39Hyp` are proved unconditionally in Lean.
