# Problem 213 (Part): Rafael Frongillo (2025), minimax duality in game-theoretic probability

- **Paper:** Rafael Frongillo, *Minimax Duality in Game-Theoretic Probability*, `arXiv:2512.21026v1` [math.PR] (24 December 2025), Section 6.2 (items 1 and 3).
- **Status:** Part (cleared both independent gates in `wave219-gates/`: `STATEMENT_CHECK = PARTIAL | part`, `SECOND_SEARCH = YES`).
- **Edition:** `v53.77` (26 December 2026).

## Main file

- [`Main.lean`](Main.lean) (from `FrongilloFull.lean`, commit `ab1c1f32e`, 699 lines, 32,426 bytes, Lean 4.36 + Mathlib, exit 0, 0 errors, 0 warnings, 0 `sorry`, 34/34 declarations strictly `[propext, Classical.choice, Quot.sound]`):
  Formalizes the discrete, finite-horizon, and real-valued algebraic core of partial results and counterexamples for Section 6.2 (items 1 and 3):
  - Full-support 2-point atom laws on `[-1, 1]` and `R`: `lemma_A1_1_full_support_Icc`, `lemma_A1_2_full_support_real` (fixing a typo in `PROOF_NEW.md` for `0 < |y_0| < 1`, where the sharp lower bound is `min(1/2, 1/(1 + y_0^2))` rather than `1/(1 + y_0^2)`).
  - Nonvacuous finite-horizon, finite-alphabet (`Fin T -> Fin m`) kernel-pasting strengthening theorem: `theorem_B1_full_support_strengthening`, `theorem_B1_sup_le`.
  - Multi-step collapse of unbounded linear gambles on `R`: `prop_A2_supermartingale_constant`.
  - Algebraic core of Propositions B2, B3, and B4 (finite-discrete mean-0 expectation bounds `prop_B4_expected_le_one`, superhedging lower bounds, and pathwise linear-tilt dominators `prop_B4_full_pathwise_dominator`), plus finite-horizon structural lemmas `weak_duality_finite` and `domination_ge_envelope`.

## Honest caveats

- Does not formalize the measure-theoretic Polish-space layer (Borel measures, Lebesgue/atomless measures, Ionescu-Tulcea extension), one-step minimax duality (Theorem 4.15), or infinite-horizon (`T = infinity`) game-theoretic probability.
- Does not solve either printed open problem in Section 6.2 (items 1 and 3) in full generality.
