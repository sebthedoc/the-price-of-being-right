# Problem 201 (Part): Lakner, Reed, and Simatos (2017) — Free One-Sided LOB Brownian Limit Conjecture

**Paper:** Peter Lakner, Josh Reed, and Florian Simatos, *Scaling limit of a limit order book model via the regenerative characterization of Levy trees*, *Stochastic Systems* 7(2), 342-373 (2017), `arXiv:1312.2340v3`, Section 6 (pp. 48-49), `10.1287/stsy.2017.0005`.

**Status:** Part only (partial formalization of the discrete/combinatorial core; continuous-time analytic bridge remains on paper and other empty-book conventions are numerical).

## What Lean checks (`Main.lean`)

`Main.lean` (855 lines, pure Lean 4.36, zero Mathlib, exit 0, zero errors/warnings, zero `sorry`/`admit`/`native_decide`/custom axioms; standard axioms only) formalizes the discrete/combinatorial core for every empty-book convention `conv : BookState -> Int` satisfying `∀ s, conv s <= s.pastInf`:

- Parameterized discrete order-book dynamics (`step`, `run`, `ValidBook`).
- Deterministic support bound `run_support_bound` and pathwise empty-book lower bound `run_empty_lower_bound` (`rEmpty <= -pastInf`), instantiated for `pinnedInf` (matching the paper's p. 49 collapse remark) and `drop1Inf`, with counterexamples `witness_lastPrice_not_covered` and `witness_reset0_not_covered`.
- Convention-independent pathwise Skorokhod coupling (`run_coupled_all_conventions`, `skorokhod_mass_identity`, `skorokhod_regulator_identity`).
- Standalone `2^n`-scaled finite-horizon expectation identities (`expAArr_eq_expARem`, `expM_eq_m_plus_expARem`, `expREmpty_eq_eJneg_mul_expAArr`).
- Abstract monotonicity lemma `portmanteau_contradiction`, `two_point_gap_iff`, and eight concrete nonvacuous witnesses.

## What remains on paper or numerical

The continuous-time Poissonization, Donsker's invariance principle, Levy's identity, drift-pinning argument, Skorokhod `J_1`/vague-topology extraction of marginals, Doob/Chebyshev/Slutsky estimates, and the Gaussian Portmanteau step remain on paper only. The other five empty-book conventions (`last_price`, `reset_0`, `drop_1_last`, `random_inf_last`, `bounce_1_inf`) are tested numerically only.
