# Problem 201 (Part): Lakner, Reed, and Simatos (2017) — Free One-Sided LOB Brownian Limit Conjecture

**Paper:** Peter Lakner, Josh Reed, and Florian Simatos, *Scaling limit of a limit order book model via the regenerative characterization of Levy trees*, *Stochastic Systems* 7(2), 342-373 (2017), `arXiv:1312.2340v3`, Section 6 (pp. 48-49), `10.1287/stsy.2017.0005`.

**Status:** Part only (partial formalization of the discrete/combinatorial core; continuous-time analytic bridge remains on paper and other empty-book conventions are numerical).

## Further results, on paper

The paper does not say where the price is put when the book is empty, and the answer depends on that rule. For every step law of the paper's Theorem 2.1 and every rule under which the empty-book price drifts at a steady rate c per refill, the price converges to alpha (E J (B - m) + c m), where B is a standard Brownian motion, m its running minimum and alpha the square root of twice the arrival rate, and the book keeps constant density. The limit is a Brownian motion only when c equals the mean step E J, and then the conjecture holds in full. If the empty-book price is the past infimum of the price, or stays at the last removed order, this happens only for special step laws; if the price returns to a fixed level, for none. These limit theorems are proved on paper and are not checked in Lean. Statements and proofs: [PROOF-GENERAL.md](PROOF-GENERAL.md).

## What Lean checks (`Main.lean`, upgraded in v53.73)

`Main.lean` (upgraded to `Main_r2.lean`, commit `984a19509`, 1,516 lines, ~59 KB, pure Lean 4.37.1, zero Mathlib, exit 0, zero errors/warnings, zero `sorry`/`admit`/`native_decide`/custom axioms; all checked theorems depend strictly on `[propext, Classical.choice, Quot.sound]`) formalizes the discrete/combinatorial core:

- Parameterized discrete order-book dynamics (`step`, `run`, `ValidBook`) tracking `rNonempty`, `absorbed`, and `maxNegEmpty`.
- Deterministic support bound `run_support_bound` and pathwise empty-book lower bound `run_empty_lower_bound` (`rEmpty <= -pastInf`), instantiated for `pinnedInf` (matching the paper's p. 49 collapse remark) and `drop1Inf`, plus `pinnedInf_exact_identity` (`absorbed = 0 ∧ -pastInf = rEmpty + rNonempty`).
- Round-2 structural bounds for the upper-side convention family (`pinnedInf`, `lastPrice`, `reset0`, `bounce1Inf`): `universal_rEmpty_upper_bound`, `rNonempty_le_neg_pastInf_all`, `upper_structural_bounds`, `lastPrice_structural_bounds`, `reset0_maxNegEmpty_le_neg_pastInf`, `reset0_structural_bounds`.
- Parametric unbounded-gap counterexample families (`reset0_unbounded_gap`, `lastPrice_unbounded_gap_general`, `lastPrice_unbounded_gap_two_point`), upgrading Round-1 single traces (`witness_lastPrice_not_covered`, `witness_reset0_not_covered`) to infinite families; `lastPrice_unbounded_gap_two_point` achieves `rEmpty - (-pastInf) = k` for every `k : Nat` using only jumps in `{1, -jStar}`.
- Convention-independent pathwise Skorokhod coupling (`run_coupled_all_conventions`, `skorokhod_mass_identity`, `skorokhod_regulator_identity`), standalone `2^n`-scaled finite-horizon expectation identities (`expAArr_eq_expARem`, `expM_eq_m_plus_expARem`, `expREmpty_eq_eJneg_mul_expAArr`), abstract `portmanteau_contradiction`, `two_point_gap_iff`, and eight concrete nonvacuous witnesses.

## What remains on paper or numerical

Numerical evidence was expanded in Round 2 to 67,200 paths (4 suites x 7 conventions x 2,400 paths, `dist_A` at `N = 160k, 200k`, `dist_B` and `dist_C` at `N = 160k`), confirming the exact accounting identity `R_empty_n + R_nonempty_n - empty_absorbed_n - R_n = 0.00000` (within `±0.00001` rounding) on all 5 upper-side conventions at `dist_A`, `N = 200k`. The continuous-time Poissonization, Donsker's invariance principle, Levy's identity, drift-pinning argument, Skorokhod `J_1`/vague-topology extraction of marginals, Doob/Chebyshev/Slutsky estimates, and the Gaussian Portmanteau step remain on paper only.
