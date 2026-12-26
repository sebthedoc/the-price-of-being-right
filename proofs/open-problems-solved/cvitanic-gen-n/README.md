# Problem 204 (Part): Cvitanić, Prelec, Radas, and Šikić (2026) — General-`N` Smooth Truth Serum with Strict `N`-Way Matching Bonus

**Paper:** Jakša Cvitanić, Dražen Prelec, Sonja Radas, and Hrvoje Šikić, *Smooth Truth Serum Mechanisms: Two-Player Characterization, Equilibrium Non-Domination, and Information Sensitivity*, `arXiv:2611.38434v1 [econ.TH]` (28 Nov 2026), Section 7, p. 18 (also mirrored on SSRN as `10.2139/ssrn.7762418`).

**Printed open problem:** "Characterizing `C^1` IC mechanisms in the `m x n` case with `n > 2` is an open problem."

**Status:** Part only (explicit existence/construction for binary types `m = 2` and all `n = N + 1 >= 3` players; full `iff` characterization and `m >= 3` remain open).

## What Lean checks (`Main.lean`)

`Main.lean` (760 lines, 35,496 bytes, Lean 4.36 + Mathlib, commit `02eaa8195`, exit 0, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms; all 25 theorems depend strictly on `[propext, Classical.choice, Quot.sound]`) proves for binary types (`m = 2`) and all `N >= 2` (`n = N + 1 >= 3` players):

- `CvitanicGenN.master_identity_gen_N` and `master_identity_lower_bound`: exact algebraic identity and lower bound governing the `N`-way bonus threshold `y > (N-1)/N`.
- `CvitanicGenN.phi_nonneg`, `phi_eq_zero_of_le`, `phi_pos_of_gt`, `phi_le_inv_sq`, `phi_lt_exact_ratio`, and `phi_contDiff_one`: properties and `C^1` smoothness (`ContDiff ℝ 1 (phi N)`) of the matching bonus kernel `phi_N`.
- `CvitanicGenN.avgBrier_regret`, `expected_penalty_true`, `expected_penalty_false`, `honest_penalty_true`, `honest_penalty_false`, `expectedPayoff_eq`, `regret_U1_same`, `regret_U1_wrong`, `regret_U0_same`, `regret_U0_wrong`, and `explicit_Nway_bonus_strict_ic`: strict incentive compatibility for all real prediction reports `z`, uniformly for every `N >= 2`.
- `CvitanicGenN.fwdDiffIter_poly_eq_zero`, `altDiff_eq_fwdDiffIter`, `altDiff_poly_lt_eq_zero`, `altDiff_penalty_true_eq`, `non_decomposable_Nway`, and `bonus_only_non_decomposable_Nway`: strictly positive `N`-th alternating difference `Δ^N K_1 = (1 + N φ_N(y))(z-x)^2 > 0` for all `z ≠ x` (and bonus-only `N φ_N(y)(z-x)^2 > 0` whenever `y > (N-1)/N` and `z ≠ x`), proving non-decomposability below order `N`.

Independent gate audit verified nonvacuity in Lean 4.36 for all `N >= 2` via a jointly exchangeable full-support 2-component Bernoulli mixture (`p_1 = 1 - 1/(4N)`, `p_2 = 1 - 1/(2N)`) with `y > (N-1)/N`, explicitly instantiated for `N = 2, 3, 4`. Exact rational equality was also checked in Python for `n = 3..12` across 14 Beta-Binomial exchangeable laws per `n`.

## What remains open

- The complete `iff` characterization of `C^1` IC mechanisms remains open (even for `m = 2, n = 3`).
- Extension to `m >= 3` types remains open.
- In `Main.lean`, the mechanism is modeled in symmetric reduced form `mech_g N j k z x y` (assuming identical reports by honest peers of the same type); `ExchangeableLaw N` omits player-1 joint symmetry (a weaker assumption, so the theorem covers a strictly larger class); `ContDiff ℝ 1` is proved for `phi N` rather than the composite mechanism; and the combinatorial reduction from `(N-1)`-peer-decomposable functions to degree-`< N` polynomials is stated in prose rather than formalized in Lean.
