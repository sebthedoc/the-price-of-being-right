# Problem 205 (Part): Zachariadis and Yang (2026) — Two-Good Bundle-Recombining Double Auction (`OA.5.4`)

**Paper:** Konstantinos E. Zachariadis and Yongxin Yang, *The Value of Recombining Bundles in Double Auctions*, `arXiv:2608.06134v4 [econ.GN, cs.GT]` (updated 1 Dec 2026), Online Appendix OA.5.4, p. OA-20.

**Target:** Net ex-ante gain reading (N): `E[π_i(b_i) - π_i(v_i)] = O(η^{-2})` in the two-good bundle-recombining double auction, covering Gap (i) (deterministic market parallelogram inequality), the Hellinger-shift / Fisher-information bound, and local smoothly-weighted transport for boundary-singular densities.

**Status:** Part only (finite LP-relaxation parallelogram swap, pointwise four-gap domination, discrete `Fintype` Hellinger/TV/Le Cam inequalities, and isolated algebraic helpers proved in Lean; continuous measure theory, Fisher information, LP-IP equivalence, Step 3 same-allocation price-impact constant `C_s`, and rough interior densities remain outside Lean or open).

## What Lean checks (`Main.lean`)

`Main.lean` (929 lines, 48,676 bytes, Lean 4.36 + Mathlib, commit `52973fe8e`, exit 0, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms; all 21 checked theorems depend strictly on `[propext, Classical.choice, Quot.sound]`) proves:

- `zonotope_box_lemma`: exact Fourier-Motzkin witness in `ℝ^4`.
- `lp_parallelogram_swap`: for any finite two-good bundle-recombining market LP relaxation (`Market`, `Feas`), given feasible `x` at `(dA+1, dB)` and `y` at `(dA-1, dB+1)`, there exist feasible `x'` at `(dA, dB)` and `y'` at `(dA, dB+1)` with identical total surplus.
- `C_plus_le_gap_A_eB`, `C_minus_le_gap_A_meB`, `gap_AB_decomp`, `gap_AB_le_four_single_gaps`, `min_one_pos_sq_le`, and `min_one_four_sum_sq_le`: pointwise four-gap domination and truncated-square bounds.
- `two_seller_exact` and `two_seller_card_le_one`: isolated algebraic helpers for Gap (i).
- `hellingerSq_nonneg`, `tvDist_nonneg`, `hellingerSq_eq_one_sub_bhattacharyya`, `hellingerSq_le_tvDist`, `tvDist_sq_le_hellinger_sharp`, `tvDist_le_sqrt_two_hellinger`, `prod_one_sub_ge`, and `expectation_shift_le_hellinger`: discrete finite-sum (`[Fintype α]`) Hellinger, TV, Le Cam, and `L^2` expectation-shift inequalities.
- `shift_bound_from_fisher`, `local_transport_fisher_pointwise`, and `step123_net_gain_aggregation`: scalar arithmetic wrappers combining abstract real-number hypotheses for the Fisher-information shift, local transport, and Step 1-3 aggregation.

Independent gate audit verified concrete nonvacuous witnesses for `zonotope_box_lemma`, `lp_parallelogram_swap` (2-buyer, 1-seller `Market (Fin 3)`), and `expectation_shift_le_hellinger` (`Fin 2`).

## What remains on paper, numerical, or open

- `Main.lean` does not formalize continuous probability/measure theory, Fisher information, diffeomorphism pushforwards, LP-IP equivalence (unimodularity), optimal value attainment `W(d)`, or the double-auction mechanism itself.
- On paper, the probabilistic Gap (i) second-moment bound cites an external companion note (`PROOF_COMP.md`) not re-derived in `PROOF_FINAL.md`.
- The Step 3 two-good same-allocation price-impact bound (with explicit constant `C_s`, reconciling the `√N` factor in the product shift lemma and boundary vanishing of `φ` in local transport) remains an open analytic gap.
- Rough interior densities with `I_f^{loc} = ∞` (cusp `0.05 + |x-0.5|^{0.2}` and Weierstrass `α = 0.4`) are verified only empirically in 1D `k`-DA simulations (`O(η^{-2})` scaling across `η ∈ {16, 32, 64, 128}`) and remain open analytically.
