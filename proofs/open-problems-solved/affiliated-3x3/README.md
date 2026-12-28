# Problem 209 (withdrawn): Anderson and Holmberg (2023/2024), affiliated-signals `UP_HRB` auction uniqueness beyond `2 x 2`

- **Paper:** E. J. Anderson and P. Holmberg (2023/2024), *Multi-unit auctions with uncertain supply and single-unit demand*, EPRG Working Paper 2310 / CWPE 2339 / IFN WP 1460, DOI `10.17863/CAM.105498`, Section 2.4, p. 10.
- **Status:** Withdrawn on 28 December 2026, not counted. Not an answer to the authors' question (corrected 28 December 2026). Anderson and Holmberg's model has signals in an interval with densities and a value strictly increasing in the own signal. The Lean theorems below have finitely many signals, and the continuum of equilibria also needs a value that is only weakly increasing. They are results about a related finite-signal model. Symmetric regular equilibrium in the authors' model is already unique when supply is independent of the signals (their Lemma 8).
- **Edition:** `v53.76` (26 December 2026).

## File

- [`Main.lean`](Main.lean) (from `Aff3x3.lean`, commit `a4ca8b12d`, 833 lines, 41,003 bytes, Lean 4.36 + Mathlib, 0 errors, 0 warnings, 0 `sorry`, 17/17 lemmas and theorems strictly `[propext, Classical.choice, Quot.sound]`).

## Results in the finite-signal model

1. **`n = 2`, arbitrary finite `m >= 1` signals (instantiated to `m = 3`):** For any symmetric positive weak-`TP_2` prior (strict `TP_2` verified for `exPrior3x3`), strictly increasing common-value matrix `v`, and `r = P(Q=1) in (0, 1]`, `b*(s) = v(s, s)` is the unique symmetric pure-strategy BNE (`sym_pure_bne_unique_2xm`, `sym_pure_bne_exists_2xm`, `sym_pure_bne_unique_2x3`), while asymmetric tie-free pure BNEs still exist (`ex_2x3_two_distinct_bnes`: `((1, 5, 9), (1, 5, 9))` and `((1, 6, 8), (2, 4, 9))`).
2. **`n = 3`, `m = 2`, stochastic supply `Q in {1, 2}`:** Under a strictly affiliated de Finetti prior (`exPrior3b2s_strictly_affiliated`), `r = P(Q=1) = 1/4`, and common values `v = (1, 1, 3, 5)` (`exVal3b2s`), every `b = (1, b_1)` with `b_1 in [361/77, 491/103]` is an exact symmetric pure-strategy BNE (`ex_n3_m2_sym_bne_continuum`, explicit pair `(1, 47/10) != (1, 19/4)`).
3. **Sharp non-existence threshold at `r = 1/2`:** For strictly increasing common values, no strictly increasing (`b_0 < b_1`) symmetric pure-strategy BNE exists whenever `r > 1/2` or `r < 1/2` (`n3_m2_no_inc_sym_bne_of_r_gt_half`, `n3_m2_no_inc_sym_bne_of_r_lt_half`).

## Honest caveats

- **Crucial weakly increasing valuation caveat:** In `ex_n3_m2_sym_bne_continuum`, `exVal3b2s` (`v = (1, 1, 3, 5)`) is only **weakly increasing**, not strictly increasing. The flat tie `v(0, 0, 0) = v(0, 0, 1) = 1` is essential to evade `n3_m2_no_inc_sym_bne_of_r_lt_half` at `r = 1/4 < 1/2`.
- Formalized over `Q` (not `R`), though the exact proofs hold verbatim over any linearly ordered field including `R`.
- Treats finite discrete signals, implicitly assumes `r = P(Q=1) > 0` in the `2 x m` theorems (does not formalize `r = 0`), and rules out only strictly increasing (not pooled or decreasing) symmetric pure BNEs in the `r != 1/2` theorems.

## What was known before

Anderson and Holmberg prove that with independent supply there is only one symmetric regular equilibrium (Lemma 8, Proposition 2). They write on p. 10 that they could not prove uniqueness for the affiliated-signals model.
