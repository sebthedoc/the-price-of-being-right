# Problem 207 (Part): So Sasaki (2026), Self-Confirming Similarity Equilibrium Witnesses in 3x3, 4x4, 5x5, and 6x6 Supermodular Prisoner's Dilemmas

**Paper:** So Sasaki, *Self-Confirming Similarity: Identification and Excess Cooperation Among AI Agents*, `arXiv:2612.38196v1 [cs.GT]` (23 Dec 2026), pp. 58-59.

**Status:** Part only (upgraded to gate-verified Round-3 file `Main_r3.lean`, commit `f1bb0214e`: exact zero-noise `tau = 0`, private-seed `a_0 = b_0 = c_0 = 0`, pure-group self-confirming similarity equilibrium witnesses in `3x3`, `4x4`, `5x5`, and `6x6` strictly dominated supermodular Prisoner's Dilemmas with complete continuous-simplex strict global-maximiser certificates over all of `Delta_3`, `Delta_4`, `Delta_5`, and `Delta_6`, plus the general real lower bound `bilinear_alpha_gt_one_minus_ratio`; positive noise `tau > 0`, finite-`T` overlap bounds, shared seeds, general `M >= 3` excess-cooperation bounds, learning foundation, and history-dependent play remain open).

## What Lean checks (`Main.lean`)

`Main.lean` (1,576 lines, 82,384 bytes, copied from gate-verified Round-3 `Main_r3.lean` commit `f1bb0214e`, compiled on Lean 4.36.0 + Mathlib with exit 0, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms; all 39/39 Round-2 theorems and all 48/48 new Round-3 theorems in Sections 6-9 depend strictly on `[propext, Classical.choice, Quot.sound]` or subsets thereof) proves:

- **Section 1 (`2x2` symmetric games with `kappa > 0`):** sharp integer equivalence `two_group_scse_iff_P_le_T`, strict gap `local_threshold_lt_global`, and exact witnesses `witness_pd_kappa_pos`, `witness_stag_hunt_t_gt_p` (`stag_hunt_has_two_group_scse`), and `witness_coord_t_lt_p` (`coord_no_two_group_scse`).
- **Section 2 (`U3`, `3x3` strictly dominated supermodular PD):** strict dominance `0 > 1 > 2`, strictly increasing mutual payoffs `0 < 7 < 14`, strictly positive elementary `2x2` minors (`U3_strictly_supermodular`), exact data consistency (`U3_data_consistency_real`), and continuous `Delta_3` strict global-maximiser certificates for all three groups (`U3_group0_strict_global_max_simplex` through `U3_group2_strict_global_max_simplex`), despite `det(B) = -1 < 0` (`U3_det_B_neg`).
- **Section 3 (`Uindef`):** `3x3` strictly supermodular indefinite saddle (`Uindef_supermodular`, `Uindef_indefinite_saddle`).
- **Section 4 (`Uprice`):** `3`-price differentiated Bertrand pricing game with pure-deviation high-price monoculture threshold `c >= 5/6` (`Uprice_monoculture_high_iff`, `Uprice_monoculture_tight_at_5_6`), strictly tighter than the `{2, 4}` subgame threshold `c >= 1/2`.
- **Section 5 (`U4`, pure-integer `4x4` strictly dominated supermodular PD and stepping-stone witness):** `w_3 = max_g c_g = 2/5 < 25/56 = alpha_{03}` (strict gap `13/280`, average coupling `129/400 < 25/56`), normalized average action `0.7625 > 25/56`, and complete continuous `Delta_4` strict global-maximiser certificates for all four groups.
- **Section 6 (new, Round 3):** general real lower bound `bilinear_alpha_gt_one_minus_ratio` (`alpha_{0,L} > 1 - a_0 / a_L`).
- **Section 7 (new, Round 3, `U5`, `5x5`):** strict dominance, increasing mutual payoffs, strictly positive elementary `2x2` minors, exact data consistency, `{0, 4}` PD threshold `alpha_{0,4} = 11/23`, `max_g c_g = 5/16` (gap `61/368 ~ 0.1658`, average coupling `225/896`), and complete continuous `Delta_5` strict global-maximiser certificates for all five groups.
- **Section 8 (new, Round 3, `U5big`, `5x5`):** `alpha_{0,4} = 539185/609489`, `max_g c_g = 43/167` (gap `63835868/101784663 ~ 0.6272 > 1/2`, average coupling `6894/27889`), and complete continuous `Delta_5` strict global-maximiser certificates for all five groups.
- **Section 9 (new, Round 3, `U6big`, `6x6`):** `alpha_{0,5} = 1460/1661`, `max_g c_g = 44/211` (gap `234976/350471 ~ 0.6705 > 2/3`, average coupling `8830/44521`), and complete continuous `Delta_6` strict global-maximiser certificates for all six groups.

## Exact-rational Python audit (outside Lean)

Separately from `Main.lean`, the Round-3 exact-rational Python sweep (`sasaki_r3.py` / `results_r3.json`) reports `95,313` `5x5`/`6x6` SCSEs. The `N = 10` bilinear witness (`a = [160, 1440, 1441, ..., 1448]`, raw weights `[1, 100, 101, ..., 108]`, sum `937`, `c = [0, w_1, ..., w_9]`) was independently reconstructed and verified in Python (`fractions.Fraction`): all `2x2` minors `> 0`, exact data consistency, all homogeneous quadratic coefficients `> 0` on `Delta_10` for all 10 groups, `alpha_{0,9} = 122622823/136525585 ~ 0.898167`, `max_g c_g = 108/937 ~ 0.115261`, and `gap = 106886683/136525585 ~ 0.782906`. Note on mechanism: at `N = 10`, the normalized population mean action is `0.995880` (`936/937` of agents play in `[1440..1448]`, spread across 9 closely spaced labels so each individual share `w_g` and coupling `c_g <= w_g` stays near `1/9` while the aggregate mean keeps payoffs near full cooperation).

## What remains open

- Zero noise (`tau = 0`) and private seeds (`a_0 = b_0 = c_0 = 0`) only; positive noise (`tau > 0`), finite-`T` sample-overlap bounds, and shared seeds are not formalized.
- Explicit `M in {3, 4, 5, 6}` Lean witnesses (plus `N = 10` Python witness) and `bilinear_alpha_gt_one_minus_ratio`, not a general `M >= 3` excess-cooperation bound or logit-response curve characterization.
- Learning foundation and history-dependent play within a match remain open (Sasaki 2026, pp. 58-59).
- Header comment inside `Main.lean` mentions Lean `4.37.1` (from a second machine); the independent check verified clean compilation on Lean `4.36.0` + Mathlib.
