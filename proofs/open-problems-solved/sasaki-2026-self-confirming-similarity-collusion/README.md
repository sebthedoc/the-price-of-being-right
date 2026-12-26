# Problem 207 (Part): So Sasaki (2026), Self-Confirming Similarity Equilibrium Witnesses in 3x3 and 4x4 Supermodular Prisoner's Dilemmas

**Paper:** So Sasaki, *Self-Confirming Similarity: Identification and Excess Cooperation Among AI Agents*, `arXiv:2612.38196v1 [cs.GT]` (23 Dec 2026), pp. 58-59.

**Status:** Part only (gate-verified Round-2 file `Main_r2.lean`, commit `881ead806`: exact zero-noise `tau = 0`, private-seed `a_0 = b_0 = c_0 = 0`, pure-group self-confirming similarity equilibrium witnesses in `3x3` and `4x4` strictly dominated supermodular Prisoner's Dilemmas with continuous simplex strict global-maximiser certificates over all of `Delta_3` and `Delta_4`; positive noise `tau > 0`, finite-`T` overlap bounds, shared seeds, general `M >= 3` excess-cooperation bounds, learning foundation, and history-dependent play remain open).

## What Lean checks (`Main.lean`)

`Main.lean` (555 lines, 24,767 bytes, copied from gate-verified Round-2 `Main_r2.lean` commit `881ead806`, compiled on Lean 4.36.0 + Mathlib with exit 0, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms; all 39/39 theorems depend strictly on `[propext, Classical.choice, Quot.sound]` or subsets thereof) proves:

- **Section 1 (`2x2` symmetric games with `kappa > 0`):** sharp integer equivalence `two_group_scse_iff_P_le_T`, strict gap `local_threshold_lt_global`, and exact witnesses `witness_pd_kappa_pos`, `witness_stag_hunt_t_gt_p` (`stag_hunt_has_two_group_scse`), and `witness_coord_t_lt_p` (`coord_no_two_group_scse`).
- **Section 2 (`U3`, `3x3` strictly dominated supermodular PD):** strict dominance `0 > 1 > 2`, strictly increasing mutual payoffs `0 < 7 < 14`, strictly positive elementary `2x2` minors (`U3_strictly_supermodular`), exact data consistency (`U3_data_consistency_real`), and continuous `Delta_3` strict global-maximiser certificates for all three groups (`U3_group0_strict_global_max_simplex`, `U3_group1_strict_global_max_simplex`, `U3_group2_strict_global_max_simplex`), despite `det(B) = -1 < 0` (`U3_det_B_neg`).
- **Section 3 (`Uindef`):** `3x3` strictly supermodular indefinite saddle (`Uindef_supermodular`, `Uindef_indefinite_saddle`).
- **Section 4 (`Uprice`):** `3`-price differentiated Bertrand pricing game with pure-deviation high-price monoculture threshold `c >= 5/6` (`Uprice_monoculture_high_iff`, `Uprice_monoculture_tight_at_5_6`), strictly tighter than the `{2, 4}` subgame threshold `c >= 1/2`.
- **Section 5 (`U4`, pure-integer `4x4` strictly dominated supermodular PD and stepping-stone witness):** `U4 = [[100,120,130,140],[90,114,126,138],[83,109,122,135],[75,103,117,131]]`, strict dominance `0 > 1 > 2 > 3`, mutual payoffs `100 < 114 < 122 < 131`, strictly positive elementary `2x2` minors (`U4_strictly_supermodular`), exact data consistency (`U4_data_consistency_real`), stepping-stone theorem `U4_stepping_stone_beats_2action_threshold` showing `w_3 = max_g c_g = 2/5 < 25/56 = alpha_{03}` (strict gap `13/280`, average coupling `129/400 < 25/56`), and complete continuous `Delta_4` strict global-maximiser certificates for all four groups (`U4_group0_strict_global_max_simplex` through `U4_group3_strict_global_max_simplex`).

Note: in `U4`, the full-cooperator share `w_3` and every group's coupling `c_g` sit strictly below the `{0, 3}` PD subgame threshold `alpha_{03} = 25/56`, while intermediate groups `1` and `2` lift the normalized average action level `(a_bar - a_0)/(a_3 - a_0) = 0.7625 > 25/56`. Independent exact-rational Python (`fractions.Fraction`) audit confirmed all 9 `2x2` minors of `U3`, all 36 `2x2` minors of `U4`, all simplex constraints, and all quadratic decompositions.

## What remains open

- Zero noise (`tau = 0`) and private seeds (`a_0 = b_0 = c_0 = 0`) only; positive noise (`tau > 0`), finite-`T` sample-overlap bounds, and shared seeds are not formalized.
- Explicit `M in {3, 4}` witnesses only, not a general `M >= 3` excess-cooperation bound or logit-response curve characterization.
- Learning foundation and history-dependent play within a match remain open (Sasaki 2026, pp. 58-59).
- In `Main.lean`, `U3_data_consistency_real` and `U4_data_consistency_real` omit explicit conjuncts for `0 <= c_g <= 1`, `s_g >= 0`, `sum s_g = 1`, and `sum w = 1` (trivially satisfied by the rational literals and verified in Python); `two_group_scse_iff_P_le_T` encodes the pure-integer linear inequalities without `kappa > 0`; and `Uprice_monoculture_high_iff` checks pure deviations only.
- Note: header comment inside `Main.lean` mentions Lean `4.37.1` (from M5); the M4 gate audit verified clean compilation on Lean `4.36.0` + Mathlib.
