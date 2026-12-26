# Problem 208 (Part): Halpern, Kehne and Tucker-Foltz (2022), Conjecture 3.2 (unrestricted `k x 1` and `2 x 2`)

- **Paper:** D. Halpern, G. Kehne and J. Tucker-Foltz (2022), *Can Buyers Reveal for a Better Deal?*, `arXiv:2106.13882v2` (IJCAI 2022, DOI `10.24963/ijcai.2022/45`), Section 3.2, Conjecture 3.2 (p. 8).
- **Status:** Part (cleared both independent gates: `SECOND_SEARCH = YES`, `Main.lean` `STATEMENT_CHECK = YES | part`, `FullK2.lean` `STATEMENT_CHECK = PARTIAL | part`).
- **Edition:** `v53.76` (26 December 2026).

## Files

- [`Main.lean`](Main.lean) (from `FullK1.lean`, commit `8d8d72415`, 525 lines, 23,368 bytes, Lean 4.36 + Mathlib, 0 errors, 0 warnings, 0 `sorry`, 14/14 main declarations strictly `[propext, Classical.choice, Quot.sound]`):
  Proves the complete **unrestricted one-sided (`k x 1`) theorem** under the Myerson expected-surplus integral formula: for every `m >= 1` and every finite interval partition `P_A` of `[0, 1]` into `m` cells (no halving-dominated restriction, degenerate zero-width cells allowed) paired with `P_B = {[0, 1]}`,
  `U(P_A, {[0, 1]}) <= 29/168 - 1/(168 * 8^(m-1)) < 29/168`,
  with equality if and only if `P_A` is the dyadic Zeno partition `x_i = 2^(-(m-i))`. In particular, the 3-cell dyadic partition attains `265/1536 = 11/64 + 1/1536 > 11/64`.
- [`FullK2.lean`](FullK2.lean) (companion, commit `b67c125e6`, 1,227 lines, 55,777 bytes, Lean 4.36 + Mathlib, 0 errors, 0 warnings, 0 `sorry`, 14/14 main declarations strictly `[propext, Classical.choice, Quot.sound]`):
  Completely and unconditionally proves the **unrestricted `2 x 2` theorem** (`u22_le` and `u22_eq_iff`): `U({[0, x], [x, 1]}, {[0, y], [y, 1]}) <= 11/64` for all `x, y in [0, 1]`, with equality iff `(x, y)` is one of `(1/2, 0), (1/2, 1), (0, 1/2), (1, 1/2)`.

## Honest caveats

- `Main.lean` fixes `P_B = {[0, 1]}` (one-sided `k x 1`), quantifies over finite interval partitions (not countably infinite partitions), and takes the Myerson expected-surplus integral formula as its starting definition rather than formalizing Myerson's optimal auction theorem from mechanism-design primitives.
- For the unrestricted `k x 2 < 29/168` bound, `FullK2.lean` contains only a partial formalization (split-difference identity for `y <= 1/2`, halving-case telescoping bound `delta_halving_le_phi_sub`, lower-half closing inequality `closing_k2_lo_lt`, and conditional `Partition.snoc_one_k2_lt_lo`). Lemmas 1, 2 (non-halving and `y > 1/2`), 3a (`y > 1/2`), and 3b lack proofs in Lean and are supported only by finite exact-rational checks. The file header comment in `FullK2.lean` mentions three theorem names (`delta_le_phi_sub`, `closing_lo_lt`, `k2_welfare_le_of_last_le_half`) that do not match the actual unconditional declarations in that file, and the full two-sided `k x l` theorem remains open.
