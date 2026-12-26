# Problem 208 (Part): Halpern, Kehne and Tucker-Foltz (2022), Conjecture 3.2 (unrestricted `k x 1`, `2 x 2`, and unconditional `U <= 533/2646`)

- **Paper:** D. Halpern, G. Kehne and J. Tucker-Foltz (2022), *Can Buyers Reveal for a Better Deal?*, `arXiv:2106.13882v2` (IJCAI 2022, DOI `10.24963/ijcai.2022/45`), Section 3.2, Conjecture 3.2 (p. 8).
- **Status:** Part (cleared both independent gates: `SECOND_SEARCH = YES`; `Main.lean` `STATEMENT_CHECK = YES | part`, `FullK2.lean` `STATEMENT_CHECK = PARTIAL | part`, `SharpKL.lean` `STATEMENT_CHECK = YES | part`).
- **Edition:** `v53.76` (updated in `v53.77`, 26 December 2026).

## Files

- [`Main.lean`](Main.lean) (from `FullK1.lean`, commit `8d8d72415`, 525 lines, 23,368 bytes, Lean 4.36 + Mathlib, 0 errors, 0 warnings, 0 `sorry`, 14/14 main declarations strictly `[propext, Classical.choice, Quot.sound]`):
  Proves the complete **unrestricted one-sided (`k x 1`) theorem** under the Myerson expected-surplus integral formula: for every `m >= 1` and every finite interval partition `P_A` of `[0, 1]` into `m` cells (no halving-dominated restriction, degenerate zero-width cells allowed) paired with `P_B = {[0, 1]}`,
  `U(P_A, {[0, 1]}) <= 29/168 - 1/(168 * 8^(m-1)) < 29/168`,
  with equality if and only if `P_A` is the dyadic Zeno partition `x_i = 2^(-(m-i))`. In particular, the 3-cell dyadic partition attains `265/1536 = 11/64 + 1/1536 > 11/64`.
- [`FullK2.lean`](FullK2.lean) (companion, commit `b67c125e6`, 1,227 lines, 55,777 bytes, Lean 4.36 + Mathlib, 0 errors, 0 warnings, 0 `sorry`, 14/14 main declarations strictly `[propext, Classical.choice, Quot.sound]`):
  Completely and unconditionally proves the **unrestricted `2 x 2` theorem** (`u22_le` and `u22_eq_iff`): `U({[0, x], [x, 1]}, {[0, y], [y, 1]}) <= 11/64` for all `x, y in [0, 1]`, with equality iff `(x, y)` is one of `(1/2, 0), (1/2, 1), (0, 1/2), (1, 1/2)`.
- [`SharpKL.lean`](SharpKL.lean) (companion, added in `v53.77`, commit `4faba7aeb`, 1,107 lines, 55,749 bytes, Lean 4.36 + Mathlib, `STATEMENT_CHECK = YES | part`, 0 errors, 0 warnings, 0 `sorry`, 27/27 declarations strictly `[propext, Classical.choice, Quot.sound]`):
  Establishes the exact hazard-CDF integral representation `U_A(P, Q) = (1/4) int_0^1 h_P(u) F_Q(u) du` and three universal pointwise bounds (`h_P(u) <= 2(1 - F_P(u))` and `u <= F_P(u) <= (1 + u)/2`) for ALL finite interval partitions `P, Q` of `[0, 1]` (real-valued breakpoints, zero-width cells allowed, no symmetry or halving assumptions). Combining these via a `lambda = 1/2` decoupling with `welfareA_le_three_twenty_eighths` yields the unconditional bound `U(P, Q) <= 533/2646 < 3/14` (`welfareKL_le_533_over_2646`, `welfareKL_lt_three_fourteenths`), closing `136/441 ~ 30.84%` of the gap from `3/14` to `29/168`. Also proves exact symmetric closed forms `sym_u22_le_one_sixth` (`<= 1/6` on `[0, 1]`) and `sym_u33_halving_le` (`<= 1/6` in the halving region).

## Honest caveats

- Conjecture 3.2 (`U(P, Q) <= 29/168` for arbitrary two-sided finite partitions `P, Q`) remains open.
- `Main.lean` fixes `P_B = {[0, 1]}` (one-sided `k x 1`), quantifies over finite interval partitions (not countably infinite partitions), and takes the Myerson expected-surplus integral formula as its starting definition.
- For the unrestricted `k x 2 < 29/168` bound, `FullK2.lean` contains only a partial formalization (Lemmas 1, 2 non-halving and `y > 1/2`, 3a `y > 1/2`, and 3b lack proofs in Lean and are supported only by finite exact-rational checks; its header comment names three theorems that do not match actual unconditional declarations).
- In `SharpKL.lean`, the symmetric 3-cell theorem is restricted to the halving region `0 <= x <= y/2`, `y <= 1/2`.
