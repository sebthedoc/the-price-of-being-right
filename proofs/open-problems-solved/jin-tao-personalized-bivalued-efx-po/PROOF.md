> Priority note (30 December 2026). Answered earlier by others: Davidiuk, arXiv:2601.03438 (6 January 2026), proves that allocations that are EFX and Pareto optimal exist for two types of goods with positive values and any number of agents, which contains the case proved here. Davidiuk and Ignatiev, https://github.com/VladimirDav/efx-po-personalized (29 December 2026, hours before our result), also claim the whole question, with Lean. The Lean file here is a formalisation of a special case.

# Proof Summary: Identical-Goods Personalized Bi-Valued EFX + PO (Problem 260)

This note summarizes the formalized results in [`JinTaoIdent.lean`](JinTaoIdent.lean) for the identical-goods subclass of the personalized bi-valued EFX + PO open problem in Jin and Tao (2025), arXiv:2507.18251v2, Section 5.

The full open problem (arbitrary number of agents n and arbitrary non-identical bi-valued goods) remains open. What is proved unconditionally here covers the identical-goods subclass:
- Two item types: n_L identical large items (valued at r_i by agent i) and n_S identical small items (valued at 1 by agent i), with r_1 >= r_2 >= ... >= r_n > 1.
- Constructive existence of a monotone (x_1 >= x_2, y_1 <= y_2) EFX + PO allocation for n = 2 and all real ratios r_1 >= r_2 > 1 (`exists_efx_po_ident_n2`).
- Universal sufficient condition for PO (`noR1Cap_implies_PO`) for all n and all real ratios.
- Universal Lemmas A, B (pointwise normalized-utility inequalities for all n, with explicit n = 2 leximin wrappers), and C for all n and integer ratios r_i >= 2.
- Complete termination proof (`prioStep2_terminates`) for the strict-priority local repair rule `R1 > R2 > R3(0,1) > R3(1,0)` for n = 2 and integer ratios.
- Explicit non-vacuous witness (`exampleAlloc_isEFX_isPO`) for n = 2, r = (5, 2), n_L = 1, n_S = 6, x = (1, 0), y = (2, 4).

## 1. Sufficient condition for PO (all n, real ratios)

If an allocation (x, y) satisfies that no agent i with x_i >= 1 shares with another agent k having r_k > r_i and y_k >= r_i (specifically, in the formalized form `noR1Cap_implies_PO`, no pair has `r k > r i`, `1 <= x i`, and `r i <= y k`), then no integral allocation can Pareto-dominate (x, y). For n = 2 with r_1 >= r_2 > 1, this reduces to: if y_1 <= ceil(r_2) - 1 or x_2 = 0, then (x, y) is PO.

## 2. Constructive EFX + PO for n = 2 (all real ratios r_1 >= r_2 > 1)

Put d = x_1 - x_2 >= 0 and s = y_2 - y_1 >= 0, with D = {d in Z : 0 <= d <= n_L and d = n_L (mod 2)}. For each d in D, set x_1 = (n_L + d) / 2 and x_2 = (n_L - d) / 2.

- Case 1 (n_S > n_L r_1 + 1): set d = n_L (so x_1 = n_L, x_2 = 0), y_1 = ceil((n_S - n_L r_1 - 1) / 2), and y_2 = n_S - y_1. Then y_1 >= 1 and n_L r_1 - 1 < s <= n_L r_1 + 1. PO follows from x_2 = 0. Agent 1's EFX margin is n_L r_1 - s + 1 >= 0. Agent 2's EFX margin (since y_1 >= 1) is s - n_L r_2 + 1 > n_L (r_1 - r_2) >= 0.
- Case 2 (n_S <= n_L r_1 + 1, and some d in D satisfies (d - 1) r_2 <= n_S <= d r_1 + 1): set y_1 = 0 and y_2 = n_S. PO follows from y_1 = 0 < r_2. Agent 1's EFX holds directly (if n_S = 0 then x_1 >= x_2; if n_S >= 1 then d r_1 - n_S + 1 >= 0). Agent 2's EFX holds since if x_1 = 0 the bundle is empty, and otherwise removing a large item leaves n_S - (d - 1) r_2 >= 0.
- Case 3 (neither Case 1 nor Case 2): let d in D be maximal with d r_1 + 1 < n_S. Since Case 1 fails, d < n_L, so d + 2 in D satisfies n_S <= (d + 2) r_1 + 1, and since Case 2 fails for d + 2, n_S < (d + 1) r_2.
  - Subcase 3a (d = 0): then 1 < n_S < r_2, so n_S >= 2 and r_2 > 2. Set y_1 = floor(n_S / 2) and y_2 = ceil(n_S / 2). Then y_1 < r_2 gives PO, and x_1 = x_2 with 0 <= y_2 - y_1 <= 1 gives EFX.
  - Subcase 3b (d >= 1): set y_1 = ceil((n_S - d r_1 - 1) / 2) and y_2 = n_S - y_1. Then y_1 >= 1 and d r_1 - 1 < s <= d r_1 + 1, giving monotonicity and EFX for both agents as in Case 1. For PO, n_S - d r_1 - 1 < (d + 1) r_2 - d r_1 - 1 <= r_2 - 1, so in `JinTaoIdent.lean` the direct bound y_1 < (r_2 + 1) / 2 < r_2 establishes PO.

## 3. Local-repair rules and universal lemmas (integer ratios r_1 >= ... >= r_n >= 2)

Define normalized utility v_a = u_a(X_a) / r_a = x_a + y_a / r_a, and consider three local-repair rules:
- R1 (Type II PO repair): if r_k > r_i, x_i >= 1, y_k >= r_i, move 1 large item i -> k and r_i small items k -> i.
- R2 (large EFX repair): if i EFX-envies j with x_j > x_i and y_j = 0, move 1 large item j -> i.
- R3 (small EFX repair): if i EFX-envies j with y_j >= 1, move 1 small item j -> i.

Proved in `JinTaoIdent.lean`:
- `lemma_A`: if no R1, R2, or R3 move applies, the allocation is both EFX and PO (for all n).
- `lemma_B1_R1`, `lemma_B2_R2`, `lemma_B3_R3`: pointwise normalized-utility inequalities showing strict improvement under R1, R2, and R3 with r_i >= r_j (for all n; explicit `LeximinLt` implication wrappers are formalized for n = 2).
- `lemma_C`: when no R1 move applies and i EFX-envies j with y_j >= 1 and r_i < r_j, then (1) x_i <= x_j, (2) u_i + 1 <= u_j - 1 (strict leximin(u) improvement), (3) sum_a r_a y_a strictly drops by r_j - r_i >= 1, and (4) after moving one small item j -> i, agent j cannot EFX-envy agent i.

## 4. Termination for n = 2 under strict priority

For n = 2 and integer ratios r_1 >= r_2 >= 2, apply strict priority `R1 > R2 > R3(0,1) > R3(1,0)`.
If r_1 = r_2, R3(1,0) never fires, so every step strictly increases leximin(v) on a finite state space.
If r_1 > r_2, after an isolated R3(1,0) move (moving 1 small item from agent 0 to agent 1), R1 cannot become enabled (y'_0 < r_1), R3(0,1) cannot become enabled (Lemma C(4)), and R2(0,1) cannot become enabled (y'_1 >= 1). The only higher-priority rule that can fire is R2(1,0) (when y_0 = 1). The compound macro-step R3(1,0) followed immediately by R2(1,0) strictly increases leximin(v). Between such macro-steps, only isolated R3(1,0) moves occur, each strictly decreasing y_0 >= 0. Therefore `prioStep2_terminates` establishes `WellFounded (fun B A => PrioStep2 r A B)`.

## 5. Literature context and remaining open cases

In arXiv:2507.18251v2, Jin and Tao study the full personalized bi-valued model (not specifically identical goods), characterize PO for integer ratios (Theorem 1), prove coNP-completeness of PO checking for fractional ratios, prove EFX existence in polynomial time, and leave EFX + PO open in Section 5 while giving two n = 2, m = 4 counterexamples ruling out MNW and fPO. On p. 2 of arXiv:2507.18251v2, the paper cites Plaut and Roughgarden (2020) for EFX existence for two and three agents, not EFX + PO.

Prior general theorems do not imply `exists_efx_po_ident_n2`: cut-and-choose guarantees EFX for n = 2 without PO, and Plaut and Roughgarden's leximin++ guarantees EFX + PO only for identical valuations across agents (not personalized ratios r_1 != r_2).

What remains open:
- Identical goods for general n >= 3 (integer and fractional ratios).
- Termination of R1 > R2 > R3 for n >= 3 (where R3(r_i < r_j) can re-enable higher-priority moves involving a third agent at a lower leximin(v)).
- Non-identical personalized bi-valued goods for all n >= 2.
