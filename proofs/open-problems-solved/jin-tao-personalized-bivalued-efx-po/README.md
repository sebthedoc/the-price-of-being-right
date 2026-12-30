> Priority note (30 December 2026). Answered earlier by others: Davidiuk, arXiv:2601.03438 (6 January 2026), proves that allocations that are EFX and Pareto optimal exist for two types of goods with positive values and any number of agents, which contains the case proved here. Davidiuk and Ignatiev, https://github.com/VladimirDav/efx-po-personalized (29 December 2026, hours before our result), also claim the whole question, with Lean. The Lean file here is a formalisation of a special case.

# Problem 260: Does an EFX and PO allocation always exist under personalized bi-valued valuations?

Status: Part-solved. Edition v53.192.

Source: Yaonan Jin and Biaoshuai Tao, "On EFX Allocations with Personalized Bi-Valued Valuations", arXiv:2507.18251v2 (October 2025), Section 5.

*The question.* Under personalized bi-valued additive valuations (where each agent values every item at either r_i > 1 or 1, with agent-specific ratio r_i), does an allocation that is both envy-free up to any item (EFX) and Pareto optimal (PO) always exist?

*The answer (in part).* Yes in the identical-goods subclass for n = 2 agents and all real ratios r_1 >= r_2 > 1, unconditionally: there always exists a monotone (x_1 >= x_2, y_1 <= y_2) allocation that is both EFX and PO. In addition, for all n we prove a universal PO cap sufficiency condition (real ratios) and universal Lemmas A, B (pointwise normalized-utility inequalities), and C (integer ratios) for a three-rule local-repair procedure (R1, R2, R3). For n = 2 and integer ratios, strict priority R1 > R2 > R3(0,1) > R3(1,0) always terminates in finitely many steps at an EFX + PO allocation.

This is a narrow subclass of the full open problem. General n >= 3 (even for identical goods) and non-identical goods remain open.

*What Lean checks.* In this folder, [`JinTaoIdent.lean`](JinTaoIdent.lean) compiles via `wave216-open-problem/lean_slot.sh` with exit code 0, zero forbidden tokens (no sorry, admit, native_decide, axiom, unsafe, implemented_by, or extern), and depends strictly on the three standard axioms `[propext, Classical.choice, Quot.sound]` (see [`axioms.txt`](axioms.txt)). Lean verifies all nine named theorems unconditionally:
- Universal PO cap sufficiency (all n, real ratios): `JinTaoIdent.noR1Cap_implies_PO`.
- Constructive n = 2 EFX + PO existence (all real ratios r_1 >= r_2 > 1): `JinTaoIdent.exists_efx_po_ident_n2`.
- Universal terminal-state lemma (all n, integer ratios): `JinTaoIdent.lemma_A`.
- Pointwise normalized-utility inequalities (all n, integer ratios): `JinTaoIdent.lemma_B1_R1`, `JinTaoIdent.lemma_B2_R2`, `JinTaoIdent.lemma_B3_R3`.
- Universal structure of R3(r_i < r_j) when R1 does not apply: `JinTaoIdent.lemma_C`.
- n = 2 strict-priority termination: `JinTaoIdent.prioStep2_terminates`.
- Explicit non-vacuous witness (`n = 2, r = (5, 2), n_L = 1, n_S = 6, x = (1, 0), y = (2, 4)`): `JinTaoIdent.exampleAlloc_isEFX_isPO`.

*What remains open.*
- Identical goods for general n >= 3 (both integer and fractional ratios), including termination of the R1 > R2 > R3 repair procedure for n >= 3.
- Non-identical personalized bi-valued goods for all n >= 2.

*Verification.* Independent Gate review passed on 29 December 2026 (`swarm6/gate/jin-tao-efx/GATE.md`). Proofs are summarized in [`PROOF.md`](PROOF.md). Note on literature citation: on p. 2 of arXiv:2507.18251v2, Jin and Tao cite Plaut and Roughgarden (2020) for EFX existence for two and three agents, not EFX + PO. No human expert has reviewed this result.
