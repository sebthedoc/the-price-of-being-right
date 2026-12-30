> Priority note (30 December 2026). Answered earlier by others. A manuscript in the repository [EDGE-Public](https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/second-statistic-auction-sharp-ratio) (in Chinese), of 25 November 2026, states the upper bound 1000000000000000/1646154911812389 (about 0.607476242), below ours (about 0.607476396), and a reduction from the mechanisms, which our entry leaves open. It is a written proof with exact rational certificates, without Lean, and we have not checked it. Our answer came later, on 26 December 2026, and our search had missed it. Not counted as solved here.

# Problem 206 (Part): Tang and Wang (2026), Tightened Asymptotic Recurrence Certificate and Finite-`n` Certificates for SPA with Reserve

**Paper:** Zhihao Gavin Tang and Shixin Wang, *Robust Mechanism Design with Anonymous Information*, `arXiv:2602.20429v3` (submitted 24 Feb 2026, updated 5 Nov 2026), Section 6.

**Published bound:** Upper bound on the worst-case competitive ratio `rho* <= 1/1.646 = 1000/1646` (with earlier Lean recurrence certificate `10000/16461`).

**Status:** Part only (Lean-verified exact asymptotic and finite-`n` 2-level recurrence certificates yielding conditional/candidate upper bounds; the analytic global adversary reduction from general `n` to the 2-level adversary family is not yet proved on paper or formalized in Lean).

## What Lean checks

### 1. [`Main.lean`](Main.lean) (asymptotic certificate, `v53.74`)

`Main.lean` (242 lines, 11,145 bytes, Lean 4.36 + Mathlib, from `Draft.lean` commit `43c50dff9`, exit 0, zero errors, zero warnings, zero `sorry`/custom axioms; 9/9 theorems strictly `[propext, Classical.choice, Quot.sound]`) proves for the rational sequence `sWeight : N -> Q` (head `m = 2..11`, tail `s_m = 1292309/2000000 + 8077/(12500 m)` for `m >= 12`):

- `TangWang2026.sWeight_mem_Icc`, `TangWang2026.coeff_pos`, `TangWang2026.quadA2_nonneg_tail`, `TangWang2026.quadA0_nonneg_tail`, `TangWang2026.quadDisc_nonneg_tail`, `TangWang2026.cert_quad_conditions`.
- `TangWang2026.main_recurrence_bound`: `>= 3292309/2000000` (`vCert = 1.6461545`) for all integers `m >= 2` and all real `t >= 0`.
- `TangWang2026.ratio_lt_prev`: `2000000/3292309 < 10000/16461`; `TangWang2026.ratio_lt_tw`: `2000000/3292309 < 1000/1646`.

This closes 99.25% of the gap between the prior `16461/10000` certificate and the exact 2-level recurrence supremum `v_2* ~ 1.646154911812`.

### 2. [`LowerTW.lean`](LowerTW.lean) (companion finite-`n` and exact `n = 2, 3`, added in `v53.77`)

`LowerTW.lean` (540 lines, 25,949 bytes, Lean 4.36 + Mathlib, commit `cb43f6f2d`, `STATEMENT_CHECK = PARTIAL | part`, `SECOND_SEARCH = YES`, exit 0, zero errors, zero warnings, zero `sorry`/custom axioms; 20/20 theorems strictly `[propext, Classical.choice, Quot.sound]`):

- Quadratic sufficiency lemma `phiN_ge_of_quad` and Poisson inequality `phi_inf_ge_sqrt_g`.
- Exact `n = 2` (`cert_n2_top`, `rhoLow_two = 2/3`) and exact `n = 3` closed form (`n3_closed_form_top`, `n3_closed_form_step2`, `n3_reciprocal_exact: 1/(1 + 2/sqrt 13) = (13 - 2 sqrt 13)/9`).
- Exact rational recurrence certificates: `cert_n3_main` (`15547/10000`), `cert_n4_main` (`1579419/1000000`), `cert_n5_main` (`796791/500000`), and `cert_n10_main` (`810307/500000`).
- Strict universal dominance and monotonicity of `rhoLow n = sqrt(2n)/(sqrt(2n) + sqrt(n-1)) > 2 - sqrt(2)` (`rhoLow_gt_universal`, `rhoLow_strictAnti`, `rhoLow_3_gt`, `rhoLow_5_gt`, `rhoLow_10_gt`), and `bracket_ordering_n{3,4,5,10}`.

## What remains open

- **Mechanism-to-recurrence reduction is not in Lean:** Neither file defines `G_{n,alpha}`, product priors `F_n(G_{n,alpha})`, mechanism `M(b)`, DSIC/IR/feasibility, `OPT_rob(G)`, or `rho*`.
- **Global adversary minimization remains open on paper:** The analytic proof reducing `inf_{F in F_n(G_{n,alpha})} Rev(M(b), F)` to the 2-level adversary family (ruling out arbitrary supports and handling `alpha -> 0`) is not yet proved.
- **`LowerTW.lean` minor omissions:** Does not formalize the randomized-reserve minimax collapse (valid on paper for a fixed `G` against an oblivious product-distribution adversary), the 2-point lower-bound construction `rho_n* >= rhoLow n`, `rhoLow_4_gt` (verified numerically), or explicit `sCert_n m in [0, 1]` lemmas.
- **Exact tight competitive ratio `rho*`:** Remains open.
