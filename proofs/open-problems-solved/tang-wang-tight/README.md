# Problem 206 (Part): Tang and Wang (2026), Tightened Asymptotic Recurrence Certificate for Second-Price Auction with Reserve (`rho* <= 2000000/3292309`)

**Paper:** Zhihao Gavin Tang and Shixin Wang, *Robust Mechanism Design with Anonymous Information*, `arXiv:2602.20429v3` (submitted 24 Feb 2026, updated 5 Nov 2026), Section 6.

**Published bound:** Upper bound on the worst-case competitive ratio `rho* <= 1/1.646 = 1000/1646` (with earlier Lean recurrence certificate `10000/16461`).

**Status:** Part only (Lean-verified exact asymptotic 2-level recurrence certificate yielding a conditional/candidate upper bound `rho* <= 2000000/3292309`; the analytic global adversary reduction from general `n` to the `(m, r = m, k)` adversary family is not yet proved on paper or formalized in Lean).

## What Lean checks (`Main.lean`)

`Main.lean` (242 lines, 11,145 bytes, Lean 4.36 + Mathlib, from `Draft.lean` commit `43c50dff9`, exit 0, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms; 9/9 theorems depend strictly on `[propext, Classical.choice, Quot.sound]`) proves for the rational sequence `sWeight : ℕ → ℚ` (head `m = 2..11`, tail `s_m = 1292309/2000000 + 8077/(12500 m)` for `m >= 12`):

- `TangWang2026.sWeight_mem_Icc`: `0 <= sWeight m <= 1` for all integers `m >= 2`.
- `TangWang2026.coeff_pos`: `coeffA m, coeffB m, coeffC m > 0` for all `m >= 2`.
- `TangWang2026.quadA2_nonneg_tail`, `TangWang2026.quadA0_nonneg_tail`, `TangWang2026.quadDisc_nonneg_tail`: exact Horner-form positivity certificates for all tail integers `m = k + 12` (`k >= 0`).
- `TangWang2026.cert_quad_conditions`: combined quadratic nonnegativity certificate for all `m >= 2`.
- `TangWang2026.main_recurrence_bound`: for all integers `m >= 2` and all real `t >= 0`,
  `sWeight m + ((m - sWeight m) + t * (1 - sWeight (m + 1) / (m + 1))) / sqrt((m + t)^2 - m) >= 3292309 / 2000000` (`vCert = 1.6461545`).
- `TangWang2026.ratio_lt_prev`: exact rational inequality `2000000 / 3292309 < 10000 / 16461` (`~0.607476394 < 0.607496507`).
- `TangWang2026.ratio_lt_tw`: exact rational inequality `2000000 / 3292309 < 1000 / 1646`.

This closes 99.25% of the gap between the prior `16461/10000` certificate and the exact 2-level recurrence supremum `v_2* ≈ 1.646154911812`. Independent exact-rational Python (`fractions.Fraction`) audit confirmed all head weights `m = 2..11`, all tail polynomials against the rational functions at `k = 0..11`, and the boundary cases `t = 0` and `t -> infinity`.

## What remains open

- **Mechanism-to-recurrence reduction is not in Lean:** `Main.lean` does not define the distributions `G_{n,alpha}`, product priors `F_n(G_{n,alpha})`, mechanism `M(b)`, DSIC/IR/feasibility, `S_2(G)`, `R_2(G)`, or `rho*`.
- **Global adversary minimization remains open on paper:** The analytic proof that `inf_{F in F_n(G_{n,alpha})} Rev(M(b), F)` is minimized on the `(m, r = m, k)` adversary family for general `n` (ruling out arbitrary `r < m` and non-binary supports, plus rigorous `alpha -> 0` and `n -> infinity` limit control) is not yet proved and was checked numerically only for `n = 3, 4, 5, 6` in the parent hunt.
- **Exact tight competitive ratio `rho*`:** Closing the remaining interval above the paper lower bound remains open.
