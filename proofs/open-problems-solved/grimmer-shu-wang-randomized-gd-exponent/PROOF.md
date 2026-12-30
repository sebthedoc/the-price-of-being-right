> Priority note (30 December 2026). Answered earlier by others: the source itself, Grimmer, Shu and Wang, arXiv:2612.42935v1 (26 December 2026), p. 4, states without proof that they found an exponent of at least 1.32, which is larger than the 1.29 proved here. Our result is dated 29 December 2026. The Lean file proves the weaker bound 1.29.

# Proof Summary: Randomized Gradient Descent Exponent beta = 129/100 = 1.290 (Problem 261)

Source problem: Benjamin Grimmer, Kevin Shu, and Alex L. Wang, "Randomized Stepsizes Accelerate Gradient Descent Beyond the Silver Rate", arXiv:2612.42935v1 (26 December 2026), which establishes randomized s-composable gradient descent schedules with convergence exponent beta = log_3(118/29) ≈ 1.277420 (Theorem 1.2).

## What is proved

We show that the optimal exponent for randomized s-composable gradient descent schedules is at least beta = 129/100 = 1.290, improving on Grimmer, Shu, and Wang's log_3(118/29) ≈ 1.277420 by +0.012580.

More precisely, let c = 97/100. For every integer K >= 1 (iteration count N = K - 1 >= 0), there exists a randomized s-composable stepsize schedule r_K of length N = K - 1 with deterministic weight W_1 = 1 (the empty schedule) and W_K = (97/100) * K^(129/100) for all K >= 2. By Theorem 3.1 of arXiv:2612.42935v1, for every L-smooth convex function f with minimizer x_star and every N >= 0, gradient descent with stepsizes sampled from r_(N+1) satisfies:

- E[f(x_N) - f(x_star)] / ((L/2) ||x_0 - x_star||^2) <= (100/97) * (N + 1)^(-1.290)
- E[(1/(2L)) ||nabla f(x_N)||^2] / (f(x_0) - f(x_star)) <= (100/97) * (N + 1)^(-1.290)

## Proof mechanism: generalized unequal-block 2-outcome composition

The equal-weight proof structure of GSW Lemmas 3.4, 3.5, and 3.1 generalizes without hidden equal-weight assumptions to three independent randomized s-composable schedules h^(1), h^(2), h^(3) of unequal weights (w_1, w_2, w_3) and a paired schedule h^(23) of weight w_23 (independent of h^(1)). Dividing by w_1 and writing u = w_2/w_1, v = w_3/w_1, w = w_23/w_1, consider the two-outcome schedule h:

- Outcome I (probability p): [h^(1), 1 + a_1 w_1 eta, h^(2), 1 + b_1 w_1 eta, h^(3)], weight q = 1 + u + v + a_1 + b_1.
- Outcome II (probability 1 - p): [h^(1), 1 + a_2 w_1 eta, h^(23)], weight q = 1 + a_2 + w (so a_2 = q - 1 - w).

With s = v + b_1, lambda = (q - v)(b_1 q - v(1 + u + a_1))/v^2, c_D = (1 + a_1)/(u + a_1), c_1 = c_D(u - a_1(1 + u + a_1)), kappa = c_1 + lambda s(u - a_1)/(u + a_1), C = s kappa / (lambda u^2), K = s(1 + c_D/lambda + s/(u + a_1)), t = s(1/w + 1/q), and theta = (p/(1 - p)) lambda w / (q(1 + a_2)), the schedule h is randomized s-composable of deterministic weight w_1 q whenever a_1, b_1, a_2 >= 0, 0 < p < 1, and the eight strict inequalities hold:

1. lambda > 0
2. b_1 q > v(1 + u + a_1)
3. C > 1
4. t > 1
5. theta K > w
6. theta s < w(1 - s/q)
7. theta(C - 1)(2 - theta - t) > (1 - theta)^2
8. 2 - theta - t > 0

Placing the larger block first (h^(1) large, h^(2) small) decreases u and sharply increases the curvature constant C.

## Verification layers

1. Lean 4 formalization (`RandGD.lean`): compiles with exit code 0 via `wave216-open-problem/lean_slot.sh`. All 20 `#print axioms` checks use strictly standard axioms `[propext, Classical.choice, Quot.sound]`, or `[propext, Quot.sound]` for `schedLen_eq` (see `axioms.txt`). It formalizes:
   - the generalized unequal-block 2-outcome parameter system (`Params`, `Params.Valid`, `Params.p_identity`),
   - all six algebraic identities (`eq_composition_third_coeff`, `grad_elim_identity`, `lemma_3_4_identity`, `lemma_3_5_identity`, `four_df_identity`, `lemma_3_1_sos_identity`) and `lemma_3_1_nonneg` over any real inner product space E,
   - exact rational certificates for W_2 = 408/169 (`silver_condition`), W_3 = 50883/12500 (`P3_valid`, `P3_W_eq`, `P3_p_identity`), and W_5 = 6659/845 (`P5_valid`, `P5_W_eq`, `P5_p_identity`, `P5_a2_eq`, `P5_q_eq`),
   - the exponent comparisons `gsw_lt_beta5`, `beta3_lt_beta5`, and `beta5_gt_1_282` showing log_5(6659/845) ≈ 1.282676 exceeds both log_3(118/29) ≈ 1.277420 and log_3(50883/12500) ≈ 1.277794,
   - schedule-length recursion `schedLen_eq` (`schedLen m + 1 = 5^m`).

2. Lean 4 full strong-induction certificate (`RandGD1290.lean`, added in v53.195): compiles with exit code 0 in 1m50s via `wave216-open-problem/lean_slot.sh`, with zero forbidden keywords in executable code (line 9 is inside the module docstring). All 5 `#print axioms` checks (`base_K1`, `base_K2`, `checkValidQ_sound`, `certificate_1290_step`, `certificate_1290_all`) depend strictly on `[propext, Classical.choice, Quot.sound]` (see `axioms.txt`). Its `ValidR` definition matches `RandGD.Params.Valid` algebraically with the extra positivity guard `0 < q`, `checkValidQ_sound` proves soundness of the rational interval checker via `QBox` interval arithmetic lemmas, and `certificate_1290_all` covers every integer K >= 1 without gaps:
   - K = 1: `base_K1` proves `W 1 = 1` and `(97/100) * 1^(129/100) <= W 1`.
   - K = 2: `base_K2` proves `0 <= W 2 - 2` and `(W 2 - 2) * W 2 <= 1`.
   - 3 <= K <= 17: `interval_cases K` with explicit `(k1, k2, k3, a1, p)` and `small_K3` through `small_K17`.
   - K >= 18: sets `m = K / 9`, `r = K % 9`, proves `2 <= m`, `K = 9 * m + r`, `r < 9`, and discharges all 9 residue classes via `ray_r0_all` through `ray_r8_all` and `omega`.

3. Exact Python rational interval certificate (`verify_1290.py`): independent Python `fractions.Fraction` exact interval arithmetic (zero rounding error) certifying the same full strong induction beta = 129/100 = 1.290 for all K >= 1:
   - Step 0: algebraic identity checks on Q^3 (note: lines 349 to 354 of the original script contain a tautological `* 0` assertion and an unused `diff_q` variable, and line 274 defines an unused `D` helper; the independent gate separately verified the complete Lemma 3.4, 3.5, and 3.1 identities on Q^3, and `RandGD.lean` proves them over any real inner product space E).
   - Step 1: K = 1 (N = 0), empty schedule, W_1 = 1 >= 97/100.
   - Step 2: K = 2 (N = 1), silver composition, b_s ≈ 0.37192214, b_s(2 + b_s) <= 0.88217035 <= 1.
   - Step 3: 3 <= K <= 17 (15 explicit cases), minimum exact interval slack +1.455181e-02.
   - Step 4: 18 <= K <= 999 (982 cases using the mod-9 largest-remainder split targeting (4/9, 1/9, 4/9) with fixed a_1 = 43/1000, p = 6/25), minimum exact interval slack +1.820669e-02.
   - Step 5: all K >= 1000 (352 exact Fraction boxes covering r_1 in [4/9 - 2/3000, 4/9 + 2/3000], r_2 in [1/9 - 4/9000, 1/9 + 4/9000], r_3 = 1 - r_1 - r_2 in [4/9 - 2/3000, 4/9 + 2/3000]), minimum exact interval slack +1.478307e-02 at box (7, 0).

## Scope limits and what remains open

- The K >= 1 strong-induction certificate for beta = 129/100 = 1.290 is now formally verified in Lean 4 + Mathlib in `RandGD1290.lean` (`certificate_1290_all`) as well as independently in `verify_1290.py`.
- Full probability-space and gradient-descent semantics (including Theorem 3.1 of arXiv:2612.42935v1) remain analytic and are not yet formalized in Lean 4.
- The optimal convergence exponent for randomized s-composable gradient descent schedules itself remains open (this problem is marked `part`).
- The numerical PEP/SDP experiments and numerical asymptotic supremum beta* ≈ 1.292461 in the research report were not audited by the gate and are not part of the verified theorem here.
