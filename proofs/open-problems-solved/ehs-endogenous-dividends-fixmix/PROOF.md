# Global Short-Lived Log-Drift Inequality for EHS Endogenous Concave Dividends

Source problem: R. Amir, I. V. Evstigneev, T. Hens, V. Potapova, and K. R. Schenk-Hoppe, "Evolution in pecunia", PNAS 118(26), e2016514118 (June 2021), doi:10.1073/pnas.2016514118.

Status: Part-solved (Problem 257, edition v53.189). The pointwise log-drift inequality, concave dividend corollary, and finite-state positive expected drift for interior aggregate portfolios are verified in Lean 4 (`EhsGlobal.lean`). The extension to general measurable state spaces, the boundary case `b_k = 0`, the long-lived fix-mix reduction (`rho in (0, 1)`), and Doob martingale convergence are analytic/paper-only. The long-lived case (`rho in (0, 1)`) against arbitrary adapted competitors remains open.

## 1. Model statement

Consider the long-lived Evstigneev-Hens-Schenk-Hoppe (EHS) asset market model with endogenous dividends:
- Assets: `k = 1, ..., K` (`K >= 2`), each in fixed positive supply `V_k`.
- States of the world: `s_1, s_2, ...` i.i.d. on a measurable space `S`.
- Investment rate: constant `rho` in `[0, 1)` (`rho = 0` is the short-lived asset specialization).
- Strategies: at time `t`, investor `i` chooses a portfolio vector `lambda_{t,i}` in the simplex `Delta^K`, adapted to past states and market outcomes.
- Market wealth shares: `r_{t,i} = w_{t,i} / W_t` in `[0, 1]`, summing to 1.
- Aggregate share invested in asset `k`: `b_{t,k} = sum_i r_{t,i} lambda_{t,i,k}` in `[0, 1]`, summing to 1.
- Endogenous dividends: total dividend paid by asset `k` is `D_k(s_t, b_{t,k})`. For each `s` and `k`, the function `y -> D_k(s, y)` on `[0, 1]` is strictly positive, nondecreasing, and concave. (Differentiability and strict monotonicity are not required by our proof.)
- Relative endogenous dividends:
  `d_rel_k(s, b) = D_k(s, b_k) / sum_{j=1}^K D_j(s, b_j)`.
- Candidate fix-mix rule `lambda*` in `Delta^K`: satisfies the fixed-point equation
  `lambda*_k = E[d_rel_k(s, lambda*)]` for all `k = 1, ..., K`.
- Relative wealth dynamics:
  `r_{t+1,i} = r_{t,i} sum_{k=1}^K (lambda_{t,i,k} / b_{t,k}) * ((1 - rho) d_rel_k(s_t, b_t) + rho b_{t+1,k})`.
- Short-lived one-step growth factor (`rho = 0`):
  `R_0(s, b) = sum_{k=1}^K (lambda*_k / b_k) d_rel_k(s, b)`.

Two readings of the conjecture in Amir et al. (2021):
- Strong form (A): starting from any `r_{0,1} in (0, 1)`, `lambda*` survives (`inf_t r_{t,1} > 0` almost surely) against every adapted strategy `mu_t`.
- Fix-mix form (B): starting from any `r_{0,1} in (0, 1)`, `lambda*` survives and dominates (`r_{t,1} -> 1` almost surely) against every constant fix-mix strategy `mu != lambda*`.

## 2. Theorem (universal pointwise lower bound and strict positive log-drift)

Assume that for each `s in S` and `k in {1, ..., K}`, `y -> D_k(s, y)` on `[0, 1]` is strictly positive, nondecreasing, and concave, and that `lambda* in Delta^K` satisfies `lambda*_k = E[d_rel_k(s, lambda*)]`. Write `d_k(s) := d_rel_k(s, lambda*) > 0` (so `lambda*_k > 0` for all `k`).

For every `b in Delta^K` with `b_k > 0`, define `x_k := b_k / lambda*_k > 0` and `z(s) := sum_{k=1}^K d_k(s) x_k > 0`. Then for every state `s in S`,
`log R_0(s, b) >= 1 - z(s)`,
with strict inequality whenever `b != lambda*`. Taking expectations yields
`E[log R_0(s, b)] > 0` for all `b in Delta^K \ {lambda*}`,
with `E[log R_0(s, b)] = +infinity` if `b_k = 0` for some `k`.

## 3. Proof

First assume `b_k > 0` for all `k`. For each `s in S` and `k in {1, ..., K}`, define
`t_k(s) := (lambda*_k / b_k) * (D_k(s, b_k) / D_k(s, lambda*_k))`.
Multiplying numerator and denominator of `R_0(s, b)` by `1 / sum_j D_j(s, lambda*_j)` gives
`R_0(s, b) = (sum_{k=1}^K d_k(s) t_k(s)) / (sum_{k=1}^K d_k(s) t_k(s) x_k)`.

For any `0 < y_1 < y_2 <= 1`, monotonicity gives `D_k(s, y_1) <= D_k(s, y_2)`, while concavity together with `D_k(s, 0) > 0` gives
`D_k(s, y_1) >= (y_1 / y_2) D_k(s, y_2) + (1 - y_1 / y_2) D_k(s, 0) > (y_1 / y_2) D_k(s, y_2)`,
so `D_k(s, y_2) / y_2 < D_k(s, y_1) / y_1` strictly. Hence:
- if `x_k > 1`, then `t_k(s) in [1 / x_k, 1)`;
- if `x_k < 1`, then `t_k(s) in (1, 1 / x_k]`;
- if `x_k = 1`, then `t_k(s) = 1`.

In every case, `t_k(s)` lies in the closed interval between `1` and `1 / x_k`, and `t_k(s) != 1` whenever `x_k != 1`.

Fix `s in S`, drop `(s)` from the notation, and set `alpha := exp(1 - z) > 0`, so `z = 1 - log alpha`. Since `sum_k d_k t_k x_k > 0`, the inequality `log R_0 >= 1 - z` is equivalent to
`sum_{k=1}^K d_k t_k (1 - alpha x_k) >= 0`.

For each `k`, consider the affine function `f_k(t) := t (1 - alpha x_k) + alpha x_k`. At the two endpoints:
- `f_k(1) - (2 sqrt(alpha) - alpha) = (1 - sqrt(alpha))^2 >= 0`,
- `f_k(1 / x_k) - (2 sqrt(alpha) - alpha) = (1 - sqrt(alpha) x_k)^2 / x_k >= 0`.

Since `f_k` is affine and `t_k` lies between `1` and `1 / x_k`, we have `f_k(t_k) >= 2 sqrt(alpha) - alpha` for every `k`. Summing with weights `d_k >= 0` (using `sum_k d_k = 1` and `sum_k d_k x_k = z = 1 - log alpha`) gives
`sum_{k=1}^K d_k t_k (1 - alpha x_k) >= 2 sqrt(alpha) - 2 alpha + alpha log alpha = 2 u (1 - u + u log u)`,
where `u := sqrt(alpha) > 0`.

From `log(1/u) <= 1/u - 1` (strict for `u != 1`), multiplying by `u > 0` yields `1 - u + u log u >= 0` for all `u > 0`, with equality if and only if `u = 1` (equivalently `z = 1` and `alpha = 1`). This proves `log R_0(s, b) >= 1 - z(s)`.

For strictness when `b != lambda*`:
- If `z != 1`, then `u != 1`, so `2 u (1 - u + u log u) > 0` strictly.
- If `z = 1`, then `alpha = 1`, so `f_k(1) = 1` and `f_k(1 / x_k) = 1 + (x_k - 1)^2 / x_k > 1` whenever `x_k != 1`. Because `t_k(s)` lies strictly away from `1` whenever `x_k != 1` and `d_k(s) > 0`, the weighted sum exceeds `1` strictly, giving `sum_k d_k t_k (1 - x_k) > 0`.

In both cases `log R_0(s, b) > 1 - z(s)` strictly for every `s in S`.

For finite `S` (Lean-verified) and general measurable `S` (analytic only): for fixed interior `b`, both `z(s)` and `R_0(s, b)` are bounded in `[min_k x_k, max_k x_k]` and `[min_k (1/x_k), max_k (1/x_k)]`, so `log R_0(s, b)` and `1 - z(s)` are bounded. Using `E[d_k(s)] = lambda*_k` gives
`E[log R_0(s, b)] > E[1 - z(s)] = 1 - sum_{k=1}^K E[d_k(s)] (b_k / lambda*_k) = 1 - sum_{k=1}^K b_k = 0`.

Analytic boundary case: if `b_k = 0` for some `k`, then `D_k(s, 0) > 0` and `lambda*_k > 0` give `R_0(s, b) = +infinity` for every `s`, so `E[log R_0(s, b)] = +infinity > 0`.

## 4. Analytic-only reduction for fix-mix competitors (`rho in (0, 1)`) and survival/dominance

When investor 1 plays fix-mix `lambda*` and investor 2 plays fix-mix `mu`, `b_{t+1} = r_{t+1} lambda* + (1 - r_{t+1}) mu` is affine in `r_{t+1}`. Solving the relative wealth recursion yields
`R_rho(s_t, r_t) = r_{t+1} / r_t = 1 + gamma_t (R_0(s_t, b_t) - 1)`,
where
`gamma_t = (1 - rho) / (1 - rho + rho sum_{k=1}^K (lambda*_k / b_{t,k}) mu_k) in (0, 1]`.
By concavity of `log`, `log R_rho(s_t, r_t) >= gamma_t log R_0(s_t, b_t)`, so `E_t[log R_rho(s_t, r_t)] >= gamma_t E_t[log R_0(s_t, b_t)] >= 0`.

By Doob's martingale convergence theorem applied to the nonpositive submartingale `log r_{t,1} <= 0`:
1. Short-lived assets (`rho = 0`), Strong form (A) against every adapted competitor `mu_t`: `inf_t r_{t,1} > 0` almost surely (global survival).
2. Long-lived assets (`rho in [0, 1)`), Fix-mix form (B) against every constant fix-mix competitor `mu != lambda*`: `inf_t r_{t,1} > 0` almost surely (survival), and `r_{t,1} -> 1` almost surely (dominance) because on `{inf_t r_t >= delta}` the conditional drift stays uniformly bounded away from `0` if `lim_t log r_t < 0`.

This reduction and Doob martingale argument are analytic only and are not formalized in `EhsGlobal.lean`.

## 5. Scope of Lean verification

In `EhsGlobal.lean` (sha256 `9670a559405c40725eeade4cc6ea7796f64f4a01ac184c9143fd654a72bb6484`, compiled exit 0, strictly `[propext, Classical.choice, Quot.sound]`, zero forbidden tokens):
- Verified in Lean: `core_log_ineq`, `core_log_ineq_strict`, `endpoint_bound`, `endpoint_bound_strict_of_alpha_eq_one`, `endpoint_bound_strict_of_alpha_ne_one`, `pointwise_ineq`, `pointwise_ineq_strict`, `concave_tRatio_bounds`, `R0_eq_ratio`, `concave_pointwise_strict`, `concave_expected_log_drift_pos` (for finite `S`, finite `K`, and `b_k > 0`), and concrete non-vacuous example `example_expected_log_drift_pos` (`K = 2`, `S = 2`).
- Analytic/paper-only: general measurable `S`, boundary case `b_k = 0`, the `rho in (0, 1)` fix-mix reduction, and Doob martingale convergence yielding a.s. survival and dominance.
- Open: long-lived assets (`rho in (0, 1)`) against arbitrary adapted competitors `mu_t`.

## 6. Modeling and prior-work caveats

Two literature checks remain open before any external publication claim:
1. Full-text browser check of Amir, Evstigneev, Hens, Potapova, and Schenk-Hoppe (PNAS 2021, `e2016514118`) to confirm whether `D_k` is written strictly as a function of market wealth share `b_{t,k}` in `[0, 1]` or of absolute wealth invested `w_{t,k}`.
2. Full-text browser check of Evstigneev, Tokaeva, Vanaei, and Zhitlukhin (Annals of Operations Research 367, 461-481, 2026; online November 2023, `10.1007/s10479-023-05689-5`) to confirm it does not already prove this survival or dominance result for the same long-lived concave endogenous-dividend model.
