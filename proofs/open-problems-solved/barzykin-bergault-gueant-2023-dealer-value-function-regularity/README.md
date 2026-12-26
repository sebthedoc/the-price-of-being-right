# Problem 199 (Part): Barzykin, Bergault, and Gueant (2023) — Dealer Value-Function Regularity

**Paper:** Alexander Barzykin, Philippe Bergault, and Olivier Gueant, *Algorithmic market making in dealer markets with hedging and market impact*, *Mathematical Finance* 33(1), 41-79 (2023), `arXiv:2106.06974v6`, p. 21 (`10.1111/mafi.12367`).

**Status:** Part only (not a full formal or paper-complete disproof of the Section 2.2 PDE statement).

## What Lean checks (`Main.lean`)

`Main.lean` (305 lines, Lean 4.36 + Mathlib, exit 0, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms; axioms strictly `[propext, Classical.choice, Quot.sound]`) proves continuous-variable (`ℝ`) barrier, stationary-ODE, and terminal-corner regularity failures:

- `BBG2023.not_semiConvex_scaled_three_halves`: for all `a > 0` and `C : ℝ`, `q ↦ -a * |q|^(3/2) + C * q^2` is not convex on `[-1, 1]`.
- `BBG2023.not_semiConvex_uThreeHalves` and `BBG2023.not_semiConvex_uBarrier`: special cases `a = 1` and `a = 2/3`.
- `BBG2023.stationary_hj_eq_uBarrier`: `uBarrier(q) = -(2/3) * |q|^(3/2)` is differentiable everywhere on `ℝ` and solves `(deriv uBarrier q)^2 - |q| = 0` (the stationary, deterministic, zero-impact ODE `k = 0, λ₀ = 0`).
- `BBG2023.not_semiConcave_uAbs`, `BBG2023.not_differentiableAt_zero_uAbs`, `BBG2023.not_contDiffAt_one_zero_uAbs`, and `BBG2023.not_contDiff_one_uAbs`: for all `c > 0`, `q ↦ c * |q|` fails semi-concavity on `[-1, 1]`, differentiability at `0`, and `C^1` regularity on `ℝ`.
- `BBG2023.bbg_regularity_failures_real`: combined summary theorem.

## What remains numerical or open

`Main.lean` does not formalize the full finite-horizon integro-differential Hamilton-Jacobi equation `(HJ)` with permanent impact `k > 0`, arrival intensity `λ₀ > 0`, Lipschitz cutoff `ζ`, nonlocal jump integral `J[u]`, viscosity solutions, or a comparison-principle link to the actual BBG value function `θ(t, q)`. For the full Section 2.2 model, the finite-horizon experiments (`exp1b` and `exp2`, together with the monotone Lax-Friedrichs `exp4` smooth-baseline check at `N = 200..1600`) provide consistent numerical evidence only.
