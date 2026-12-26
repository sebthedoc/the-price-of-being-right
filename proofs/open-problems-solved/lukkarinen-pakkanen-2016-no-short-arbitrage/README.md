# Lukkarinen and Pakkanen (2016), Open Question 2.14: continuous-time counterexample

Standalone Lean 4.36 + Mathlib formalization giving a **partial negative answer** to Open Question 2.14 of Jani Lukkarinen and Mikko S. Pakkanen, *"Arbitrage without borrowing or short selling?"*, *Mathematics and Financial Economics* 11(3), 263-274 (2017), `arXiv:1604.07690v2` (Section 2, PDF p. 7).

- **Status:** Part (partial negative result). It refutes zero quadratic variation and finite p-variation for every p > 1 as sufficient conditions to exclude finite-variation arbitrage without borrowing or short selling. It does **not** give a full characterization for general non-deterministic processes.
- **File:** `Main.lean` (1,951 lines, Lean 4.36 + Mathlib, exit 0, 0 errors, 0 warnings, zero `sorry`, `admit`, `native_decide`, or custom axioms).
- **Axioms:** All 129/129 declarations in `LukkarinenPakkanen2016` depend strictly on `[propext, Classical.choice, Quot.sound]` (`S_low` uses `[propext, Quot.sound]`; the other 128 use `[propext, Classical.choice, Quot.sound]`).

## Construction

On `[0, 1]`, set `tPt k = 1 / (2k - 1)` and `sPt k = 1 / (2k)` for `k >= 1`, and define the deterministic piecewise-linear price process `S : ℝ → ℝ` with `S 0 = 1`, `S (sPt k) = 1`, and `S (tPt k) = 1 + 2 / k`.

With `CR k = 2 / (k * (k + 1))` and `a k = CR (k + 1)`, define the strategy `phi` to equal `a k` on `[sPt k, tPt k)` and `0` elsewhere, and the cash balance `psi` to equal `0` on `[sPt k, tPt k)`, `CR (k + 1)` on `[tPt (k + 1), sPt k)`, `0` at `0`, and `1` at `1`. Then `V t = phi t * S t + psi t` is self-financing in the proper Riemann-Stieltjes sense, starts at `V 0 = 0`, and finishes at `V 1 = 1`.

## Key theorems checked in Lean

1. `LukkarinenPakkanen2016.S_continuousOn`: `ContinuousOn S (Set.Icc 0 1)` (including right-continuity at `0`)
2. `LukkarinenPakkanen2016.S_ge_one_on_Icc`: `∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ S t` (strict positivity)
3. `LukkarinenPakkanen2016.phi_nonneg`: `0 ≤ phi x` (no short selling)
4. `LukkarinenPakkanen2016.psi_nonneg_on_Icc`: `∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ psi t` (no borrowing)
5. `LukkarinenPakkanen2016.hasSum_turnover` and `LukkarinenPakkanen2016.eVariationOn_phi_Icc`: `eVariationOn phi (Set.Icc 0 1) = 2` (bounded finite variation)
6. `LukkarinenPakkanen2016.hasSum_profit`, `LukkarinenPakkanen2016.V_zero`, `LukkarinenPakkanen2016.V_one`: `V 0 = 0` and `V 1 = 1`
7. `LukkarinenPakkanen2016.rs_summation_by_parts`, `LukkarinenPakkanen2016.rs_ibp_eq_V`, and `LukkarinenPakkanen2016.hasRiemannStieltjesIntegral_V`: proper tagged-partition Riemann-Stieltjes integral `HasRiemannStieltjesIntegral phi S 0 t (V t)` for all `t ∈ [0, 1]`
8. `LukkarinenPakkanen2016.rs_integral_at_zero` and `LukkarinenPakkanen2016.rs_integral_at_one`: `0` at `t = 0` and `1` at `t = 1`
9. `LukkarinenPakkanen2016.summable_osc_sq` and `LukkarinenPakkanen2016.summable_osc_rpow`: summability of `(2 / (k + 1))^p` for all `p > 1` (including `p = 2`)

## Disclosed scope limits

- This is a **partial negative result** for Open Question 2.14. It does not characterize general (especially non-deterministic, non-anticipating) continuous positive processes that exclude finite-variation arbitrage without borrowing or short selling.
- `Main.lean` proves `summable_osc_sq` and `summable_osc_rpow` directly, but does not separately formalize the partition-level bound showing zero quadratic variation and finite p-variation from those summability lemmas, nor the on-paper Gronwall sufficiency theorem (`TV(S) < ∞` implies no arbitrage).
