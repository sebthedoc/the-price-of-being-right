# Lukkarinen and Pakkanen (2016), Open Question 2.14: continuous-time counterexample and companion sufficiency/phase-transition proofs

Standalone Lean 4.36 + Mathlib formalizations giving a **partial result** toward Open Question 2.14 of Jani Lukkarinen and Mikko S. Pakkanen, *"Arbitrage without borrowing or short selling?"*, *Mathematics and Financial Economics* 11(3), 263-274 (2017), `arXiv:1604.07690v2` (Section 2, PDF p. 7).

- **Status:** Part (partial result). `Main.lean` refutes zero quadratic variation and finite p-variation for every `p > 1` as sufficient conditions to exclude finite-variation arbitrage without borrowing or short selling. Companion `Main_suff.lean` (commit `c472a4fa0`) adds a deterministic Gronwall bounded-variation sufficiency theorem (`no_arbitrage_of_bounded_variation`) and a sharp sequence-level `c = 1` turnover phase transition (`phase_transition_iff`). It does **not** give a full necessary-and-sufficient characterization for general non-deterministic processes.
- **Files:**
  - `Main.lean` (1,951 lines, Lean 4.36 + Mathlib, exit 0, 0 errors, 0 warnings, zero `sorry`, `admit`, `native_decide`, or custom axioms; 129/129 declarations in `LukkarinenPakkanen2016` strictly on `[propext, Classical.choice, Quot.sound]`, with `S_low` on `[propext, Quot.sound]`).
  - `Main_suff.lean` (**companion upgrade**, commit `c472a4fa0`, 897 lines, 45,053 bytes, Lean 4.36 + Mathlib, exit 0, 0 errors, 0 warnings, zero `sorry`, `admit`, `native_decide`, or custom axioms; 10/10 checked declarations in `LukkarinenPakkanen2016Suff` strictly on `[propext, Classical.choice, Quot.sound]`).

## Construction (`Main.lean`)

On `[0, 1]`, set `tPt k = 1 / (2k - 1)` and `sPt k = 1 / (2k)` for `k >= 1`, and define the deterministic piecewise-linear price process `S : R -> R` with `S 0 = 1`, `S (sPt k) = 1`, and `S (tPt k) = 1 + 2 / k`.

With `CR k = 2 / (k * (k + 1))` and `a k = CR (k + 1)`, define the strategy `phi` to equal `a k` on `[sPt k, tPt k)` and `0` elsewhere, and the cash balance `psi` to equal `0` on `[sPt k, tPt k)`, `CR (k + 1)` on `[tPt (k + 1), sPt k)`, `0` at `0`, and `1` at `1`. Then `V t = phi t * S t + psi t` is self-financing in the proper Riemann-Stieltjes sense, starts at `V 0 = 0`, and finishes at `V 1 = 1`.

## Key theorems checked in Lean

From `Main.lean` (`LukkarinenPakkanen2016`):

1. `S_continuousOn`: `ContinuousOn S (Set.Icc 0 1)` (including right-continuity at `0`)
2. `S_ge_one_on_Icc`: `forall t in [0, 1], 1 <= S t` (strict positivity)
3. `phi_nonneg` and `psi_nonneg_on_Icc`: no short selling and no borrowing
4. `hasSum_turnover` and `eVariationOn_phi_Icc`: `eVariationOn phi (Set.Icc 0 1) = 2` (bounded finite variation)
5. `hasSum_profit`, `V_zero`, `V_one`, `hasRiemannStieltjesIntegral_V`, `rs_integral_at_zero`, `rs_integral_at_one`: proper tagged-partition Riemann-Stieltjes wealth integral from `0` to `1`
6. `summable_osc_sq` and `summable_osc_rpow`: summability of `(2 / (k + 1))^p` for all `p > 1` (including `p = 2`)

From `Main_suff.lean` (`LukkarinenPakkanen2016Suff`, 10/10 standard axioms):

1. `rs_step_bound`, `gronwall_zero_of_step_bound`, `no_arbitrage_of_bounded_variation`: deterministic Gronwall sufficiency showing that if `eVariationOn S [0, T] != top`, `varFn S` is continuous on `[0, T]`, `0 < m <= S t`, `0 <= phi t`, `0 <= psi t`, `V t = phi t * S t + psi t` is continuous with `V 0 = 0`, and `HasRiemannStieltjesIntegral phi S 0 t (V t)` on `[0, T]`, then `V t = 0`, `phi t = 0`, and `psi t = 0` for all `t in [0, T]`.
2. `discrete_gronwall_bound` and `discrete_gronwall_zero`: discrete exponential Gronwall bound and zero-seed corollary.
3. `phase_profit_telescopes`, `C_phase_tendsto_zero`, `phase_divergent_of_le_one`, `phase_convergent_of_one_lt`, `phase_transition_iff`: for `c > 0` and tent-return recursion `r_k = c / k`, the seed `C_phase c (N + 1) -> 0` for every `c > 0`, and the full-reinvestment total-variation series `sum_k 2 * a_phase c (k + 1)` converges iff `1 < c`.

## Disclosed scope limits

- This is a **partial result** for Open Question 2.14, not a full necessary-and-sufficient characterization for general non-deterministic, non-anticipating continuous positive processes (since `TV(S) = infinity` does not imply arbitrage exists, e.g., geometric Brownian motion).
- In `Main_suff.lean`, the docstring of `no_arbitrage_of_bounded_variation` states `ContinuousOn S (Set.Icc 0 T)`, while the theorem takes `ContinuousOn (varFn S) (Set.Icc 0 T)`, `ContinuousOn V (Set.Icc 0 T)`, and the uniform floor `m <= S t` directly as hypotheses (deriving those three from `ContinuousOn S` and `hRS` stays outside Lean). It is stated deterministically for a single path without a filtered probability space or adaptedness layer. `TaggedPartition` and `HasRiemannStieltjesIntegral` are re-declared in `LukkarinenPakkanen2016Suff` rather than imported from `Main.lean`.
- `phase_transition_iff` is a **sequence-level / discrete-recursion** theorem: it does not construct continuous-time `S_c, phi_c, psi_c` beyond `c = 2` (in `Main.lean`), and the divergent direction proves `TV(phi) = infinity` for the specific full-reinvestment sequence `a_phase c`, not for all FV strategies on `r_k = c / k` with `c <= 1`.
- The alpha-Holder numerical experiments (`lp_r2.py` / `results_r2.json`) are not formalized in Lean.
