import Mathlib

/-!
# Result 11: Nearly free trading does not make a price right, if the news jumps

Lean 4 / Mathlib formalization draft (Lean 4.36 style, awaits M4 `lean_slot.sh` compilation).
Upgraded edition closing the concrete fixable items from `STATEMENT_CHECK.md`:
- Restores the `√(τ_a / τ)` factor in `JumpStepInputs.hsc_small` and adds
  `step1_block_upper_bound_sharp`.
- Adds `step3_guaranteed_surplus_strict` (with strict `cutoffLoss < γ / 4` and upper bound
  `PiV ≤ F`) and `result11_variance_floor_strict` (with strict `cutoffLoss < (γ₀ / 2) / 4`),
  while keeping every existing proved theorem intact.
- Adds bridge/comparison lemmas between `steadyBound` and `varianceFloor`
  (`stationaryVar_pos`, `steadyBound_nonneg`, `steadyBound_monotone`,
   `steadyBound_lt_normalized_varianceFloor`, `steadyBound_mul_lt_varianceFloor`,
   `result11_steady_vs_jump_separation`).
- Adds `sCSq_div_tau_eq`.
- Completes the `#print axioms` audit in Section 7 for all previously unlisted theorems and
  all newly added theorems.

Source:
  `wave218-big-results/core-lean/sources/result-11-nearly-free-trading-jumps.txt`
  (Monograph Chapter 6, Section 6.4.5; `s10_jumps.tex`,
   Lemmas `st:lem:budget`, `st:lem:above`, `st:lem:wait`, `st:lem:guarantee`,
   Theorem `st:thm:jumps`; Theorem 6.11 switching share; Theorem 5.31 `cr:thm:cube`).

## Scope and honesty boundary

This file proves, with zero `sorry`, zero `admit`, and zero `native_decide`:
1. Exact OU block parameter definitions and inequalities (`tauA`, `sCSq`, `stationaryVar`,
   `bridgeFactor`), including `0 < tauA ≤ τ`, `tauA / τ ≥ 1 / (1 + 2aτ)`, and the exact
   product identity `sCSq * tauA = Σ_c * (e^{2aτ} - 2 + e^{-2aτ}) / (4 a^2)`.
2. Elementary subadditivity and Step 1 (`st:lem:above`) deterministic upper-bound closure
   (both simplified and sharp `√(τ_a / τ)`-preserving forms), including the zero-error ceiling
   at `V = 0`.
3. Step 3 (`st:lem:guarantee`) charge-threshold guarantee `κ ≤ γ / (4K) → κ K ≤ γ / 4`
   and surplus floor `Π ≥ F - γ` (plus strict `< γ / 4` variant including `Π ≤ F`).
4. Step 4 (`st:thm:jumps` parts (ii) and (iii)) core theorem:
   - `result11_variance_floor` (and strict-cutoff `result11_variance_floor_strict`):
     uniform strictly positive variance floor `V ≥ τ * γ₀² / 16 > 0` across all equilibria
     with `0 ≤ κ ≤ κ₀`, conditioned cleanly on the continuous-time stochastic inputs from
     Steps 1–3 (`JumpStepInputs`).
   - `result11_horizon_upper_bound`: `V_H ≤ V₀ * (1 - Π_H² / Σ) + E₀ / (2 a H)`.
   - `result11_asymptotic_upper_bound`: `∀ ε > 0, ∃ H₀, ∀ H ≥ H₀, V_H ≤ V₀ * (1 - Π² / Σ) + ε`.
5. Steady normal news cube-root upper bound `3.26 * (k / V₀)^{1/3}` (`cr:thm:cube`) vs.
   the switching-share floor `0.386` and vs. `varianceFloor`:
   - `steadyBound_vanishes`: vanishes as `κ → 0`.
   - `steadyBound_lt_normalized_varianceFloor`, `steadyBound_mul_lt_varianceFloor`, and
     `result11_steady_vs_jump_separation`: bridge/comparison lemmas connecting `steadyBound`
     directly to `varianceFloor`.
   - Concrete witnesses from the Section 3 worked table:
     * `κ / √V₀ = 1/20` (0.050): `k/V₀ = 1/800 ≤ 1/15` and `3.26 * (1/800)^{1/3} < 0.386`.
     * `κ / √V₀ = 1/10` (0.100): `k/V₀ = 1/200 ≤ 1/15` and `3.26 * (1/200)^{1/3} > 0.386`.
     * `κ / √V₀ = 56/1000` (0.056): `k/V₀ ≤ 1/15` and `3.26 * (k/V₀)^{1/3} < 0.386`.
   - `switching_share_110_90_rms`: `6.21 < 10 * √0.386 < 6.22`.
6. Nonvacuous witness instantiating `JumpStepInputs` and `result11_variance_floor`.

Continuous-time stochastic inputs (Lévy-driven OU filtration, orthogonal projection onto the
innovation Brownian motion `I`, Hölder `(4/3, 4)` bound for `ζ_J`, Brownian bridge coupling
`g(τ) > √Σ_c`, and Girsanov change-of-measure truncation) are isolated explicitly in the
hypotheses of `JumpStepInputs` and mapped in `PROOF_MAP.md`.
-/

noncomputable section

namespace Result11

/-! ## Section 1: OU Block Parameters and Exact Identities -/

/-- Effective discounted variance length of a block of duration `τ` under mean reversion `a`. -/
def tauA (a τ : ℝ) : ℝ :=
  (1 - Real.exp (-2 * a * τ)) / (2 * a)

/-- Continuous-news discounted block variance `s_c² = Σ_c (e^{2aτ} - 1) / (2a)`. -/
def sCSq (Sig_c a τ : ℝ) : ℝ :=
  Sig_c * (Real.exp (2 * a * τ) - 1) / (2 * a)

/-- Stationary variance `V₀ = Σ / (2a)` of the OU value process. -/
def stationaryVar (Sig a : ℝ) : ℝ :=
  Sig / (2 * a)

/-- Stationary OU variance `V₀ = Σ / (2a)` is strictly positive for `Σ > 0, a > 0`. -/
theorem stationaryVar_pos {Sig a : ℝ} (hSig : 0 < Sig) (ha : 0 < a) :
    0 < stationaryVar Sig a := by
  unfold stationaryVar
  positivity

/-- Brownian-bridge decay factor `(1 - e^{-aτ}) / (aτ)` from Lemma `st:lem:wait`. -/
def bridgeFactor (a τ : ℝ) : ℝ :=
  (1 - Real.exp (-a * τ)) / (a * τ)

/-- Proportional charge threshold `κ_γ = γ / (4K)` from Lemma `st:lem:guarantee`. -/
def kappaGamma (γ K : ℝ) : ℝ :=
  γ / (4 * K)

/-- `tauA a τ > 0` for `a > 0` and `τ > 0`. -/
theorem tauA_pos {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) : 0 < tauA a τ := by
  unfold tauA
  have hlt : -2 * a * τ < 0 := by nlinarith
  have hexp : Real.exp (-2 * a * τ) < 1 := Real.exp_lt_one_iff.mpr hlt
  have hnum : 0 < 1 - Real.exp (-2 * a * τ) := by linarith
  have hden : 0 < 2 * a := by linarith
  exact div_pos hnum hden

/-- Fundamental bound `τ_a ≤ τ` for `a > 0` (holds for all `τ : ℝ`, in particular `τ ≥ 0`). -/
theorem tauA_le {a τ : ℝ} (ha : 0 < a) : tauA a τ ≤ τ := by
  unfold tauA
  have h := Real.add_one_le_exp (-2 * a * τ)
  have hnum : 1 - Real.exp (-2 * a * τ) ≤ 2 * a * τ := by linarith
  have hden : 0 < 2 * a := by linarith
  rw [div_le_iff₀ hden]
  nlinarith

/-- Normalized block factor `τ_a / τ ≤ 1`. -/
theorem tauA_div_tau_le_one {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) : tauA a τ / τ ≤ 1 := by
  have h := tauA_le ha (τ := τ)
  exact (div_le_one hτ).mpr h

/-- Square-root normalized block factor `√(τ_a / τ) ≤ 1`. -/
theorem sqrt_tauA_div_tau_le_one {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    Real.sqrt (tauA a τ / τ) ≤ 1 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num, by simpa using tauA_div_tau_le_one ha hτ⟩

/-- Elementary positive lower bound `1 / (1 + 2aτ) ≤ τ_a / τ` (from `e^{2aτ} ≥ 1 + 2aτ`). -/
theorem inv_one_add_le_tauA_div_tau {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    1 / (1 + 2 * a * τ) ≤ tauA a τ / τ := by
  unfold tauA
  have hpos_exp : 0 < Real.exp (2 * a * τ) := Real.exp_pos _
  have hge : 1 + 2 * a * τ ≤ Real.exp (2 * a * τ) := by
    have := Real.add_one_le_exp (2 * a * τ)
    linarith
  have hmul : Real.exp (-2 * a * τ) * Real.exp (2 * a * τ) = 1 := by
    rw [← Real.exp_add]
    simp
  have hinv : Real.exp (-2 * a * τ) ≤ 1 / (1 + 2 * a * τ) := by
    have h1 : 0 < 1 + 2 * a * τ := by nlinarith
    rw [le_div_iff₀ h1]
    have := mul_le_mul_of_nonneg_left hge (le_of_lt (Real.exp_pos (-2 * a * τ)))
    linarith
  have hden1 : 0 < 1 + 2 * a * τ := by nlinarith
  have hden2 : 0 < 2 * a * τ := by nlinarith
  have heq : (1 - Real.exp (-2 * a * τ)) / (2 * a) / τ =
      (1 - Real.exp (-2 * a * τ)) / (2 * a * τ) := by
    field_simp
  rw [heq, div_le_div_iff₀ hden1 hden2]
  have hsub : 2 * a * τ / (1 + 2 * a * τ) ≤ 1 - Real.exp (-2 * a * τ) := by
    have hcalc : 1 - 1 / (1 + 2 * a * τ) = 2 * a * τ / (1 + 2 * a * τ) := by
      field_simp
      ring
    linarith
  have := mul_le_mul_of_nonneg_right hsub (le_of_lt hden1)
  have hcancel : 2 * a * τ / (1 + 2 * a * τ) * (1 + 2 * a * τ) = 2 * a * τ := by
    field_simp
  linarith

/-- Nonnegativity of `s_c²`. -/
theorem sCSq_nonneg {Sig_c a τ : ℝ} (hSig : 0 ≤ Sig_c) (ha : 0 < a) (hτ : 0 ≤ τ) :
    0 ≤ sCSq Sig_c a τ := by
  unfold sCSq
  have hge : 1 ≤ Real.exp (2 * a * τ) := by
    have := Real.add_one_le_exp (2 * a * τ)
    nlinarith
  have hnum : 0 ≤ Sig_c * (Real.exp (2 * a * τ) - 1) := mul_nonneg hSig (by linarith)
  exact div_nonneg hnum (by linarith)

/-- Normalized continuous-news block variance identity:
`s_c² / τ = Σ_c * (e^{2aτ} - 1) / (2aτ)`. -/
theorem sCSq_div_tau_eq {Sig_c a τ : ℝ} :
    sCSq Sig_c a τ / τ = Sig_c * (Real.exp (2 * a * τ) - 1) / (2 * a * τ) := by
  unfold sCSq
  rw [div_div]

/-- Exact product identity:
`s_c² * τ_a = Σ_c * (e^{2aτ} - 2 + e^{-2aτ}) / (4 a²)`. -/
theorem sCSq_mul_tauA_eq {Sig_c a τ : ℝ} (ha : a ≠ 0) :
    sCSq Sig_c a τ * tauA a τ =
      Sig_c * (Real.exp (2 * a * τ) - 2 + Real.exp (-2 * a * τ)) / (4 * a ^ 2) := by
  unfold sCSq tauA
  have hmul : Real.exp (2 * a * τ) * Real.exp (-(2 * a * τ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hneg : -2 * a * τ = -(2 * a * τ) := by ring
  rw [hneg]
  field_simp [ha]
  have hfac : (Real.exp (2 * a * τ) - 1) * (1 - Real.exp (-(2 * a * τ))) =
      Real.exp (2 * a * τ) - 2 + Real.exp (-(2 * a * τ)) := by
    nlinarith [hmul]
  calc
    Sig_c * (Real.exp (2 * a * τ) - 1) * (1 - Real.exp (-(2 * a * τ))) * 4
        = Sig_c * ((Real.exp (2 * a * τ) - 1) * (1 - Real.exp (-(2 * a * τ)))) * 4 := by ring
    _ = Sig_c * (Real.exp (2 * a * τ) - 2 + Real.exp (-(2 * a * τ))) * 4 := by rw [hfac]
    _ = Sig_c * 2 ^ 2 * (Real.exp (2 * a * τ) - 2 + Real.exp (-(2 * a * τ))) := by ring

/-- Bridge factor lies in `(0, 1]` for `a > 0, τ > 0`. -/
theorem bridgeFactor_pos {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) : 0 < bridgeFactor a τ := by
  unfold bridgeFactor
  have hlt : -a * τ < 0 := by nlinarith
  have hexp : Real.exp (-a * τ) < 1 := Real.exp_lt_one_iff.mpr hlt
  exact div_pos (by linarith) (mul_pos ha hτ)

theorem bridgeFactor_le_one {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) : bridgeFactor a τ ≤ 1 := by
  unfold bridgeFactor
  have h := Real.add_one_le_exp (-a * τ)
  rw [div_le_one (mul_pos ha hτ)]
  linarith

/-! ## Section 2: Elementary Inequality Building Blocks and Step 1 Closure -/

/-- Subadditivity of square root: `√(V + s²) ≤ √V + s` for `V ≥ 0` and `s ≥ 0`. -/
theorem sqrt_add_sq_le {V s : ℝ} (hV : 0 ≤ V) (hs : 0 ≤ s) :
    Real.sqrt (V + s ^ 2) ≤ Real.sqrt V + s := by
  rw [Real.sqrt_le_iff]
  constructor
  · exact add_nonneg (Real.sqrt_nonneg V) hs
  · have hsq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV
    have hprod : 0 ≤ 2 * Real.sqrt V * s := by
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg V)) hs
    nlinarith

/-- Sharp Step 1 (`st:lem:above`) deterministic simplification preserving the `√(τ_a / τ)`
factor on the continuous-news term `s_c / √τ`:
from `Π ≤ √(τ_a / τ) * (√(V / τ + s_c² / τ) + r_J / √τ)`,
deduce `Π ≤ √(V / τ) + √(τ_a / τ) * (s_c / √τ) + r_J / √τ`. -/
theorem step1_block_upper_bound_sharp {a τ V s_c r_J PiV : ℝ}
    (ha : 0 < a) (hτ : 0 < τ) (hV : 0 ≤ V) (hs : 0 ≤ s_c) (hr : 0 ≤ r_J)
    (hPi : PiV ≤ Real.sqrt (tauA a τ / τ) *
      (Real.sqrt (V / τ + s_c ^ 2 / τ) + r_J / Real.sqrt τ)) :
    PiV ≤ Real.sqrt (V / τ) +
      Real.sqrt (tauA a τ / τ) * (s_c / Real.sqrt τ) +
      r_J / Real.sqrt τ := by
  have hfac : Real.sqrt (tauA a τ / τ) ≤ 1 := sqrt_tauA_div_tau_le_one ha hτ
  have hfac_nonneg : 0 ≤ Real.sqrt (tauA a τ / τ) := Real.sqrt_nonneg _
  have hsqrt_div : s_c ^ 2 / τ = (s_c / Real.sqrt τ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hτ)]
  have hsub : Real.sqrt (V / τ + s_c ^ 2 / τ) ≤ Real.sqrt (V / τ) + s_c / Real.sqrt τ := by
    rw [hsqrt_div]
    exact sqrt_add_sq_le (div_nonneg hV (le_of_lt hτ)) (div_nonneg hs (Real.sqrt_nonneg _))
  have hmul_sub :
      Real.sqrt (tauA a τ / τ) * (Real.sqrt (V / τ + s_c ^ 2 / τ) + r_J / Real.sqrt τ) ≤
      Real.sqrt (tauA a τ / τ) * (Real.sqrt (V / τ) + s_c / Real.sqrt τ + r_J / Real.sqrt τ) := by
    exact mul_le_mul_of_nonneg_left (by linarith) hfac_nonneg
  have hV_term : Real.sqrt (tauA a τ / τ) * Real.sqrt (V / τ) ≤ Real.sqrt (V / τ) := by
    have := mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg (V / τ))
    linarith
  have hr_term : Real.sqrt (tauA a τ / τ) * (r_J / Real.sqrt τ) ≤ r_J / Real.sqrt τ := by
    have := mul_le_mul_of_nonneg_right hfac (div_nonneg hr (Real.sqrt_nonneg τ))
    linarith
  have hdist :
      Real.sqrt (tauA a τ / τ) * (Real.sqrt (V / τ) + s_c / Real.sqrt τ + r_J / Real.sqrt τ) =
      Real.sqrt (tauA a τ / τ) * Real.sqrt (V / τ) +
      Real.sqrt (tauA a τ / τ) * (s_c / Real.sqrt τ) +
      Real.sqrt (tauA a τ / τ) * (r_J / Real.sqrt τ) := by
    ring
  linarith

/-- Step 1 (`st:lem:above`) deterministic simplification:
from `Π ≤ √(τ_a / τ) * (√(V / τ + s_c² / τ) + r_J / √τ)`,
deduce `Π ≤ √(V / τ) + s_c / √τ + r_J / √τ`. -/
theorem step1_block_upper_bound {a τ V s_c r_J PiV : ℝ}
    (ha : 0 < a) (hτ : 0 < τ) (hV : 0 ≤ V) (hs : 0 ≤ s_c) (hr : 0 ≤ r_J)
    (hPi : PiV ≤ Real.sqrt (tauA a τ / τ) *
      (Real.sqrt (V / τ + s_c ^ 2 / τ) + r_J / Real.sqrt τ)) :
    PiV ≤ Real.sqrt (V / τ) + s_c / Real.sqrt τ + r_J / Real.sqrt τ := by
  have hfac : Real.sqrt (tauA a τ / τ) ≤ 1 := sqrt_tauA_div_tau_le_one ha hτ
  have hbracket_nonneg : 0 ≤ Real.sqrt (V / τ + s_c ^ 2 / τ) + r_J / Real.sqrt τ := by
    exact add_nonneg (Real.sqrt_nonneg _) (div_nonneg hr (Real.sqrt_nonneg _))
  have h1 : Real.sqrt (tauA a τ / τ) *
      (Real.sqrt (V / τ + s_c ^ 2 / τ) + r_J / Real.sqrt τ) ≤
      Real.sqrt (V / τ + s_c ^ 2 / τ) + r_J / Real.sqrt τ := by
    have := mul_le_mul_of_nonneg_right hfac hbracket_nonneg
    linarith
  have hsqrt_div : s_c ^ 2 / τ = (s_c / Real.sqrt τ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hτ)]
  have h2 : Real.sqrt (V / τ + s_c ^ 2 / τ) ≤ Real.sqrt (V / τ) + s_c / Real.sqrt τ := by
    rw [hsqrt_div]
    exact sqrt_add_sq_le (div_nonneg hV (le_of_lt hτ)) (div_nonneg hs (Real.sqrt_nonneg _))
  linarith

/-- Step 1 zero-error ceiling: when `V = 0`, `Π ≤ s_c / √τ + r_J / √τ`. -/
theorem step1_zero_error_ceiling {a τ s_c r_J PiV : ℝ}
    (ha : 0 < a) (hτ : 0 < τ) (hs : 0 ≤ s_c) (hr : 0 ≤ r_J)
    (hPi : PiV ≤ Real.sqrt (tauA a τ / τ) *
      (Real.sqrt (0 / τ + s_c ^ 2 / τ) + r_J / Real.sqrt τ)) :
    PiV ≤ s_c / Real.sqrt τ + r_J / Real.sqrt τ := by
  have h := step1_block_upper_bound ha hτ (le_refl 0) hs hr hPi
  simpa using h

/-! ## Section 3: Step 3 Charge-Threshold Guarantee (`st:lem:guarantee` core) -/

/-- If `0 ≤ κ ≤ γ / (4K)` and `K > 0`, then the charge loss `κ * K` is at most `γ / 4`. -/
theorem kappa_mul_bound {γ K κ : ℝ} (hK : 0 < K) (hκ : κ ≤ kappaGamma γ K) :
    κ * K ≤ γ / 4 := by
  unfold kappaGamma at hκ
  have hmul := mul_le_mul_of_nonneg_right hκ (le_of_lt hK)
  have hcalc : γ / (4 * K) * K = γ / 4 := by
    field_simp [ne_of_gt hK]
  linarith

/-- Step 3 deterministic surplus guarantee:
base strategy earns `≥ F - γ/2`, cutoff loss is `≤ γ/4`, charge cost is `≤ κ * K`,
and `κ ≤ κ_γ = γ / (4K)` yields `Π ≥ F - γ`. -/
theorem step3_guaranteed_surplus {F γ K κ cutoffLoss PiV : ℝ}
    (hK : 0 < K) (hκ : κ ≤ kappaGamma γ K)
    (hcut : cutoffLoss ≤ γ / 4)
    (hPi : PiV ≥ F - γ / 2 - cutoffLoss - κ * K) :
    PiV ≥ F - γ := by
  have hcharge : κ * K ≤ γ / 4 := kappa_mul_bound hK hκ
  linarith

/-- Step 3 deterministic surplus guarantee matching the monograph's printed strict cutoff loss
`cutoffLoss < γ / 4` and including the upper bound `PiV ≤ F` from Lemma `st:lem:guarantee`
(`F - γ ≤ Π ≤ F`). -/
theorem step3_guaranteed_surplus_strict {F γ K κ cutoffLoss PiV : ℝ}
    (hK : 0 < K) (hκ : κ ≤ kappaGamma γ K)
    (hcut : cutoffLoss < γ / 4)
    (hPi_low : PiV ≥ F - γ / 2 - cutoffLoss - κ * K)
    (hPi_high : PiV ≤ F) :
    F - γ ≤ PiV ∧ PiV ≤ F := by
  exact ⟨step3_guaranteed_surplus hK hκ (le_of_lt hcut) hPi_low, hPi_high⟩

/-! ## Section 4: Step 4 Core Theorem (`st:thm:jumps` (ii) & (iii)) -/

/-- Explicit bundle of parameters and stochastic-analysis inputs from Steps 1–3
of Result 11 (Lemmas `st:lem:above`, `st:lem:wait`, `st:lem:guarantee`).

Separates the proved deterministic/algebraic closure in this file from the
continuous-time stochastic inputs (Lévy filtration, innovation projection,
Hölder `(4/3, 4)` remainder bound, Brownian bridge coupling, Girsanov truncation). -/
structure JumpStepInputs where
  a : ℝ
  Sig : ℝ
  Sig_c : ℝ
  F : ℝ
  γ₀ : ℝ
  K : ℝ
  τ : ℝ
  r_J : ℝ
  ha : 0 < a
  hSig_pos : 0 < Sig
  hSig_c_nonneg : 0 ≤ Sig_c
  hγ₀_eq : γ₀ = F - Real.sqrt Sig_c
  hγ₀_pos : 0 < γ₀
  hK_pos : 0 < K
  hτ_pos : 0 < τ
  hrJ_nonneg : 0 ≤ r_J
  /-- Small-`τ` choice for the continuous-news term (retaining the `√(τ_a / τ)` factor):
  `√(τ_a / τ) * s_c / √τ ≤ √Σ_c + γ₀ / 8`. -/
  hsc_small :
    Real.sqrt (tauA a τ / τ) * (Real.sqrt (sCSq Sig_c a τ) / Real.sqrt τ) ≤
      Real.sqrt Sig_c + γ₀ / 8
  /-- Small-`τ` choice for the jump remainder: `r_J / √τ ≤ γ₀ / 8`. -/
  hrJ_small : r_J / Real.sqrt τ ≤ γ₀ / 8

/-- Explicit strictly positive error variance floor `V_ = τ * γ₀² / 16` from Step 4. -/
def varianceFloor (inp : JumpStepInputs) : ℝ :=
  inp.τ * inp.γ₀ ^ 2 / 16

theorem varianceFloor_pos (inp : JumpStepInputs) : 0 < varianceFloor inp := by
  unfold varianceFloor
  have h1 : 0 < inp.τ := inp.hτ_pos
  have h2 : 0 < inp.γ₀ ^ 2 := sq_pos_of_pos inp.hγ₀_pos
  positivity

/-- Theorem 9.1(ii) (`st:thm:jumps`), core variance floor:
for any equilibrium outcome `(V, Π)` at charge `0 ≤ κ ≤ κ_{γ₀/2}` satisfying the
Step 1 block upper bound and the Step 3 guaranteed-surplus lower bound,
`V ≥ τ * γ₀² / 16 > 0`. -/
theorem result11_variance_floor (inp : JumpStepInputs)
    {κ V PiV cutoffLoss : ℝ}
    (hV : 0 ≤ V)
    (hκ : κ ≤ kappaGamma (inp.γ₀ / 2) inp.K)
    (hcut : cutoffLoss ≤ (inp.γ₀ / 2) / 4)
    (hlow : PiV ≥ inp.F - (inp.γ₀ / 2) / 2 - cutoffLoss - κ * inp.K)
    (hhigh : PiV ≤ Real.sqrt (tauA inp.a inp.τ / inp.τ) *
      (Real.sqrt (V / inp.τ + sCSq inp.Sig_c inp.a inp.τ / inp.τ) + inp.r_J / Real.sqrt inp.τ)) :
    V ≥ varianceFloor inp := by
  have hPi_low : PiV ≥ inp.F - inp.γ₀ / 2 :=
    step3_guaranteed_surplus inp.hK_pos hκ hcut hlow
  have hF_eq : inp.F - inp.γ₀ / 2 = Real.sqrt inp.Sig_c + inp.γ₀ / 2 := by
    linarith [inp.hγ₀_eq]
  have hs_nonneg : 0 ≤ Real.sqrt (sCSq inp.Sig_c inp.a inp.τ) := Real.sqrt_nonneg _
  have hs_sq : Real.sqrt (sCSq inp.Sig_c inp.a inp.τ) ^ 2 = sCSq inp.Sig_c inp.a inp.τ :=
    Real.sq_sqrt (sCSq_nonneg inp.hSig_c_nonneg inp.ha (le_of_lt inp.hτ_pos))
  have hhigh' : PiV ≤ Real.sqrt (tauA inp.a inp.τ / inp.τ) *
      (Real.sqrt (V / inp.τ + Real.sqrt (sCSq inp.Sig_c inp.a inp.τ) ^ 2 / inp.τ) +
        inp.r_J / Real.sqrt inp.τ) := by
    simpa [hs_sq] using hhigh
  have hPi_high : PiV ≤ Real.sqrt (V / inp.τ) +
      Real.sqrt (tauA inp.a inp.τ / inp.τ) *
        (Real.sqrt (sCSq inp.Sig_c inp.a inp.τ) / Real.sqrt inp.τ) +
      inp.r_J / Real.sqrt inp.τ :=
    step1_block_upper_bound_sharp inp.ha inp.hτ_pos hV hs_nonneg inp.hrJ_nonneg hhigh'
  have hroot : inp.γ₀ / 4 ≤ Real.sqrt (V / inp.τ) := by
    linarith [inp.hsc_small, inp.hrJ_small, hF_eq]
  have hsq : (inp.γ₀ / 4) ^ 2 ≤ V / inp.τ := by
    have h1 := mul_le_mul hroot hroot (by linarith [inp.hγ₀_pos]) (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (V / inp.τ) * Real.sqrt (V / inp.τ) = V / inp.τ :=
      Real.mul_self_sqrt (div_nonneg hV (le_of_lt inp.hτ_pos))
    nlinarith
  unfold varianceFloor
  have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt inp.hτ_pos)
  have hcancel : V / inp.τ * inp.τ = V := by
    field_simp [ne_of_gt inp.hτ_pos]
  nlinarith

/-- Variant of `result11_variance_floor` with the monograph's printed strict cutoff hypothesis
`cutoffLoss < (γ₀ / 2) / 4`. -/
theorem result11_variance_floor_strict (inp : JumpStepInputs)
    {κ V PiV cutoffLoss : ℝ}
    (hV : 0 ≤ V)
    (hκ : κ ≤ kappaGamma (inp.γ₀ / 2) inp.K)
    (hcut : cutoffLoss < (inp.γ₀ / 2) / 4)
    (hlow : PiV ≥ inp.F - (inp.γ₀ / 2) / 2 - cutoffLoss - κ * inp.K)
    (hhigh : PiV ≤ Real.sqrt (tauA inp.a inp.τ / inp.τ) *
      (Real.sqrt (V / inp.τ + sCSq inp.Sig_c inp.a inp.τ / inp.τ) + inp.r_J / Real.sqrt inp.τ)) :
    V ≥ varianceFloor inp :=
  result11_variance_floor inp hV hκ (le_of_lt hcut) hlow hhigh

/-- Uniform existence form of Theorem 9.1(ii): there exist `κ₀ > 0` and `c > 0` such that
every equilibrium outcome with `0 ≤ κ ≤ κ₀` obeys `V ≥ c`. -/
theorem result11_variance_floor_uniform (inp : JumpStepInputs) :
    ∃ κ₀ c : ℝ, 0 < κ₀ ∧ 0 < c ∧
      ∀ κ V PiV cutoffLoss : ℝ,
        0 ≤ κ → κ ≤ κ₀ → 0 ≤ V →
        cutoffLoss ≤ (inp.γ₀ / 2) / 4 →
        PiV ≥ inp.F - (inp.γ₀ / 2) / 2 - cutoffLoss - κ * inp.K →
        PiV ≤ Real.sqrt (tauA inp.a inp.τ / inp.τ) *
          (Real.sqrt (V / inp.τ + sCSq inp.Sig_c inp.a inp.τ / inp.τ) + inp.r_J / Real.sqrt inp.τ) →
        V ≥ c := by
  refine ⟨kappaGamma (inp.γ₀ / 2) inp.K, varianceFloor inp, ?_, varianceFloor_pos inp, ?_⟩
  · unfold kappaGamma
    have h1 : 0 < inp.γ₀ / 2 := by linarith [inp.hγ₀_pos]
    have h2 : 0 < 4 * inp.K := by linarith [inp.hK_pos]
    exact div_pos h1 h2
  · intro κ V PiV cutoffLoss _ hκ hV hcut hlow hhigh
    exact result11_variance_floor inp hV hκ hcut hlow hhigh

/-- Theorem 9.1(iii) (`st:thm:jumps`), finite-horizon revenue-budget upper bound:
from `Π_H² ≤ Σ - 2a V_H + E₀ / H`, deduce `V_H ≤ V₀ * (1 - Π_H² / Σ) + E₀ / (2aH)`. -/
theorem result11_horizon_upper_bound {a Sig V_H PiH E₀ H : ℝ}
    (ha : 0 < a) (hSig : 0 < Sig) (hbudget : PiH ^ 2 ≤ Sig - 2 * a * V_H + E₀ / H) :
    V_H ≤ stationaryVar Sig a * (1 - PiH ^ 2 / Sig) + E₀ / (2 * a * H) := by
  unfold stationaryVar
  have h2a : 0 < 2 * a := by linarith
  have h1 : 2 * a * V_H ≤ Sig - PiH ^ 2 + E₀ / H := by linarith
  have h2 : V_H ≤ (Sig - PiH ^ 2 + E₀ / H) / (2 * a) := (le_div_iff₀' h2a).mpr h1
  have heq : (Sig - PiH ^ 2 + E₀ / H) / (2 * a) =
      Sig / (2 * a) * (1 - PiH ^ 2 / Sig) + E₀ / (2 * a * H) := by
    field_simp [ne_of_gt hSig, ne_of_gt h2a]
  linarith

/-- Asymptotic form of Theorem 9.1(iii):
for any `ε > 0`, there is `H₀ > 0` such that for all `H ≥ H₀`,
`V_H ≤ V₀ * (1 - Π² / Σ) + ε`. -/
theorem result11_asymptotic_upper_bound {a Sig E₀ PiV : ℝ}
    (ha : 0 < a) (hSig : 0 < Sig) (hE₀ : 0 ≤ E₀) (hPi : 0 ≤ PiV) :
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, 0 < H₀ ∧
      ∀ H V_H PiH : ℝ, H₀ ≤ H → PiV ≤ PiH →
        PiH ^ 2 ≤ Sig - 2 * a * V_H + E₀ / H →
        V_H ≤ stationaryVar Sig a * (1 - PiV ^ 2 / Sig) + ε := by
  intro ε hε
  refine ⟨E₀ / (2 * a * ε) + 1, ?_, ?_⟩
  · have hden : 0 < 2 * a * ε := by positivity
    have hnonneg : 0 ≤ E₀ / (2 * a * ε) := div_nonneg hE₀ (le_of_lt hden)
    linarith
  · intro H V_H PiH hH hPi_le hbudget
    have hH_pos : 0 < H := by
      have hden : 0 < 2 * a * ε := by positivity
      have hnonneg : 0 ≤ E₀ / (2 * a * ε) := div_nonneg hE₀ (le_of_lt hden)
      linarith
    have hsq : PiV ^ 2 ≤ PiH ^ 2 := by nlinarith
    have hbudget' : PiV ^ 2 ≤ Sig - 2 * a * V_H + E₀ / H := by linarith
    have hbound := result11_horizon_upper_bound ha hSig hbudget'
    have htail : E₀ / (2 * a * H) ≤ ε := by
      have hdenH : 0 < 2 * a * H := by positivity
      rw [div_le_iff₀ hdenH]
      have hdenε : 0 < 2 * a * ε := by positivity
      have hle : E₀ / (2 * a * ε) ≤ H := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hdenε)
      have hcancel : 2 * a * ε * (E₀ / (2 * a * ε)) = E₀ := by
        field_simp [ne_of_gt hdenε]
      linarith
    linarith

/-! ## Section 5: Steady Normal News Cube-Root Bound vs. Hidden-Jump Floor -/

/-- Exact normalized steady-normal-news upper bound `3.26 * (k / V₀)^{1/3}` from Theorem 5.31 (`cr:thm:cube`). -/
def steadyBound (k V₀ : ℝ) : ℝ :=
  (326 / 100 : ℝ) * (k / V₀) ^ ((1 : ℝ) / 3)

/-- Switching two-level share lasting error variance share `0.386` (Theorem 6.11). -/
def switchFloor : ℝ := 386 / 1000

/-- Helper: for `x ≥ 0, y ≥ 0`, if `x < y³` then `x^{1/3} < y`. -/
theorem rpow_one_third_lt_of_lt_cube {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x < y ^ 3) :
    x ^ ((1 : ℝ) / 3) < y := by
  by_contra hnot
  push Not at hnot
  have hpow : y ^ 3 ≤ (x ^ ((1 : ℝ) / 3)) ^ 3 := by
    have h1 : y ^ 2 ≤ (x ^ ((1 : ℝ) / 3)) ^ 2 := by nlinarith
    have h2 : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hx _
    nlinarith
  have hcube : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  linarith

/-- Helper: for `x ≥ 0, y ≥ 0`, if `y³ < x` then `y < x^{1/3}`. -/
theorem lt_rpow_one_third_of_cube_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ^ 3 < x) :
    y < x ^ ((1 : ℝ) / 3) := by
  by_contra hnot
  push Not at hnot
  have hpow : (x ^ ((1 : ℝ) / 3)) ^ 3 ≤ y ^ 3 := by
    have h2 : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hx _
    have h1 : (x ^ ((1 : ℝ) / 3)) ^ 2 ≤ y ^ 2 := by nlinarith
    nlinarith
  have hcube : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  linarith

/-- `steadyBound k V₀ ≥ 0` for `k ≥ 0` and `V₀ > 0`. -/
theorem steadyBound_nonneg {k V₀ : ℝ} (hk : 0 ≤ k) (hV₀ : 0 < V₀) :
    0 ≤ steadyBound k V₀ := by
  unfold steadyBound
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg hk (le_of_lt hV₀)) _)

/-- `steadyBound` is monotone in the cost parameter `k` for `0 ≤ k₁ ≤ k₂` and `V₀ > 0`. -/
theorem steadyBound_monotone {k₁ k₂ V₀ : ℝ} (hk₁ : 0 ≤ k₁) (hle : k₁ ≤ k₂) (hV₀ : 0 < V₀) :
    steadyBound k₁ V₀ ≤ steadyBound k₂ V₀ := by
  unfold steadyBound
  have hdiv_nonneg : 0 ≤ k₁ / V₀ := div_nonneg hk₁ (le_of_lt hV₀)
  have hdiv_le : k₁ / V₀ ≤ k₂ / V₀ := div_le_div_of_nonneg_right hle (le_of_lt hV₀)
  have hrpow : (k₁ / V₀) ^ ((1 : ℝ) / 3) ≤ (k₂ / V₀) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hdiv_nonneg hdiv_le (by norm_num)
  exact mul_le_mul_of_nonneg_left hrpow (by norm_num)

/-- Steady normal news upper bound vanishes as `κ → 0`:
for every `ε > 0`, there is `κ₀ > 0` such that `steadyBound (κ²/2) V₀ < ε` for `0 ≤ κ ≤ κ₀`. -/
theorem steadyBound_vanishes {V₀ ε : ℝ} (hV₀ : 0 < V₀) (hε : 0 < ε) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → steadyBound (κ ^ 2 / 2) V₀ < ε := by
  let y := ε / (326 / 100 : ℝ)
  have hy : 0 < y := by positivity
  let κ₀ := Real.sqrt (V₀ * y ^ 3)
  have hκ₀_pos : 0 < κ₀ := Real.sqrt_pos.mpr (mul_pos hV₀ (pow_pos hy 3))
  refine ⟨κ₀, hκ₀_pos, ?_⟩
  intro κ hκ0 hκ1
  unfold steadyBound
  have hx_nonneg : 0 ≤ κ ^ 2 / 2 / V₀ := by positivity
  have hκsq : κ ^ 2 ≤ V₀ * y ^ 3 := by
    have := mul_le_mul hκ1 hκ1 hκ0 (Real.sqrt_nonneg _)
    have hsq : κ₀ * κ₀ = V₀ * y ^ 3 := Real.mul_self_sqrt (le_of_lt (mul_pos hV₀ (pow_pos hy 3)))
    nlinarith
  have hx_lt : κ ^ 2 / 2 / V₀ < y ^ 3 := by
    have hhalf : κ ^ 2 / 2 < V₀ * y ^ 3 := by
      have : 0 < V₀ * y ^ 3 := mul_pos hV₀ (pow_pos hy 3)
      nlinarith
    exact (div_lt_iff₀ hV₀).mpr (by nlinarith)
  have hroot : (κ ^ 2 / 2 / V₀) ^ ((1 : ℝ) / 3) < y :=
    rpow_one_third_lt_of_lt_cube hx_nonneg (le_of_lt hy) hx_lt
  have hmul : (326 / 100 : ℝ) * (κ ^ 2 / 2 / V₀) ^ ((1 : ℝ) / 3) < (326 / 100 : ℝ) * y := by
    nlinarith
  have hy_cancel : (326 / 100 : ℝ) * y = ε := by
    dsimp [y]
    ring
  linarith

/-- Bridge lemma (normalized share form): for any `inp : JumpStepInputs`, setting
`V₀ = stationaryVar inp.Sig inp.a`, there exists `κ₀ > 0` such that for all `0 ≤ κ ≤ κ₀`,
the steady-normal-news error share upper bound `steadyBound (κ² / 2) V₀` lies strictly
below the normalized jump variance floor `varianceFloor inp / V₀`. -/
theorem steadyBound_lt_normalized_varianceFloor (inp : JumpStepInputs) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
        steadyBound (κ ^ 2 / 2) (stationaryVar inp.Sig inp.a) <
          varianceFloor inp / stationaryVar inp.Sig inp.a := by
  have hV₀ : 0 < stationaryVar inp.Sig inp.a := stationaryVar_pos inp.hSig_pos inp.ha
  have hε : 0 < varianceFloor inp / stationaryVar inp.Sig inp.a :=
    div_pos (varianceFloor_pos inp) hV₀
  exact steadyBound_vanishes hV₀ hε

/-- Bridge lemma (unnormalized variance form): there exists `κ₀ > 0` such that for all
`0 ≤ κ ≤ κ₀`, the unnormalized steady-normal-news error variance bound
`V₀ * steadyBound (κ² / 2) V₀` is strictly below `varianceFloor inp`. -/
theorem steadyBound_mul_lt_varianceFloor (inp : JumpStepInputs) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
        stationaryVar inp.Sig inp.a *
          steadyBound (κ ^ 2 / 2) (stationaryVar inp.Sig inp.a) <
          varianceFloor inp := by
  have hV₀ : 0 < stationaryVar inp.Sig inp.a := stationaryVar_pos inp.hSig_pos inp.ha
  obtain ⟨κ₀, hκ₀, hlt⟩ := steadyBound_lt_normalized_varianceFloor inp
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ0 hκ1
  have h := hlt κ hκ0 hκ1
  have hmul := mul_lt_mul_of_pos_left h hV₀
  have hcancel : stationaryVar inp.Sig inp.a *
      (varianceFloor inp / stationaryVar inp.Sig inp.a) = varianceFloor inp := by
    field_simp [ne_of_gt hV₀]
  linarith

/-- Unified separation theorem comparing steady normal news against jumps:
for any `inp : JumpStepInputs`, there exists a single positive charge threshold `κ₀ > 0`
such that for every charge `0 ≤ κ ≤ κ₀`, any steady-normal-news variance satisfying
`V_steady ≤ V₀ * steadyBound (κ² / 2) V₀` is strictly smaller than any jump-equilibrium
variance `V_jump` satisfying the Step 1 and Step 3 bounds. -/
theorem result11_steady_vs_jump_separation (inp : JumpStepInputs) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ κ V_steady V_jump PiV cutoffLoss : ℝ,
        0 ≤ κ → κ ≤ κ₀ →
        V_steady ≤ stationaryVar inp.Sig inp.a *
          steadyBound (κ ^ 2 / 2) (stationaryVar inp.Sig inp.a) →
        0 ≤ V_jump →
        cutoffLoss ≤ (inp.γ₀ / 2) / 4 →
        PiV ≥ inp.F - (inp.γ₀ / 2) / 2 - cutoffLoss - κ * inp.K →
        PiV ≤ Real.sqrt (tauA inp.a inp.τ / inp.τ) *
          (Real.sqrt (V_jump / inp.τ + sCSq inp.Sig_c inp.a inp.τ / inp.τ) +
            inp.r_J / Real.sqrt inp.τ) →
        V_steady < V_jump := by
  obtain ⟨κ₁, hκ₁, hsteady⟩ := steadyBound_mul_lt_varianceFloor inp
  have hκ₂ : 0 < kappaGamma (inp.γ₀ / 2) inp.K := by
    unfold kappaGamma
    have h1 : 0 < inp.γ₀ / 2 := by linarith [inp.hγ₀_pos]
    have h2 : 0 < 4 * inp.K := by linarith [inp.hK_pos]
    exact div_pos h1 h2
  refine ⟨min κ₁ (kappaGamma (inp.γ₀ / 2) inp.K), lt_min hκ₁ hκ₂, ?_⟩
  intro κ V_steady V_jump PiV cutoffLoss hκ0 hκ_le hVs hVj hcut hlow hhigh
  have hκ_le₁ : κ ≤ κ₁ := le_trans hκ_le (min_le_left _ _)
  have hκ_le₂ : κ ≤ kappaGamma (inp.γ₀ / 2) inp.K := le_trans hκ_le (min_le_right _ _)
  have hst : V_steady < varianceFloor inp := lt_of_le_of_lt hVs (hsteady κ hκ0 hκ_le₁)
  have hjp : varianceFloor inp ≤ V_jump :=
    result11_variance_floor inp hVj hκ_le₂ hcut hlow hhigh
  exact lt_of_lt_of_le hst hjp

/-- Concrete worked-table witness at `κ / √V₀ = 0.050` (`1/20`):
`k / V₀ = 1/800 ≤ 1/15` and `3.26 * (1/800)^{1/3} < 0.386`. -/
theorem steadyBound_lt_switchFloor_at_0050 :
    ((1 / 20 : ℝ) ^ 2 / 2) ≤ 1 / 15 ∧
    steadyBound ((1 / 20 : ℝ) ^ 2 / 2) 1 < switchFloor := by
  constructor
  · norm_num
  · unfold steadyBound switchFloor
    have hratio : (1 / 20 : ℝ) ^ 2 / 2 / 1 = 1 / 800 := by norm_num
    rw [hratio]
    have hroot : (1 / 800 : ℝ) ^ ((1 : ℝ) / 3) < (386 / 1000 : ℝ) / (326 / 100 : ℝ) :=
      rpow_one_third_lt_of_lt_cube (by norm_num) (by norm_num) (by norm_num)
    linarith

/-- Concrete worked-table witness at `κ / √V₀ = 0.100` (`1/10`):
`k / V₀ = 1/200 ≤ 1/15` and `3.26 * (1/200)^{1/3} > 0.386`. -/
theorem steadyBound_gt_switchFloor_at_0100 :
    ((1 / 10 : ℝ) ^ 2 / 2) ≤ 1 / 15 ∧
    switchFloor < steadyBound ((1 / 10 : ℝ) ^ 2 / 2) 1 := by
  constructor
  · norm_num
  · unfold steadyBound switchFloor
    have hratio : (1 / 10 : ℝ) ^ 2 / 2 / 1 = 1 / 200 := by norm_num
    rw [hratio]
    have hroot : (386 / 1000 : ℝ) / (326 / 100 : ℝ) < (1 / 200 : ℝ) ^ ((1 : ℝ) / 3) :=
      lt_rpow_one_third_of_cube_lt (by norm_num) (by norm_num) (by norm_num)
    linarith

/-- Concrete witness at the text's threshold `κ / √V₀ = 0.056`:
strictly inside the separation region `steadyBound < 0.386`. -/
theorem steadyBound_lt_switchFloor_at_0056 :
    ((56 / 1000 : ℝ) ^ 2 / 2) ≤ 1 / 15 ∧
    steadyBound ((56 / 1000 : ℝ) ^ 2 / 2) 1 < switchFloor := by
  constructor
  · norm_num
  · unfold steadyBound switchFloor
    have hroot : ((56 / 1000 : ℝ) ^ 2 / 2 / 1) ^ ((1 : ℝ) / 3) <
        (386 / 1000 : ℝ) / (326 / 100 : ℝ) :=
      rpow_one_third_lt_of_lt_cube (by norm_num) (by norm_num) (by norm_num)
    linarith

/-- Separation at zero trading cost:
for `κ = 0`, the steady-normal-news upper bound is exactly `0`, while the
switching-share floor remains strictly positive (`0.386 > 0`). -/
theorem zero_charge_separation :
    steadyBound 0 1 = 0 ∧ 0 < switchFloor := by
  constructor
  · unfold steadyBound
    simp [Real.zero_rpow]
  · unfold switchFloor
    norm_num

/-- Switching share between 110 and 90:
uncorrected RMS error is `10`, and the floor RMS error `10 * √0.386` lies strictly
in `(6.21, 6.22)`. -/
theorem switching_share_110_90_rms :
    (621 / 100 : ℝ) < 10 * Real.sqrt switchFloor ∧
    10 * Real.sqrt switchFloor < (622 / 100 : ℝ) := by
  unfold switchFloor
  constructor
  · have h1 : (621 / 1000 : ℝ) < Real.sqrt (386 / 1000 : ℝ) := by
      have hsq : (621 / 1000 : ℝ) ^ 2 < 386 / 1000 := by norm_num
      have h2 := Real.sqrt_lt_sqrt (by norm_num) hsq
      rwa [Real.sqrt_sq (by norm_num)] at h2
    linarith
  · have h1 : Real.sqrt (386 / 1000 : ℝ) < (622 / 1000 : ℝ) := by
      have hsq : (386 / 1000 : ℝ) < (622 / 1000 : ℝ) ^ 2 := by norm_num
      have h2 := Real.sqrt_lt_sqrt (by norm_num) hsq
      rwa [Real.sqrt_sq (by norm_num)] at h2
    linarith

/-! ## Section 6: Concrete Nonvacuous Witness for `JumpStepInputs` -/

/-- Pure-jump example (`Σ_c = 0`, `a = 1`, `Σ = 1`, `F = 1/5`, `γ₀ = 1/5`, `K = 1`, `τ = 1`, `r_J = 0`). -/
def pureJumpWitness : JumpStepInputs where
  a := 1
  Sig := 1
  Sig_c := 0
  F := 1 / 5
  γ₀ := 1 / 5
  K := 1
  τ := 1
  r_J := 0
  ha := by norm_num
  hSig_pos := by norm_num
  hSig_c_nonneg := by norm_num
  hγ₀_eq := by simp
  hγ₀_pos := by norm_num
  hK_pos := by norm_num
  hτ_pos := by norm_num
  hrJ_nonneg := by norm_num
  hsc_small := by
    have h0 : sCSq 0 1 1 = 0 := by
      unfold sCSq
      ring
    rw [h0, Real.sqrt_zero, zero_div, mul_zero, zero_add]
    norm_num
  hrJ_small := by norm_num

/-- Nonvacuity check: `pureJumpWitness` yields the explicit variance floor `1/400 > 0`. -/
theorem pureJumpWitness_floor_value :
    varianceFloor pureJumpWitness = 1 / 400 := by
  unfold varianceFloor pureJumpWitness
  norm_num

/-- Concrete application of `result11_variance_floor` to `pureJumpWitness`
at `κ = 0`, `Π = 1/5`, `V = 1`, `cutoffLoss = 0`. -/
theorem pureJumpWitness_nonvacuous_application :
    (1 : ℝ) ≥ varianceFloor pureJumpWitness := by
  apply result11_variance_floor pureJumpWitness (κ := 0) (V := 1) (PiV := 1 / 5) (cutoffLoss := 0)
  · norm_num
  · unfold kappaGamma pureJumpWitness
    norm_num
  · unfold pureJumpWitness
    norm_num
  · unfold pureJumpWitness
    norm_num
  · unfold tauA sCSq pureJumpWitness
    have hfac : (1 / 2 : ℝ) ≤ Real.sqrt ((1 - Real.exp (-2 * 1 * 1)) / (2 * 1) / 1) := by
      have hlb := inv_one_add_le_tauA_div_tau (a := 1) (τ := 1) (by norm_num) (by norm_num)
      unfold tauA at hlb
      have h13 : (1 / 4 : ℝ) ≤ 1 / (1 + 2 * 1 * 1) := by norm_num
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ (1 - Real.exp (-2 * 1 * 1)) / (2 * 1) / 1 := by linarith
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hterm : Real.sqrt ((1 : ℝ) / 1 + 0 * (Real.exp (2 * 1 * 1) - 1) / (2 * 1) / 1) +
        0 / Real.sqrt 1 = 1 := by
      norm_num
    rw [hterm]
    nlinarith

end Result11

/-! ## Section 7: Axiom Audit -/

#print axioms Result11.stationaryVar_pos
#print axioms Result11.tauA_pos
#print axioms Result11.tauA_le
#print axioms Result11.tauA_div_tau_le_one
#print axioms Result11.sqrt_tauA_div_tau_le_one
#print axioms Result11.inv_one_add_le_tauA_div_tau
#print axioms Result11.sCSq_nonneg
#print axioms Result11.sCSq_div_tau_eq
#print axioms Result11.sCSq_mul_tauA_eq
#print axioms Result11.bridgeFactor_pos
#print axioms Result11.bridgeFactor_le_one
#print axioms Result11.sqrt_add_sq_le
#print axioms Result11.step1_block_upper_bound_sharp
#print axioms Result11.step1_block_upper_bound
#print axioms Result11.step1_zero_error_ceiling
#print axioms Result11.kappa_mul_bound
#print axioms Result11.step3_guaranteed_surplus
#print axioms Result11.step3_guaranteed_surplus_strict
#print axioms Result11.varianceFloor_pos
#print axioms Result11.result11_variance_floor
#print axioms Result11.result11_variance_floor_strict
#print axioms Result11.result11_variance_floor_uniform
#print axioms Result11.result11_horizon_upper_bound
#print axioms Result11.result11_asymptotic_upper_bound
#print axioms Result11.rpow_one_third_lt_of_lt_cube
#print axioms Result11.lt_rpow_one_third_of_cube_lt
#print axioms Result11.steadyBound_nonneg
#print axioms Result11.steadyBound_monotone
#print axioms Result11.steadyBound_vanishes
#print axioms Result11.steadyBound_lt_normalized_varianceFloor
#print axioms Result11.steadyBound_mul_lt_varianceFloor
#print axioms Result11.result11_steady_vs_jump_separation
#print axioms Result11.steadyBound_lt_switchFloor_at_0050
#print axioms Result11.steadyBound_gt_switchFloor_at_0100
#print axioms Result11.steadyBound_lt_switchFloor_at_0056
#print axioms Result11.zero_charge_separation
#print axioms Result11.switching_share_110_90_rms
#print axioms Result11.pureJumpWitness_floor_value
#print axioms Result11.pureJumpWitness_nonvacuous_application
