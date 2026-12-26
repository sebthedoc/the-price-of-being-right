/-
Result 1: The error settles at twice the correction cost (V = 2k)
Machine-checked formalization in Lean 4 (Mathlib v4.36.0).

Source:
  appendix_b_competition.tex (Appendix B, app:comp:sec):
    - Lemma B.1  (cl:lem:mmse)
    - Theorem B.2 (cl:thm:law)
    - Theorem B.3 (cl:thm:finite)
    - Proposition B.3 / cl:prop:exist
    - Proposition B.4 (cl:prop:costs)
    - Proposition B.5 / cl:prop:bill
  result-1-error-settles-at-twice-cost.txt

Honest scope documentation
----------------------------
Proved in FULL in Lean 4 (no sorry, no admit, no native_decide, no custom axioms):
  1. Pointwise and Hilbert-space (L²) quadratic payoff identities, completion of
     squares, strict optimality, and uniqueness of the best order rate y = μ - p
     and x = T (μ - p).
  2. Lemma B.1 (cl:lem:mmse):
       - I-MMSE running-average theorem: for any nonincreasing, nonnegative
         noncausal error function M with M(g) < M(0) for g > 0 and M(g) → M(0)
         as g ↓ 0, the causal average γ⁻¹ ∫₀^γ M(g) dg is continuous and strictly
         decreasing on [0, ∞) from M(0).
       - Rolling-average limit: V̂(s) ≤ 2 err_δ + 2 / (s² δ) implies V̂(s) → 0.
       - Unique root existence and strict monotonicity of MMSECurve via IVT.
  3. Theorem B.2 (cl:thm:law):
       - Exact Girsanov log-likelihood algebraic cancellation of the μ·p cross-terms.
       - Part (i): unique best order y = μ - p, revenue 𝒯V, trading cost 𝒯V/2,
         net unit profit V/2 - k at fixed capacity 𝒯.
       - Part (ii): for 2k < V₀, unique competitive equilibrium with V = 2k,
         𝒯 = σ_z s*(k) where V̂(s*) = 2k, zero net profit, noise volatility σ_z
         absent from V; for 2k ≥ V₀, unique equilibrium is 𝒯 = 0 (V = V₀);
         combined formula V = min(2k, V₀).
       - Part (iii): universal lower bound V ≥ 2k for ANY indexed collection of
         traders, ANY L² strategies, and ANY error process (any causal price rule),
         provided at least one trader hires deterministic fixed capacity T_j > 0
         and covers rent and trading costs.
       - Counterexample showing why deterministic capacity is needed (random T
         positively correlated with (μ-p)² can cover costs with V < 2k).
  4. Theorem B.3 (cl:thm:finite):
       - Deviation lower bound (cl:eq:dev) from the Girsanov/Pinsker/Cauchy-Schwarz
         inequality (given the Girsanov entropy bound as hypothesis).
       - Part (i): ‖x_i - T_i (μ-p)‖ ≤ θ(T_i) T_i √V and total payoff sandwich
         [½ V ∑ T_i (1 - θ(T_i)²), ½ V ∑ T_i].
       - Part (ii): exact finite-rival bound 0 ≤ 1 - 2k/V ≤ θ(1 + √θ)² via optimal
         ε = √θ.
       - Part (iii): θ(T_min) ≤ 2√2 μ̄ Γ √ℓ / (k N) (with exact σ_z cancellation),
         convergence V_N → 2k and 𝒯_N / σ_z → s* as N → ∞ (via continuous inverse
         of V̂ in MMSECurve.tendsto_of_tendsto_Vhat / thm_finite_iii_cap_tendsto).
       - Existence of near-equilibrium (cl:prop:exist): max unilateral gain
         ≤ ½ (μ̄⁴ ℓ / σ_z²) T_i³ by exact completion of squares.
  5. Proposition B.4 (cl:prop:costs):
       - Part (i): general convex cost ψ and Legendre conjugate ψ*, exact proof
         that ψ*(z) = z²/2 for ψ(y) = y²/2 recovering V = 2k.
       - Part (ii): general bill K(T) = χ + kT + (ϱ/2)T² gives
         V = 2k + 2√(2ϱχ), uniquely attained at T* = √(2χ/ϱ).
       - Part (iii): pace charge (ϱ/2)x² + x²/(2T) + fee χ gives
         V = 2(√k + √(ϱχ))².
       - Part (iv): partial information with orthogonal error V_j gives
         V = V_j + 2k.
       - Part (v): increasing continuous rent k(𝒯) with 2k(0) < V₀ gives unique
         𝒯* solving V̂(𝒯*/σ_z) = 2k(𝒯*) and V = 2k(𝒯*).
  6. Proposition B.5 (cl:prop:bill) — scaling & invariance:
       - V = 2k invariant to σ_z; capacity 𝒯 = σ_z s* and noise-trader loss
         2k σ_z s* scale linearly with σ_z; V scales proportionally with k and
         RMS error √V scales as √k.
  7. Concrete nonvacuous witnesses:
       - (i)  V₀ = 0.09 (30%), k = 0.00405 → V = 0.0081 (RMS 9%), and
              k = 0.01620 (4×) → V = 0.0324 (RMS 18%, 2×).
       - (ii) V₀ = 0.36 (60%), k = 0.00405 → same V = 0.0081 (RMS 9%), and
              doubling σ_z doubles 𝒯 and noise-trader loss leaving V unchanged.
       - (iii) V₀ = 0.09, k = 0.05 (≥ V₀/2) → no trade (𝒯 = 0, V = V₀ = 0.09).
       - Nonvacuous witness for the universal lower bound (iii) and finite-rival
         rate bound (B.3(ii)).

Continuous-time stochastic-process / filtering bridges (taken as explicit
hypotheses/structure fields, NOT derived from Brownian motion axioms here):
  - Identification of the weighted causal filtering error V = V̂(𝒯/σ_z) via the
    Girsanov likelihood ratio and Allinger-Mitter (1981, Theorem 1) innovations
    equivalence.
  - The Guo-Shamai-Verdú (2005) I-MMSE integral representation
    ∫₀^h mmse_causal(t; s) dt = γ⁻¹ ∫₀^γ M_h(g) dg and the nonincreasing mixture
    extension from 1_[0,h] to general w.
  - The Girsanov relative entropy bound Eφ - E'φ ≤ √(ℓ/(2σ_z²)) · 4μ̄ √V ‖δ‖.
  - The Itô bound ∫ w E G² dt ≤ Γ² implying k𝒯 ≤ σ_z Γ.
  - Duncan's theorem for mutual information I = ½ s*² V̂(s*).
-/

import Mathlib

namespace Result1

open Real Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! ## Section 0. Pointwise quadratic payoff identities -/

/-- Exact completion of squares for a trader with capacity `T ≠ 0`, order `x`,
and pricing error `e = μ - p`. -/
lemma pointwise_pay_eq {x e T : ℝ} (hT : T ≠ 0) :
    x * e - x ^ 2 / (2 * T) = T / 2 * e ^ 2 - (x - T * e) ^ 2 / (2 * T) := by
  field_simp
  ring

/-- Pointwise quadratic capacity bound: `x e - x²/(2T) ≤ (T/2) e²` for `T > 0`. -/
lemma pointwise_pay_le {x e T : ℝ} (hT : 0 < T) :
    x * e - x ^ 2 / (2 * T) ≤ T / 2 * e ^ 2 := by
  rw [pointwise_pay_eq hT.ne']
  have h : 0 ≤ (x - T * e) ^ 2 / (2 * T) := by positivity
  linarith

/-- Pointwise equality iff `x = T e`. -/
lemma pointwise_pay_eq_iff {x e T : ℝ} (hT : 0 < T) :
    x * e - x ^ 2 / (2 * T) = T / 2 * e ^ 2 ↔ x = T * e := by
  rw [pointwise_pay_eq hT.ne']
  have h2T : (0 : ℝ) < 2 * T := by positivity
  constructor
  · intro h
    have hsq : (x - T * e) ^ 2 / (2 * T) = 0 := by linarith
    have hsq0 : (x - T * e) ^ 2 = 0 := (div_eq_zero_iff.mp hsq).resolve_right h2T.ne'
    have := sq_eq_zero_iff.mp hsq0
    linarith
  · intro hx
    rw [hx]
    ring

/-- Unit-capacity completion of squares (`T = 1`). -/
lemma unit_pay_eq (y e : ℝ) :
    y * e - y ^ 2 / 2 = e ^ 2 / 2 - (y - e) ^ 2 / 2 := by
  ring

/-- Unit-capacity bound: `y e - y²/2 ≤ e²/2`. -/
lemma unit_pay_le (y e : ℝ) : y * e - y ^ 2 / 2 ≤ e ^ 2 / 2 := by
  rw [unit_pay_eq]
  nlinarith [sq_nonneg (y - e)]

/-- Unit-capacity equality iff `y = e`. -/
lemma unit_pay_eq_iff (y e : ℝ) :
    y * e - y ^ 2 / 2 = e ^ 2 / 2 ↔ y = e := by
  rw [unit_pay_eq]
  constructor
  · intro h
    have : (y - e) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp this]
  · intro hy; rw [hy]; ring

/-! ## Section 1. Hilbert-space (L²) variational payoff structure -/

section HilbertPayoff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unit-capacity payoff in the weighted `L²` space `H` with norm `‖f‖² = ∫ w E f² dt`. -/
def unitPay (k : ℝ) (e y : H) : ℝ :=
  ⟪y, e⟫ - ‖y‖ ^ 2 / 2 - k

/-- Exact completion of squares for unit-capacity payoff (equation `cl:eq:pay`). -/
lemma hilbert_unit_pay_eq (k : ℝ) (e y : H) :
    unitPay k e y = ‖e‖ ^ 2 / 2 - ‖y - e‖ ^ 2 / 2 - k := by
  unfold unitPay
  rw [norm_sub_sq_real]
  ring

/-- Upper bound: a unit of capacity earns at most `‖e‖² / 2 - k`. -/
lemma hilbert_unit_pay_le (k : ℝ) (e y : H) :
    unitPay k e y ≤ ‖e‖ ^ 2 / 2 - k := by
  rw [hilbert_unit_pay_eq]
  have h : 0 ≤ ‖y - e‖ ^ 2 / 2 := by positivity
  linarith

/-- Unique optimal order per unit of capacity: `y = e` (`μ - p`). -/
lemma hilbert_unit_pay_eq_iff (k : ℝ) (e y : H) :
    unitPay k e y = ‖e‖ ^ 2 / 2 - k ↔ y = e := by
  rw [hilbert_unit_pay_eq]
  constructor
  · intro h
    have hsq : ‖y - e‖ ^ 2 = 0 := by linarith
    have hn : ‖y - e‖ = 0 := sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  · intro hy
    rw [hy, sub_self, norm_zero]
    ring

/-- Payoff of a trader with deterministic capacity `T` and order strategy `x`. -/
def capPay (k T : ℝ) (e x : H) : ℝ :=
  ⟪x, e⟫ - ‖x‖ ^ 2 / (2 * T) - k * T

/-- Exact completion of squares for capacity `T ≠ 0`. -/
lemma hilbert_cap_pay_eq (k : ℝ) {T : ℝ} (hT : T ≠ 0) (e x : H) :
    capPay k T e x = T / 2 * ‖e‖ ^ 2 - ‖x - T • e‖ ^ 2 / (2 * T) - k * T := by
  unfold capPay
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- Quadratic capacity bound in `L²`: for `T > 0`, `capPay k T e x ≤ T * (‖e‖² / 2 - k)`. -/
lemma hilbert_cap_pay_le (k : ℝ) {T : ℝ} (hT : 0 < T) (e x : H) :
    capPay k T e x ≤ T * (‖e‖ ^ 2 / 2 - k) := by
  rw [hilbert_cap_pay_eq k hT.ne']
  have h : 0 ≤ ‖x - T • e‖ ^ 2 / (2 * T) := by positivity
  linarith

/-- Unique optimal order for capacity `T > 0`: `x = T • e`. -/
lemma hilbert_cap_pay_eq_iff (k : ℝ) {T : ℝ} (hT : 0 < T) (e x : H) :
    capPay k T e x = T * (‖e‖ ^ 2 / 2 - k) ↔ x = T • e := by
  rw [hilbert_cap_pay_eq k hT.ne']
  have h2T : (0 : ℝ) < 2 * T := by positivity
  constructor
  · intro h
    have hsq : ‖x - T • e‖ ^ 2 / (2 * T) = 0 := by linarith
    have hsq0 : ‖x - T • e‖ ^ 2 = 0 := (div_eq_zero_iff.mp hsq).resolve_right h2T.ne'
    have hn : ‖x - T • e‖ = 0 := sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  · intro hx
    rw [hx, sub_self, norm_zero]
    ring

/-- Revenue split for the optimal order `x = T • e`:
revenue is `T ‖e‖²`, trading cost is `T ‖e‖² / 2`, net profit is `T (‖e‖² / 2 - k)`. -/
lemma revenue_split (k T : ℝ) (hT : T ≠ 0) (e : H) :
    ⟪T • e, e⟫ = T * ‖e‖ ^ 2 ∧
    ‖T • e‖ ^ 2 / (2 * T) = T * ‖e‖ ^ 2 / 2 ∧
    capPay k T e (T • e) = T * (‖e‖ ^ 2 / 2 - k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_smul_left, real_inner_self_eq_norm_sq]; simp
  · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
  · rw [hilbert_cap_pay_eq k hT, sub_self, norm_zero]
    ring

end HilbertPayoff

/-! ## Section 2. Lemma B.1 (`cl:lem:mmse`) — I-MMSE running average & MMSE curve -/

/-- The causal running average `γ⁻¹ ∫₀^γ M(g) dg` appearing in Guo–Shamai–Verdú (2005). -/
def causalAvg (M : ℝ → ℝ) (γ : ℝ) : ℝ :=
  if γ = 0 then M 0 else γ⁻¹ * ∫ g in (0 : ℝ)..γ, M g

@[simp]
lemma causalAvg_zero (M : ℝ → ℝ) : causalAvg M 0 = M 0 := by
  simp [causalAvg]

/-- Lemma B.1 core (complete): if `M` is antitone on `[0, ∞)`, strictly below `M 0`
on `(0, ∞)`, and right-continuous at `0`, then `causalAvg M` is strictly decreasing
on `[0, ∞)`. -/
theorem causalAvg_strictAntiOn_of_tendsto {M : ℝ → ℝ}
    (hanti : AntitoneOn M (Ici 0))
    (hlt0 : ∀ g, 0 < g → M g < M 0)
    (htend0 : Tendsto M (nhdsWithin 0 (Ioi 0)) (nhds (M 0))) :
    StrictAntiOn (causalAvg M) (Ici 0) := by
  have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable M volume a b := by
    intro a b ha hb
    have hsub : uIcc a b ⊆ Ici 0 := fun x hx => le_trans (le_min ha hb) hx.1
    exact (hanti.mono hsub).intervalIntegrable
  have hM_le : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ g in a..b, M g ≤ (b - a) * M a := by
    intro a b ha hab
    have h1 : ∀ g ∈ Icc a b, M g ≤ M a := fun g hg => hanti ha (ha.trans hg.1) hg.1
    have h2 : ∫ g in a..b, M g ≤ ∫ _ in a..b, M a :=
      intervalIntegral.integral_mono_on hab (hint a b ha (ha.trans hab))
        intervalIntegrable_const h1
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h2
  have hM_ge : ∀ a b : ℝ, 0 ≤ a → a ≤ b → (b - a) * M b ≤ ∫ g in a..b, M g := by
    intro a b ha hab
    have h1 : ∀ g ∈ Icc a b, M b ≤ M g := fun g hg => hanti (ha.trans hg.1) (ha.trans hab) hg.2
    have h2 : ∫ _ in a..b, M b ≤ ∫ g in a..b, M g :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (hint a b ha (ha.trans hab)) h1
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h2
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hxpos
  · have hypos : 0 < y := hxy
    have hy2 : 0 < y / 2 := by linarith
    have hsplit : ∫ g in (0 : ℝ)..y, M g =
        (∫ g in (0 : ℝ)..(y / 2), M g) + ∫ g in (y / 2)..y, M g :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint 0 (y / 2) le_rfl hy2.le) (hint (y / 2) y hy2.le hypos.le)).symm
    have h1 : ∫ g in (0 : ℝ)..(y / 2), M g ≤ (y / 2 - 0) * M 0 :=
      hM_le 0 (y / 2) le_rfl hy2.le
    have h2 : ∫ g in (y / 2)..y, M g ≤ (y - y / 2) * M (y / 2) :=
      hM_le (y / 2) y hy2.le (by linarith)
    have h3 : M (y / 2) < M 0 := hlt0 (y / 2) hy2
    have hsum : ∫ g in (0 : ℝ)..y, M g < y * M 0 := by
      rw [hsplit]; nlinarith
    simp only [causalAvg, show y ≠ 0 from hypos.ne', ↓reduceIte]
    rw [inv_mul_lt_iff₀ hypos]
    exact hsum
  · have hypos : 0 < y := hxpos.trans hxy
    -- Since M x < M 0 and M g → M 0 as g ↓ 0, pick c ∈ (0, x) with M x < M c.
    have hev : ∀ᶠ g in nhdsWithin (0 : ℝ) (Ioi 0), M x < M g :=
      htend0.eventually (lt_mem_nhds (hlt0 x hxpos))
    have hmem : ∀ᶠ g in nhdsWithin (0 : ℝ) (Ioi 0), g ∈ Ioo (0 : ℝ) x :=
      inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hxpos)
    obtain ⟨c, hcI, hMc⟩ := (hmem.and hev).exists
    have hcpos : 0 < c := hcI.1
    have hcx : c < x := hcI.2
    have hsplit_x : ∫ g in (0 : ℝ)..x, M g =
        (∫ g in (0 : ℝ)..c, M g) + ∫ g in c..x, M g :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint 0 c le_rfl hcpos.le) (hint c x hcpos.le hxpos.le)).symm
    have hx_gt : x * M x < ∫ g in (0 : ℝ)..x, M g := by
      have a := hM_ge 0 c le_rfl hcpos.le
      have b := hM_ge c x hcpos.le hcx.le
      rw [hsplit_x]; nlinarith
    have hsplit_y : ∫ g in (0 : ℝ)..y, M g =
        (∫ g in (0 : ℝ)..x, M g) + ∫ g in x..y, M g :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint 0 x le_rfl hxpos.le) (hint x y hxpos.le hypos.le)).symm
    have htail : ∫ g in x..y, M g ≤ (y - x) * M x := hM_le x y hxpos.le hxy.le
    simp only [causalAvg, show x ≠ 0 from hxpos.ne', show y ≠ 0 from hypos.ne', ↓reduceIte]
    rw [inv_mul_lt_iff₀ hypos, ← mul_assoc, hsplit_y]
    have hxy_pos : 0 < y - x := by linarith
    have : x * (y * (x⁻¹ * ∫ g in (0 : ℝ)..x, M g)) = y * ∫ g in (0 : ℝ)..x, M g := by
      field_simp
    have hineq : x * ((∫ g in (0 : ℝ)..x, M g) + ∫ g in x..y, M g)
        < y * ∫ g in (0 : ℝ)..x, M g := by
      nlinarith
    nlinarith

/-- Continuity of `causalAvg M` on `[0, ∞)` when `M` is antitone and right-continuous at `0`. -/
theorem causalAvg_continuousOn {M : ℝ → ℝ}
    (hanti : AntitoneOn M (Ici 0))
    (htend0 : Tendsto M (nhdsWithin 0 (Ioi 0)) (nhds (M 0))) :
    ContinuousOn (causalAvg M) (Ici 0) := by
  have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable M volume a b := by
    intro a b ha hb
    have hsub : uIcc a b ⊆ Ici 0 := fun x hx => le_trans (le_min ha hb) hx.1
    exact (hanti.mono hsub).intervalIntegrable
  intro x hx
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hxpos
  · -- Right-continuity at 0: sandwich M γ ≤ causalAvg M γ ≤ M 0 on Ioi 0, then lift to Ici 0
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, causalAvg_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend0 tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      have hγpos : 0 < γ := hγ
      simp only [causalAvg, show γ ≠ 0 from hγpos.ne', ↓reduceIte]
      rw [le_inv_mul_iff₀ hγpos]
      have h1 : ∀ g ∈ Icc (0 : ℝ) γ, M γ ≤ M g := fun g hg => hanti hg.1 hγpos.le hg.2
      have h2 : ∫ _ in (0 : ℝ)..γ, M γ ≤ ∫ g in (0 : ℝ)..γ, M g :=
        intervalIntegral.integral_mono_on hγpos.le intervalIntegrable_const
          (hint 0 γ le_rfl hγpos.le) h1
      simpa [intervalIntegral.integral_const, smul_eq_mul] using h2
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      have hγpos : 0 < γ := hγ
      simp only [causalAvg, show γ ≠ 0 from hγpos.ne', ↓reduceIte]
      rw [inv_mul_le_iff₀ hγpos]
      have h1 : ∀ g ∈ Icc (0 : ℝ) γ, M g ≤ M 0 := fun g hg => hanti (mem_Ici.mpr le_rfl) hg.1 hg.1
      have h2 : ∫ g in (0 : ℝ)..γ, M g ≤ ∫ _ in (0 : ℝ)..γ, M 0 :=
        intervalIntegral.integral_mono_on hγpos.le (hint 0 γ le_rfl hγpos.le)
          intervalIntegrable_const h1
      simpa [intervalIntegral.integral_const, smul_eq_mul] using h2
  · -- Continuity at x > 0: primitive is continuous, γ⁻¹ is continuous at x ≠ 0
    have hprim : ContinuousOn (fun γ => γ⁻¹ * ∫ g in (0 : ℝ)..γ, M g) (Ioi 0) := by
      have hI : ContinuousOn (fun γ => ∫ g in (0 : ℝ)..γ, M g) (Ici 0) := by
        intro t ht
        have ht0 : 0 ≤ t := ht
        have hloc : ContinuousOn (fun γ => ∫ g in (0 : ℝ)..γ, M g) (Icc 0 (t + 1)) := by
          have h := intervalIntegral.continuousOn_primitive_interval'
            (hint 0 (t + 1) le_rfl (by linarith))
            (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
          rwa [uIcc_of_le (by linarith)] at h
        have hnhd : Icc (0 : ℝ) (t + 1) ∈ nhdsWithin t (Ici 0) := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Iio (t + 1), Iio_mem_nhds (by linarith), ?_⟩
          intro y hy; exact ⟨hy.2, hy.1.le⟩
        exact (hloc t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hnhd
      exact (continuousOn_inv₀.mono (fun y (hy : y ∈ Ioi (0 : ℝ)) => ne_of_gt hy)).mul
        (hI.mono Ioi_subset_Ici_self)
    have hEq : EqOn (causalAvg M) (fun γ => γ⁻¹ * ∫ g in (0 : ℝ)..γ, M g) (Ioi 0) := by
      intro γ hγ
      have hγpos : 0 < γ := hγ
      simp [causalAvg, hγpos.ne']
    have hcw : ContinuousWithinAt (causalAvg M) (Ioi 0) x :=
      ((hprim x hxpos).congr hEq (hEq hxpos))
    exact hcw.mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hxpos))

/-- Rolling-average limit argument from Lemma B.1: if for every `δ > 0` there is an
error `err δ` with `err δ → 0` as `δ ↓ 0` and `0 ≤ Vhat s ≤ 2 * err δ + 2 / (s² * δ)`
for all `s > 0`, then `Vhat s → 0` as `s → ∞`. -/
lemma tendsto_zero_of_rolling_bound {Vhat err : ℝ → ℝ}
    (hnonneg : ∀ s, 0 < s → 0 ≤ Vhat s)
    (herr : Tendsto err (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hbd : ∀ δ, 0 < δ → ∀ s, 0 < s → Vhat s ≤ 2 * err δ + 2 / (s ^ 2 * δ)) :
    Tendsto Vhat atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨η, hηpos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp herr (ε / 4) hε4
  set δ := η / 2
  have hδpos : 0 < δ := half_pos hηpos
  have herr_δ : dist (err δ) 0 < ε / 4 := by
    apply hη hδpos
    have hdist : dist δ 0 < η := by
      calc dist δ 0 = |δ - 0| := Real.dist_eq δ 0
        _ = δ := by rw [sub_zero]; exact abs_of_pos hδpos
        _ < η := half_lt_self hηpos
    exact hdist
  have h1 : err δ < ε / 4 := by
    rw [Real.dist_eq, sub_zero] at herr_δ
    exact (abs_lt.mp herr_δ).2
  let S := √(4 / (ε * δ)) + 1
  refine ⟨S, fun s hs => ?_⟩
  have hspos : 0 < s := by
    have : 0 ≤ √(4 / (ε * δ)) := sqrt_nonneg _
    linarith
  have hssq : 4 / (ε * δ) < s ^ 2 := by
    have hlt : √(4 / (ε * δ)) < s := by linarith
    have hsq := sq_lt_sq' (by linarith [sqrt_nonneg (4 / (ε * δ))]) hlt
    rwa [sq_sqrt (by positivity)] at hsq
  have hterm : 2 / (s ^ 2 * δ) < ε / 2 := by
    have hdenom : 4 / ε < s ^ 2 * δ := by
      have := mul_lt_mul_of_pos_right hssq hδpos
      have hne : δ ≠ 0 := hδpos.ne'
      have heq : 4 / (ε * δ) * δ = 4 / ε := by field_simp
      linarith
    have hpos : 0 < s ^ 2 * δ := by positivity
    rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    have hmul := mul_lt_mul_of_pos_right hdenom hε
    have heq : 4 / ε * ε = 4 := by field_simp
    linarith
  have hle := hbd δ hδpos s hspos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg s hspos)]
  linarith

/-- Axiomatized output of Lemma B.1 (`cl:lem:mmse`) for a news law with `0 < V₀ < ∞`. -/
structure MMSECurve where
  Vhat : ℝ → ℝ
  V0 : ℝ
  V0_pos : 0 < V0
  at_zero : Vhat 0 = V0
  continuousOn : ContinuousOn Vhat (Ici 0)
  strictAntiOn : StrictAntiOn Vhat (Ici 0)
  tendsto_zero : Tendsto Vhat atTop (nhds 0)

namespace MMSECurve

lemma nonneg (c : MMSECurve) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ c.Vhat s := by
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ t in atTop, c.Vhat s < c.Vhat t :=
    c.tendsto_zero.eventually (lt_mem_nhds hlt)
  obtain ⟨t, ht1, ht2⟩ := (hev.and (eventually_gt_atTop s)).exists
  have hanti := c.strictAntiOn hs (hs.trans ht2.le) ht2
  linarith

lemma lt_V0 (c : MMSECurve) {s : ℝ} (hs : 0 < s) : c.Vhat s < c.V0 := by
  rw [← c.at_zero]
  exact c.strictAntiOn (mem_Ici.mpr le_rfl) hs.le hs

/-- Existence and uniqueness of the root `s* > 0` of `V̂(s*) = target` for `0 < target < V₀`. -/
theorem existsUnique_root (c : MMSECurve) {target : ℝ}
    (ht_pos : 0 < target) (ht_lt : target < c.V0) :
    ∃! s : ℝ, 0 < s ∧ c.Vhat s = target := by
  have hev : ∀ᶠ t in atTop, c.Vhat t < target :=
    c.tendsto_zero.eventually (gt_mem_nhds ht_pos)
  obtain ⟨M, hMpos, hMlt⟩ := ((eventually_gt_atTop (0 : ℝ)).and hev).exists
  have hmem : target ∈ Icc (c.Vhat M) (c.Vhat 0) :=
    ⟨hMlt.le, by rw [c.at_zero]; exact ht_lt.le⟩
  obtain ⟨s, hsI, hsEq⟩ :=
    intermediate_value_Icc' hMpos.le (c.continuousOn.mono Icc_subset_Ici_self) hmem
  have hspos : 0 < s := by
    refine lt_of_le_of_ne hsI.1 ?_
    rintro rfl
    rw [c.at_zero] at hsEq
    linarith
  refine ⟨s, ⟨hspos, hsEq⟩, fun s' ⟨hs'pos, hs'Eq⟩ => ?_⟩
  exact c.strictAntiOn.injOn hs'pos.le hspos.le (hs'Eq.trans hsEq.symm)

/-- For `target ≥ V₀`, no positive signal strength achieves `V̂(s) = target`. -/
lemma no_pos_root_of_ge (c : MMSECurve) {target : ℝ} (ht : c.V0 ≤ target)
    {s : ℝ} (hs : 0 < s) : c.Vhat s < target :=
  lt_of_lt_of_le (c.lt_V0 hs) ht

end MMSECurve

/-! ## Section 3. Theorem B.2 (`cl:thm:law`) — The competitive law -/

/-- Exact Girsanov log-likelihood algebraic cancellation from the proof of Theorem B.2(i).
With `dY = (dQ + 𝒯 p dt) / σ_z`, the cross-terms involving `μ · p` cancel identically. -/
theorem girsanov_likelihood_cancel (𝒯 μ p σz dQ dt : ℝ) (hσz : σz ≠ 0) :
    let dY := (dQ + 𝒯 * p * dt) / σz
    𝒯 * (μ - p) / σz ^ 2 * dQ - 𝒯 ^ 2 * (μ - p) ^ 2 / (2 * σz ^ 2) * dt =
      (𝒯 / σz) * μ * dY - (𝒯 / σz) ^ 2 * μ ^ 2 / 2 * dt +
        (-(𝒯 * p / σz ^ 2 * dQ) - 𝒯 ^ 2 * p ^ 2 / (2 * σz ^ 2) * dt) := by
  dsimp only
  field_simp
  ring

/-- Theorem B.2(i): at any fixed total capacity `𝒯 ≥ 0` in a competitive market
where the filtered error variance is `V = c.Vhat (𝒯 / σ_z)`:
- `y = e` is the unique optimal order rate per unit of capacity in `L²`;
- total revenue is `𝒯 V`, half of which (`𝒯 V / 2`) pays trading costs;
- net profit per unit of capacity is `V / 2 - k`. -/
theorem thm_law_i {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : MMSECurve) {σz k 𝒯 : ℝ} (_hσz : 0 < σz) (_h𝒯 : 0 ≤ 𝒯)
    (e : H) (he : ‖e‖ ^ 2 = c.Vhat (𝒯 / σz)) :
    let V := c.Vhat (𝒯 / σz)
    (∀ y : H, unitPay k e y ≤ V / 2 - k) ∧
    (∀ y : H, unitPay k e y = V / 2 - k ↔ y = e) ∧
    𝒯 * ⟪e, e⟫ = 𝒯 * V ∧
    𝒯 * (‖e‖ ^ 2 / 2) = 𝒯 * V / 2 ∧
    unitPay k e e = V / 2 - k := by
  dsimp only
  have h1 : ∀ y : H, unitPay k e y ≤ c.Vhat (𝒯 / σz) / 2 - k := by
    intro y; rw [← he]; exact hilbert_unit_pay_le k e y
  have h2 : ∀ y : H, unitPay k e y = c.Vhat (𝒯 / σz) / 2 - k ↔ y = e := by
    intro y; rw [← he]; exact hilbert_unit_pay_eq_iff k e y
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq, he]
  · rw [he]; ring
  · rw [hilbert_unit_pay_eq, sub_self, norm_zero, he]; ring

/-- Competitive equilibrium condition for total rented capacity `𝒯 ≥ 0`:
- `𝒯 ≥ 0`;
- if `𝒯 > 0`, active traders break even (`V / 2 - k ≥ 0`);
- no outside trader can profitably enter (`V / 2 - k ≤ 0`).
Here `V = c.Vhat (𝒯 / σ_z)` is the equilibrium error from Theorem B.2(i). -/
def IsCompEquil (c : MMSECurve) (σz k 𝒯 : ℝ) : Prop :=
  0 ≤ 𝒯 ∧
  (0 < 𝒯 → 0 ≤ c.Vhat (𝒯 / σz) / 2 - k) ∧
  c.Vhat (𝒯 / σz) / 2 - k ≤ 0

/-- Theorem B.2(ii), entry regime (`2k < V₀`):
There is a unique competitive equilibrium `𝒯 = σ_z s*`, where `s* > 0` is the unique root
of `V̂(s*) = 2k`. In equilibrium:
- `V = 2k` (noise volatility `σ_z` drops out completely);
- net profit per unit of capacity is `0`;
- total revenue is `2k σ_z s*`, split equally between rent `k σ_z s*` and
  trading cost `k σ_z s*`. -/
theorem thm_law_ii_entry (c : MMSECurve) {σz k : ℝ}
    (hσz : 0 < σz) (hk : 0 < k) (hlow : 2 * k < c.V0) :
    ∃! 𝒯 : ℝ, IsCompEquil c σz k 𝒯 ∧
      0 < 𝒯 ∧
      c.Vhat (𝒯 / σz) = 2 * k ∧
      c.Vhat (𝒯 / σz) / 2 - k = 0 ∧
      𝒯 * c.Vhat (𝒯 / σz) = 2 * k * 𝒯 ∧
      k * 𝒯 = 𝒯 * c.Vhat (𝒯 / σz) / 2 := by
  obtain ⟨s, ⟨hspos, hsEq⟩, huniq_s⟩ := c.existsUnique_root (by positivity : 0 < 2 * k) hlow
  refine ⟨σz * s, ?_, ?_⟩
  · have hdiv : σz * s / σz = s := by field_simp
    have hV : c.Vhat (σz * s / σz) = 2 * k := by rw [hdiv, hsEq]
    refine ⟨⟨by positivity, fun _ => by linarith, by linarith⟩, by positivity,
      hV, by linarith, by rw [hV]; ring, by rw [hV]; ring⟩
  · rintro 𝒯 ⟨⟨h𝒯0, hact, hnoent⟩, _, hV, _, _, _⟩
    have hs'_pos : 0 < 𝒯 / σz := by
      refine lt_of_le_of_ne (div_nonneg h𝒯0 hσz.le) ?_
      intro h0
      have hT0 : 𝒯 = 0 := by
        have := (div_eq_zero_iff.mp h0.symm).resolve_right hσz.ne'
        exact this
      rw [hT0, zero_div, c.at_zero] at hV
      linarith
    have hs'_eq : 𝒯 / σz = s := huniq_s (𝒯 / σz) ⟨hs'_pos, hV⟩
    field_simp at hs'_eq ⊢
    exact hs'_eq

/-- Theorem B.2(ii), uniqueness across ALL `𝒯 ≥ 0` (even without assuming `0 < 𝒯`). -/
theorem thm_law_ii_entry_unique (c : MMSECurve) {σz k : ℝ}
    (hσz : 0 < σz) (hk : 0 < k) (hlow : 2 * k < c.V0) :
    ∃! 𝒯 : ℝ, IsCompEquil c σz k 𝒯 := by
  obtain ⟨𝒯, h𝒯, _⟩ := thm_law_ii_entry c hσz hk hlow
  refine ⟨𝒯, h𝒯.1, fun 𝒯' ⟨h𝒯'0, hact', hnoent'⟩ => ?_⟩
  have h𝒯'pos : 0 < 𝒯' := by
    refine lt_of_le_of_ne h𝒯'0 ?_
    rintro rfl
    rw [zero_div, c.at_zero] at hnoent'
    linarith
  have hV' : c.Vhat (𝒯' / σz) = 2 * k := by linarith [hact' h𝒯'pos]
  have hV : c.Vhat (𝒯 / σz) = 2 * k := h𝒯.2.2.1
  have hinj : 𝒯' / σz = 𝒯 / σz :=
    c.strictAntiOn.injOn (div_nonneg h𝒯'0 hσz.le) (div_nonneg h𝒯.1.1 hσz.le) (hV'.trans hV.symm)
  exact (div_left_inj₀ hσz.ne').mp hinj

/-- Theorem B.2(ii), no-entry regime (`2k ≥ V₀`):
`𝒯 = 0` is the unique competitive equilibrium, with `V = V₀`. -/
theorem thm_law_ii_no_entry (c : MMSECurve) {σz k : ℝ}
    (hσz : 0 < σz) (hhigh : c.V0 ≤ 2 * k) :
    (∀ 𝒯, IsCompEquil c σz k 𝒯 ↔ 𝒯 = 0) ∧
    c.Vhat (0 / σz) = c.V0 := by
  constructor
  · intro 𝒯
    constructor
    · rintro ⟨h𝒯0, hact, _⟩
      by_contra hne
      have hpos : 0 < 𝒯 := lt_of_le_of_ne h𝒯0 (Ne.symm hne)
      have hlt : c.Vhat (𝒯 / σz) < 2 * k :=
        c.no_pos_root_of_ge hhigh (div_pos hpos hσz)
      linarith [hact hpos]
    · rintro rfl
      refine ⟨le_refl 0, fun h => absurd h (lt_irrefl 0), ?_⟩
      rw [zero_div, c.at_zero]; linarith
  · rw [zero_div, c.at_zero]

/-- Combined summary of Theorem B.2(ii): in the unique competitive equilibrium,
`V = min (2k) V₀`. -/
theorem thm_law_ii_min (c : MMSECurve) {σz k : ℝ}
    (hσz : 0 < σz) (hk : 0 < k) {𝒯 : ℝ} (heq : IsCompEquil c σz k 𝒯) :
    c.Vhat (𝒯 / σz) = min (2 * k) c.V0 := by
  by_cases hlow : 2 * k < c.V0
  · obtain ⟨𝒯0, h𝒯0, huniq⟩ := thm_law_ii_entry_unique c hσz hk hlow
    obtain ⟨𝒯1, h𝒯1, _⟩ := thm_law_ii_entry c hσz hk hlow
    have h1 : 𝒯 = 𝒯0 := huniq 𝒯 heq
    have h2 : 𝒯1 = 𝒯0 := huniq 𝒯1 h𝒯1.1
    rw [h1, ← h2, h𝒯1.2.2.1, min_eq_left hlow.le]
  · push Not at hlow
    have h0 : 𝒯 = 0 := (thm_law_ii_no_entry c hσz hlow).1 𝒯 |>.mp heq
    rw [h0, zero_div, c.at_zero, min_eq_right hlow]

/-- Theorem B.2(iii): Universal lower bound.
For ANY finite set `s` of traders (any number `|s|`), ANY Hilbert space `H` of
weighted-`L²` processes, ANY error process `e : H` (arising from ANY causal price rule),
ANY order strategies `x : ι → H`, and ANY deterministic capacities `T : ι → ℝ`:
if at least one trader `j ∈ s` hires strictly positive capacity `T j > 0` and covers
her rent and trading costs, then `‖e‖² ≥ 2k`. -/
theorem thm_law_iii_universal_lb {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset ι) (k : ℝ) (e : H) (T : ι → ℝ) (x : ι → H)
    (hex : ∃ j ∈ s, 0 < T j)
    (hcovers : ∀ i ∈ s, 0 < T i → 0 ≤ capPay k (T i) e (x i)) :
    2 * k ≤ ‖e‖ ^ 2 := by
  obtain ⟨j, hjs, hTj⟩ := hex
  have h1 : 0 ≤ capPay k (T j) e (x j) := hcovers j hjs hTj
  have h2 : capPay k (T j) e (x j) ≤ T j * (‖e‖ ^ 2 / 2 - k) :=
    hilbert_cap_pay_le k hTj e (x j)
  have h3 : 0 ≤ T j * (‖e‖ ^ 2 / 2 - k) := h1.trans h2
  have h4 : 0 ≤ ‖e‖ ^ 2 / 2 - k := nonneg_of_mul_nonneg_right h3 hTj
  linarith

/-- Why deterministic hiring is needed in Theorem B.2(iii):
If capacity `T` is drawn randomly and positively correlated with the squared error `e²`
(here two equally likely states: `e² = 0, T = 0` and `e² = 3k, T = 2`), then the trader
strictly covers costs even though average error is `V = (3/2) k < 2k`. -/
lemma random_capacity_counterexample {k : ℝ} (hk : 0 < k) :
    let V := (0 + 3 * k) / 2
    let avgProfit := (0 * (0 / 2 - k) + 2 * (3 * k / 2 - k)) / 2
    V < 2 * k ∧ 0 < avgProfit := by
  constructor <;> linarith

/-! ## Section 4. Theorem B.3 (`cl:thm:finite`) — Finitely many rivals -/

/-- Detectability parameter `θ(T) = 2 √2 μ̄ √ℓ T / σ_z` (equation `cl:eq:theta`). -/
def theta (μbar ℓ σz T : ℝ) : ℝ :=
  2 * √2 * μbar * √ℓ * T / σz

lemma theta_nonneg {μbar ℓ σz T : ℝ} (hμ : 0 ≤ μbar) (hσz : 0 < σz) (hT : 0 ≤ T) :
    0 ≤ theta μbar ℓ σz T := by
  unfold theta; positivity

lemma theta_mul_scale (μbar ℓ σz T : ℝ) :
    theta μbar ℓ σz T = T * theta μbar ℓ σz 1 := by
  unfold theta; ring

/-- Deviation lower bound (equation `cl:eq:dev`) from the Girsanov entropy /
Pinsker / Cauchy–Schwarz inequality. -/
lemma dev_lower_bound_algebra {μbar ℓ σz V η norm_δ : ℝ}
    {E_dev : ℝ}
    (hGirsanov : E_dev ≥ V - (2 * √2 * μbar * √ℓ / σz) * √V * norm_δ) :
    η / 2 * (V - theta μbar ℓ σz 1 * √V * norm_δ) ≤ η / 2 * E_dev ∨ η < 0 := by
  by_cases hη : 0 ≤ η
  · left
    have hθ : theta μbar ℓ σz 1 = 2 * √2 * μbar * √ℓ / σz := by
      unfold theta; ring
    rw [hθ]
    exact mul_le_mul_of_nonneg_left hGirsanov (by positivity)
  · right; linarith

/-- Theorem B.3(i): equilibrium distance bound and payoff sandwich for fixed capacities.
If trader `i` with capacity `T_i > 0` earns `½ T_i V - ‖δ_i‖² / (2 T_i)` and cannot gain
from the deviation payoff `½ T_i (V - θ(1) √V ‖δ_i‖)`, then:
  `‖δ_i‖ ≤ θ(T_i) · T_i · √V`
and her pre-rent payoff lies in `[½ V T_i (1 - θ(T_i)²), ½ V T_i]`. -/
theorem thm_finite_i {μbar ℓ σz T V norm_δ : ℝ}
    (hμ : 0 ≤ μbar) (hσz : 0 < σz) (hT : 0 < T) (hV : 0 ≤ V) (hδ : 0 ≤ norm_δ)
    (heq : T / 2 * (V - theta μbar ℓ σz 1 * √V * norm_δ) ≤
           T / 2 * V - norm_δ ^ 2 / (2 * T)) :
    norm_δ ≤ theta μbar ℓ σz T * T * √V ∧
    T / 2 * V * (1 - theta μbar ℓ σz T ^ 2) ≤ T / 2 * V - norm_δ ^ 2 / (2 * T) ∧
    T / 2 * V - norm_δ ^ 2 / (2 * T) ≤ T / 2 * V := by
  have hθ0 : 0 ≤ theta μbar ℓ σz T := theta_nonneg hμ hσz hT.le
  have h1 : norm_δ ^ 2 / (2 * T) ≤ T / 2 * theta μbar ℓ σz 1 * √V * norm_δ := by linarith
  have h2 : norm_δ ^ 2 ≤ T * (T * theta μbar ℓ σz 1) * √V * norm_δ := by
    have h2T : (0 : ℝ) < 2 * T := by positivity
    have := mul_le_mul_of_nonneg_right h1 h2T.le
    have hL : norm_δ ^ 2 / (2 * T) * (2 * T) = norm_δ ^ 2 := by field_simp
    have hR : T / 2 * theta μbar ℓ σz 1 * √V * norm_δ * (2 * T) =
        T * (T * theta μbar ℓ σz 1) * √V * norm_δ := by ring
    linarith
  have hθT : T * theta μbar ℓ σz 1 = theta μbar ℓ σz T := (theta_mul_scale μbar ℓ σz T).symm
  rw [hθT] at h2
  have hbound : norm_δ ≤ theta μbar ℓ σz T * T * √V := by
    rcases hδ.eq_or_lt with rfl | hpos
    · positivity
    · have : norm_δ * norm_δ ≤ (theta μbar ℓ σz T * T * √V) * norm_δ := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  refine ⟨hbound, ?_, ?_⟩
  · have hsq : norm_δ ^ 2 ≤ (theta μbar ℓ σz T * T * √V) ^ 2 :=
      pow_le_pow_left₀ hδ hbound 2
    have hsq_eq : (theta μbar ℓ σz T * T * √V) ^ 2 =
        theta μbar ℓ σz T ^ 2 * T ^ 2 * V := by
      rw [mul_pow, mul_pow, sq_sqrt hV]
    rw [hsq_eq] at hsq
    have hdiv : norm_δ ^ 2 / (2 * T) ≤ T / 2 * V * theta μbar ℓ σz T ^ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * T)]
      linarith
    linarith
  · have : 0 ≤ norm_δ ^ 2 / (2 * T) := by positivity
    linarith

/-- Theorem B.3(i), total payoff sandwich summed over all `N` rivals. -/
theorem thm_finite_i_total {ι : Type*} (s : Finset ι)
    {μbar ℓ σz V : ℝ} (hμ : 0 ≤ μbar) (hσz : 0 < σz) (hV : 0 ≤ V)
    (T norm_δ : ι → ℝ)
    (hT : ∀ i ∈ s, 0 < T i) (hδ : ∀ i ∈ s, 0 ≤ norm_δ i)
    (heq : ∀ i ∈ s, T i / 2 * (V - theta μbar ℓ σz 1 * √V * norm_δ i) ≤
                    T i / 2 * V - norm_δ i ^ 2 / (2 * T i)) :
    1 / 2 * V * ∑ i ∈ s, T i * (1 - theta μbar ℓ σz (T i) ^ 2) ≤
      ∑ i ∈ s, (T i / 2 * V - norm_δ i ^ 2 / (2 * T i)) ∧
    ∑ i ∈ s, (T i / 2 * V - norm_δ i ^ 2 / (2 * T i)) ≤
      1 / 2 * V * ∑ i ∈ s, T i := by
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := (thm_finite_i hμ hσz (hT i hi) hV (hδ i hi) (heq i hi)).2.1
    linarith
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := (thm_finite_i hμ hσz (hT i hi) hV (hδ i hi) (heq i hi)).2.2
    linarith

/-- Theorem B.3(ii) (equation `cl:eq:rate`):
With `b = V / 2 - k ≥ 0`, `θ = θ(T_min) ≥ 0`, and the deviation condition
`η * b - (η / 2) * θ * V * (ε + θ) ≤ T * b` for `η = (1 + ε) * T` and all `ε > 0`,
taking `ε = √θ` gives:
  `0 ≤ 1 - 2k / V ≤ θ * (1 + √θ)²`. -/
theorem thm_finite_ii {k V θ : ℝ}
    (hV : 0 < V) (hθ : 0 ≤ θ)
    (hb_nonneg : 0 ≤ V / 2 - k)
    (hdev : ∀ ε : ℝ, 0 < ε →
      (1 + ε) * (V / 2 - k) - (1 + ε) / 2 * θ * V * (ε + θ) ≤ V / 2 - k) :
    0 ≤ 1 - 2 * k / V ∧ 1 - 2 * k / V ≤ θ * (1 + √θ) ^ 2 := by
  have h1 : 0 ≤ 1 - 2 * k / V := by
    have : 1 - 2 * k / V = 2 / V * (V / 2 - k) := by field_simp
    rw [this]; positivity
  refine ⟨h1, ?_⟩
  rcases hθ.eq_or_lt with rfl | hθpos
  · -- For θ = 0, taking ε = 1 forces V/2 - k ≤ 0, so 1 - 2k/V = 0.
    have hb0 : V / 2 - k ≤ 0 := by
      have h := hdev 1 zero_lt_one
      linarith
    have hbeq : V / 2 - k = 0 := le_antisymm hb0 hb_nonneg
    have : 1 - 2 * k / V = 2 / V * (V / 2 - k) := by field_simp
    rw [this, hbeq]; norm_num
  · -- Optimal choice ε = √θ
    have hε : 0 < √θ := sqrt_pos.mpr hθpos
    have h := hdev (√θ) hε
    have h2 : √θ * (V / 2 - k) ≤ (1 + √θ) / 2 * θ * V * (√θ + θ) := by linarith
    have hsq : √θ ^ 2 = θ := sq_sqrt hθpos.le
    have hfac : √θ + θ = √θ * (1 + √θ) := by rw [mul_add, mul_one, ← sq, hsq]
    rw [hfac] at h2
    have h3 : √θ * (V / 2 - k) ≤ √θ * (V / 2 * θ * (1 + √θ) ^ 2) := by
      linarith
    have h4 : V / 2 - k ≤ V / 2 * θ * (1 + √θ) ^ 2 :=
      le_of_mul_le_mul_left h3 hε
    have hrel : 1 - 2 * k / V = 2 / V * (V / 2 - k) := by field_simp
    rw [hrel]
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 / V)
    have hR : 2 / V * (V / 2 * θ * (1 + √θ) ^ 2) = θ * (1 + √θ) ^ 2 := by field_simp
    linarith

/-- Theorem B.3(iii) (equation `cl:eq:N`):
From `k * 𝒯 ≤ σ_z * Γ` and `N * T_min ≤ 𝒯`, noise volatility `σ_z` cancels identically:
  `θ(T_min) ≤ 2 √2 μ̄ Γ √ℓ / (k N)`. -/
theorem thm_finite_iii_theta_bound {μbar ℓ σz Γ k Tmin 𝒯 : ℝ} {N : ℕ}
    (hμ : 0 ≤ μbar) (hσz : 0 < σz) (hk : 0 < k) (hN : 0 < N)
    (hbill : k * 𝒯 ≤ σz * Γ)
    (hmin : (N : ℝ) * Tmin ≤ 𝒯) :
    theta μbar ℓ σz Tmin ≤ 2 * √2 * μbar * Γ * √ℓ / (k * N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hTmin_le : Tmin ≤ σz * Γ / (k * N) := by
    have h1 : k * ((N : ℝ) * Tmin) ≤ k * 𝒯 := mul_le_mul_of_nonneg_left hmin hk.le
    have h2 : (k * N) * Tmin ≤ σz * Γ := by linarith
    exact (le_div_iff₀ (by positivity : 0 < k * N)).mpr (by linarith)
  unfold theta
  have hcoeff : 0 ≤ 2 * √2 * μbar * √ℓ / σz := by positivity
  calc 2 * √2 * μbar * √ℓ * Tmin / σz
      = (2 * √2 * μbar * √ℓ / σz) * Tmin := by ring
    _ ≤ (2 * √2 * μbar * √ℓ / σz) * (σz * Γ / (k * N)) :=
        mul_le_mul_of_nonneg_left hTmin_le hcoeff
    _ = 2 * √2 * μbar * Γ * √ℓ / (k * N) := by field_simp

/-- Theorem B.3(iii), convergence of equilibrium error `V_N → 2k` as `N → ∞`. -/
theorem thm_finite_iii_tendsto {k C : ℝ} (hk : 0 < k) (_hC : 0 ≤ C)
    (V : ℕ → ℝ)
    (hbd : ∀ N : ℕ, 0 < N →
      0 ≤ 1 - 2 * k / V N ∧
      1 - 2 * k / V N ≤ (C / N) * (1 + √(C / N)) ^ 2 ∧
      0 < V N) :
    Tendsto V atTop (nhds (2 * k)) := by
  have hCN : Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrhs : Tendsto (fun N : ℕ => (C / (N : ℝ)) * (1 + √(C / (N : ℝ))) ^ 2)
      atTop (nhds 0) := by
    have hsqrt : Tendsto (fun N : ℕ => √(C / (N : ℝ))) atTop (nhds 0) := by
      have := (continuous_sqrt.tendsto 0).comp hCN
      simpa only [Function.comp_def, sqrt_zero] using this
    have hsq : Tendsto (fun N : ℕ => (1 + √(C / (N : ℝ))) ^ 2) atTop (nhds 1) := by
      simpa using (hsqrt.const_add 1).pow 2
    simpa using hCN.mul hsq
  have hrel : Tendsto (fun N : ℕ => 1 - 2 * k / V N) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (by filter_upwards [eventually_ge_atTop 1] with N hN using (hbd N hN).1)
      (by filter_upwards [eventually_ge_atTop 1] with N hN using (hbd N hN).2.1)
  have hdiv : Tendsto (fun N : ℕ => 2 * k / V N) atTop (nhds 1) := by
    have := hrel.const_sub 1
    simpa using this
  have hinv : Tendsto (fun N : ℕ => V N / (2 * k)) atTop (nhds 1) := by
    have := hdiv.inv₀ one_ne_zero
    simpa [inv_div] using this
  have hV := hinv.const_mul (2 * k)
  have heq : (fun N : ℕ => 2 * k * (V N / (2 * k))) = V := by
    funext N; field_simp
  rw [heq, mul_one] at hV
  exact hV

/-- Continuous inverse of `MMSECurve.Vhat`: if `s_N ≥ 0` eventually and
`V̂(s_N) → V̂(s*)` with `s* > 0`, then `s_N → s*`. -/
theorem MMSECurve.tendsto_of_tendsto_Vhat (c : MMSECurve) {s : ℕ → ℝ} {s_star : ℝ}
    (hs_star : 0 < s_star)
    (hs_nonneg : ∀ᶠ N in atTop, 0 ≤ s N)
    (hV : Tendsto (fun N => c.Vhat (s N)) atTop (nhds (c.Vhat s_star))) :
    Tendsto s atTop (nhds s_star) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min ε (s_star / 2)
  have hδ_pos : 0 < δ := lt_min hε (half_pos hs_star)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hlo_nn : 0 ≤ s_star - δ := by
    have : δ ≤ s_star / 2 := min_le_right _ _
    linarith
  have hhi_nn : 0 ≤ s_star + δ := by linarith
  have hlt_lo : c.Vhat s_star < c.Vhat (s_star - δ) :=
    c.strictAntiOn hlo_nn hs_star.le (by linarith)
  have hlt_hi : c.Vhat (s_star + δ) < c.Vhat s_star :=
    c.strictAntiOn hs_star.le hhi_nn (by linarith)
  have hev_lo : ∀ᶠ N in atTop, c.Vhat (s N) < c.Vhat (s_star - δ) :=
    hV.eventually (gt_mem_nhds hlt_lo)
  have hev_hi : ∀ᶠ N in atTop, c.Vhat (s_star + δ) < c.Vhat (s N) :=
    hV.eventually (lt_mem_nhds hlt_hi)
  have hev_all := hs_nonneg.and (hev_lo.and hev_hi)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨hsn, hlo, hhi⟩ := hN0 N hN
  have h1 : s_star - δ < s N := by
    by_contra hle
    push Not at hle
    have := c.strictAntiOn.antitoneOn hsn hlo_nn hle
    linarith
  have h2 : s N < s_star + δ := by
    by_contra hle
    push Not at hle
    have := c.strictAntiOn.antitoneOn hhi_nn hsn hle
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Theorem B.3(iii), convergence of scaled equilibrium capacity `𝒯_N / σ_z → s*`
as `N → ∞`, deduced from `V_N = V̂(𝒯_N / σ_z) → 2k = V̂(s*)` and the continuous
inverse of `V̂`. -/
theorem thm_finite_iii_cap_tendsto (c : MMSECurve) {k C σz s_star : ℝ}
    (hk : 0 < k) (hC : 0 ≤ C) (hσz : 0 < σz)
    (hs_star : 0 < s_star) (hroot : c.Vhat s_star = 2 * k)
    (𝒯 : ℕ → ℝ)
    (h𝒯_nonneg : ∀ᶠ N in atTop, 0 ≤ 𝒯 N)
    (hbd : ∀ N : ℕ, 0 < N →
      0 ≤ 1 - 2 * k / c.Vhat (𝒯 N / σz) ∧
      1 - 2 * k / c.Vhat (𝒯 N / σz) ≤ (C / N) * (1 + √(C / N)) ^ 2 ∧
      0 < c.Vhat (𝒯 N / σz)) :
    Tendsto (fun N => 𝒯 N / σz) atTop (nhds s_star) := by
  have hV : Tendsto (fun N => c.Vhat (𝒯 N / σz)) atTop (nhds (c.Vhat s_star)) := by
    rw [hroot]
    exact thm_finite_iii_tendsto hk hC (fun N => c.Vhat (𝒯 N / σz)) hbd
  have hs_nn : ∀ᶠ N in atTop, 0 ≤ 𝒯 N / σz :=
    h𝒯_nonneg.mono fun _ h => div_nonneg h hσz.le
  exact c.tendsto_of_tendsto_Vhat hs_star hs_nn hV

/-- Proposition B.3 / `cl:prop:exist`:
In the competitive profile `x_i = T_i (μ - p)`, no single trader with capacity `T_i > 0`
can gain more than `½ (μ̄⁴ ℓ / σ_z²) T_i³` by any deviation. -/
theorem prop_exist_gain_bound {μbar ℓ σz T V d : ℝ}
    (hℓ : 0 ≤ ℓ) (hT : 0 < T) :
    T / 2 * (V + 2 * μbar ^ 2 * √ℓ / σz * d) - d ^ 2 / (2 * T) - T / 2 * V ≤
      1 / 2 * (μbar ^ 4 * ℓ / σz ^ 2) * T ^ 3 := by
  have hsq : √ℓ ^ 2 = ℓ := sq_sqrt hℓ
  have hdiff :
      1 / 2 * (μbar ^ 4 * ℓ / σz ^ 2) * T ^ 3 -
      (T / 2 * (V + 2 * μbar ^ 2 * √ℓ / σz * d) - d ^ 2 / (2 * T) - T / 2 * V) =
      (d - μbar ^ 2 * √ℓ / σz * T ^ 2) ^ 2 / (2 * T) := by
    have : μbar ^ 4 * ℓ / σz ^ 2 = (μbar ^ 2 * √ℓ / σz) ^ 2 := by
      rw [div_pow, mul_pow, hsq]; ring
    rw [this]
    field_simp
    ring
  have hnn : 0 ≤ (d - μbar ^ 2 * √ℓ / σz * T ^ 2) ^ 2 / (2 * T) := by positivity
  linarith

/-! ## Section 5. Proposition B.4 (`cl:prop:costs`) & Proposition B.5 (`cl:prop:bill`) -/

/-- Proposition B.4(i): Legendre-Fenchel conjugate of a general trading cost `ψ`. -/
def legendre (ψ : ℝ → ℝ) (z : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ y : ℝ, r = y * z - ψ y}

/-- For quadratic cost `ψ(y) = y² / 2`, the Legendre conjugate is `ψ*(z) = z² / 2`,
so `E[ψ*(μ - p)] = k` reduces to `V = 2k`. -/
theorem legendre_quadratic (z : ℝ) :
    legendre (fun y => y ^ 2 / 2) z = z ^ 2 / 2 := by
  unfold legendre
  refine IsGreatest.csSup_eq ?_
  refine ⟨⟨z, by ring⟩, ?_⟩
  rintro r ⟨y, rfl⟩
  linarith [unit_pay_le y z]

/-- Proposition B.4(ii): for `K(T) = χ + k T + (ϱ / 2) T²` (`χ > 0`, `ϱ > 0`),
the minimum average cost `K(T) / T` over `T > 0` is `k + √(2 ϱ χ)`, uniquely attained
at `T* = √(2 χ / ϱ)`, so `V = 2k + 2 √(2 ϱ χ)`. -/
theorem prop_costs_ii {χ k ϱ : ℝ} (hχ : 0 < χ) (hϱ : 0 < ϱ) :
    let Tstar := √(2 * χ / ϱ)
    0 < Tstar ∧
    (∀ T : ℝ, 0 < T → k + √(2 * ϱ * χ) ≤ (χ + k * T + ϱ / 2 * T ^ 2) / T) ∧
    (χ + k * Tstar + ϱ / 2 * Tstar ^ 2) / Tstar = k + √(2 * ϱ * χ) ∧
    2 * (k + √(2 * ϱ * χ)) = 2 * k + 2 * √(2 * ϱ * χ) := by
  dsimp only
  have hTstar : 0 < √(2 * χ / ϱ) := sqrt_pos.mpr (by positivity)
  have hsq_id : √(2 * ϱ * χ) = ϱ * √(2 * χ / ϱ) := by
    have h1 : 0 ≤ ϱ := hϱ.le
    calc √(2 * ϱ * χ) = √(ϱ ^ 2 * (2 * χ / ϱ)) := by congr 1; field_simp
      _ = √(ϱ ^ 2) * √(2 * χ / ϱ) := sqrt_mul (by positivity) _
      _ = ϱ * √(2 * χ / ϱ) := by rw [sqrt_sq h1]
  refine ⟨hTstar, ?_, ?_, by ring⟩
  · intro T hT
    rw [le_div_iff₀ hT]
    have hdiff : (χ + k * T + ϱ / 2 * T ^ 2) - (k + √(2 * ϱ * χ)) * T =
        ϱ / 2 * (T - √(2 * χ / ϱ)) ^ 2 := by
      have hsq : √(2 * χ / ϱ) ^ 2 = 2 * χ / ϱ := sq_sqrt (by positivity)
      rw [hsq_id]
      have := hϱ.ne'
      have h2 : ϱ / 2 * √(2 * χ / ϱ) ^ 2 = χ := by rw [hsq]; field_simp
      nlinarith
    have hnn : 0 ≤ ϱ / 2 * (T - √(2 * χ / ϱ)) ^ 2 := by positivity
    linarith
  · have hsq : √(2 * χ / ϱ) ^ 2 = 2 * χ / ϱ := sq_sqrt (by positivity)
    rw [div_eq_iff hTstar.ne', hsq_id]
    have h2 : ϱ / 2 * √(2 * χ / ϱ) ^ 2 = χ := by rw [hsq]; field_simp
    nlinarith

/-- Proposition B.4(iii): pace charge `(ϱ/2) x²` alongside `x²/(2T)` and fee `χ`.
For `V ≥ 2k`, `k > 0`, `ϱ > 0`, the optimal profit over `T > 0` is
`(1/ϱ) (√(V/2) - √k)² - χ`, which vanishes iff `V = 2 (√k + √(ϱ χ))²`. -/
theorem prop_costs_iii {V k ϱ χ : ℝ}
    (hk : 0 < k) (hϱ : 0 < ϱ) (hχ : 0 ≤ χ) (hV : 2 * k ≤ V) :
    (∀ T : ℝ, 0 < T →
      V / (2 * (1 / T + ϱ)) - k * T - χ ≤ (√(V / 2) - √k) ^ 2 / ϱ - χ) ∧
    ((√(V / 2) - √k) ^ 2 / ϱ - χ = 0 ↔ V = 2 * (√k + √(ϱ * χ)) ^ 2) := by
  constructor
  · intro T hT
    have hpos : 0 < 1 + ϱ * T := by positivity
    have hLHS : V / (2 * (1 / T + ϱ)) - k * T =
        T * (V / 2) / (1 + ϱ * T) - k * T := by
      field_simp
    rw [sub_le_sub_iff_right, hLHS]
    have hdiff : (√(V / 2) - √k) ^ 2 / ϱ - (T * (V / 2) / (1 + ϱ * T) - k * T) =
        (√(V / 2) - √k * (1 + ϱ * T)) ^ 2 / (ϱ * (1 + ϱ * T)) := by
      have hsqV : √(V / 2) ^ 2 = V / 2 := sq_sqrt (by linarith)
      have hsqk : √k ^ 2 = k := sq_sqrt hk.le
      set a := √(V / 2)
      set b := √k
      have hV2 : V / 2 = a ^ 2 := hsqV.symm
      have hk2 : k = b ^ 2 := hsqk.symm
      rw [hV2, hk2]
      field_simp
      ring
    have hnn : 0 ≤ (√(V / 2) - √k * (1 + ϱ * T)) ^ 2 / (ϱ * (1 + ϱ * T)) := by positivity
    linarith
  · have hsqk : √k ^ 2 = k := sq_sqrt hk.le
    have hsqV : √(V / 2) ^ 2 = V / 2 := sq_sqrt (by linarith)
    have hsub_nn : 0 ≤ √(V / 2) - √k := by
      have := sqrt_le_sqrt (by linarith : k ≤ V / 2)
      linarith
    constructor
    · intro h0
      have hsq : (√(V / 2) - √k) ^ 2 = ϱ * χ := by
        have := (div_eq_iff hϱ.ne').mp (by linarith : (√(V / 2) - √k) ^ 2 / ϱ = χ)
        linarith
      have hrt : √(V / 2) - √k = √(ϱ * χ) := by
        rw [← sqrt_sq hsub_nn, hsq]
      have hrt' : √(V / 2) = √k + √(ϱ * χ) := by linarith
      have := congrArg (fun x => x ^ 2) hrt'
      simp only [hsqV] at this
      linarith
    · intro hVeq
      have hhalf : V / 2 = (√k + √(ϱ * χ)) ^ 2 := by linarith
      have hrt : √(V / 2) = √k + √(ϱ * χ) := by
        rw [hhalf, sqrt_sq (by positivity)]
      rw [hrt]
      have : √k + √(ϱ * χ) - √k = √(ϱ * χ) := by ring
      rw [this, sq_sqrt (by positivity)]
      field_simp
      ring

/-- Proposition B.4(iv): traders who do not know the full value.
If `μ - μ_j` (error `V_j`) is orthogonal to `μ_j - p`, then `‖μ_j - p‖² = V - V_j`,
so break-even `‖μ_j - p‖² / 2 = k` gives `V = V_j + 2k`. -/
theorem prop_costs_iv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℝ} (μ μj p : H)
    (horth : ⟪μ - μj, μj - p⟫ = 0)
    (hbreakeven : ‖μj - p‖ ^ 2 / 2 - k = 0) :
    ‖μ - p‖ ^ 2 = ‖μ - μj‖ ^ 2 + 2 * k := by
  have hdecomp : μ - p = (μ - μj) + (μj - p) := by abel
  rw [hdecomp, norm_add_sq_real, horth]
  linarith

/-- Proposition B.4(v): increasing continuous rent `k(𝒯)` with `0 < k(0)` and `2 k(0) < V₀`.
There exists a unique `𝒯* > 0` solving `V̂(𝒯* / σ_z) = 2 k(𝒯*)`, and `V = 2 k(𝒯*)`. -/
theorem prop_costs_v_pos (c : MMSECurve) {σz : ℝ} (hσz : 0 < σz)
    {k : ℝ → ℝ}
    (hk_cont : ContinuousOn k (Ici 0))
    (hk_mono : MonotoneOn k (Ici 0))
    (hk0_pos : 0 < k 0)
    (hlow : 2 * k 0 < c.V0) :
    ∃! 𝒯 : ℝ, 0 < 𝒯 ∧ c.Vhat (𝒯 / σz) = 2 * k 𝒯 := by
  let g : ℝ → ℝ := fun 𝒯 => c.Vhat (𝒯 / σz) - 2 * k 𝒯
  have hg_cont : ContinuousOn g (Ici 0) := by
    have hV : ContinuousOn (fun 𝒯 => c.Vhat (𝒯 / σz)) (Ici 0) :=
      c.continuousOn.comp (continuous_id.div_const σz).continuousOn
        (fun 𝒯 h𝒯 => div_nonneg h𝒯 hσz.le)
    exact hV.sub (continuousOn_const.mul hk_cont)
  have hg_anti : StrictAntiOn g (Ici 0) := by
    intro x hx y hy hxy
    have hV : c.Vhat (y / σz) < c.Vhat (x / σz) :=
      c.strictAntiOn (div_nonneg hx hσz.le) (div_nonneg hy hσz.le)
        (div_lt_div_of_pos_right hxy hσz)
    have hk_le : k x ≤ k y := hk_mono hx hy hxy.le
    dsimp only [g]
    linarith
  have hg0 : 0 < g 0 := by
    dsimp only [g]; rw [zero_div, c.at_zero]; linarith
  have hev : ∀ᶠ s in atTop, c.Vhat s < 2 * k 0 :=
    c.tendsto_zero.eventually (gt_mem_nhds (by positivity))
  obtain ⟨s, hspos, hslt⟩ := ((eventually_gt_atTop (0 : ℝ)).and hev).exists
  let M := σz * s
  have hMpos : 0 < M := by positivity
  have hMle : g M ≤ 0 := by
    dsimp only [g, M]
    have hdiv : σz * s / σz = s := by field_simp
    rw [hdiv]
    have hkle : k 0 ≤ k (σz * s) := hk_mono (mem_Ici.mpr le_rfl) hMpos.le hMpos.le
    linarith
  have hmem : (0 : ℝ) ∈ Icc (g M) (g 0) := ⟨hMle, hg0.le⟩
  obtain ⟨𝒯, h𝒯I, h𝒯eq⟩ :=
    intermediate_value_Icc' hMpos.le (hg_cont.mono Icc_subset_Ici_self) hmem
  have h𝒯pos : 0 < 𝒯 := by
    refine lt_of_le_of_ne h𝒯I.1 ?_
    rintro rfl
    linarith
  refine ⟨𝒯, ⟨h𝒯pos, by dsimp only [g] at h𝒯eq; linarith⟩, fun 𝒯' ⟨h𝒯'pos, h𝒯'eq⟩ => ?_⟩
  have hg' : g 𝒯' = 0 := by dsimp only [g]; linarith
  exact hg_anti.injOn h𝒯'pos.le h𝒯pos.le (hg'.trans h𝒯eq.symm)

/-- Proposition B.5 (`cl:prop:bill`) & scaling laws:
1. Equilibrium variance `V = 2k` is invariant to noise volatility `σ_z`.
2. Hired capacity `𝒯 = σ_z s*` and noise-trader loss `2k σ_z s*` scale linearly with `σ_z`.
3. Noise-trader loss splits equally between rent `k σ_z s*` and trading cost `k σ_z s*`.
4. Under cost scaling `k' = α k` (`α > 0`), variance scales as `V' = α V` and RMS error
   scales as `√V' = √α √V` (quadrupling `k` doubles RMS error). -/
theorem prop_bill_scaling {k s_star σz₁ σz₂ α : ℝ}
    (hσz₁ : 0 < σz₁) (hα : 0 < α) (hk : 0 < k) (hs : 0 < s_star) :
    let V := 2 * k
    let 𝒯 := fun σz => σz * s_star
    let loss := fun σz => 2 * k * 𝒯 σz
    loss σz₂ / loss σz₁ = σz₂ / σz₁ ∧
    (∀ σz, k * 𝒯 σz = loss σz / 2) ∧
    2 * (α * k) = α * V ∧
    √(2 * (α * k)) = √α * √V ∧
    √(2 * (4 * k)) = 2 * √V := by
  dsimp only
  refine ⟨by field_simp, fun σz => by ring, by ring, ?_, ?_⟩
  · rw [show 2 * (α * k) = α * (2 * k) by ring, sqrt_mul hα.le]
  · rw [show 2 * (4 * k) = 2 ^ 2 * (2 * k) by ring, sqrt_mul (by norm_num),
      sqrt_sq (by norm_num)]

/-- Clean unconditional version of the `k`-scaling law: RMS error scales as `√k`. -/
lemma rms_cost_scaling {k α : ℝ} (hα : 0 ≤ α) :
    2 * (α * k) = α * (2 * k) ∧
    √(2 * (α * k)) = √α * √(2 * k) ∧
    √(2 * (4 * k)) = 2 * √(2 * k) := by
  refine ⟨by ring, ?_, ?_⟩
  · rw [show 2 * (α * k) = α * (2 * k) by ring, sqrt_mul hα]
  · rw [show 2 * (4 * k) = 2 ^ 2 * (2 * k) by ring, sqrt_mul (by norm_num),
      sqrt_sq (by norm_num)]

/-! ## Section 6. Concrete nonvacuous witnesses -/

/-- Explicit continuous, strictly decreasing MMSE curve `V̂(s) = V₀ / (1 + s²)`
with `V̂(0) = V₀` and `lim_{s→∞} V̂(s) = 0`. -/
def rationalMMSE (V0 : ℝ) (hV0 : 0 < V0) : MMSECurve where
  Vhat := fun s => V0 / (1 + s ^ 2)
  V0 := V0
  V0_pos := hV0
  at_zero := by norm_num
  continuousOn := by
    have hcont : Continuous (fun s : ℝ => V0 / (1 + s ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_pow 2))
        (fun s => ne_of_gt (by positivity : (0 : ℝ) < 1 + s ^ 2))
    exact hcont.continuousOn
  strictAntiOn := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    have h1 : 0 < 1 + x ^ 2 := by positivity
    have h2 : 1 + x ^ 2 < 1 + y ^ 2 := by nlinarith
    exact div_lt_div_of_pos_left hV0 h1 h2
  tendsto_zero := by
    have hden : Tendsto (fun s : ℝ => 1 + s ^ 2) atTop atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    exact tendsto_const_nhds.div_atTop hden

/-- Witness (i): `V₀ = 0.09` (RMS 30%), `k = 0.00405` → unique equilibrium with
`V = 0.0081` (RMS 9%). -/
theorem witness_i :
    let c := rationalMMSE (9 / 100) (by norm_num)
    let k : ℝ := 405 / 100000
    (∀ σz : ℝ, 0 < σz →
      ∃! 𝒯 : ℝ, IsCompEquil c σz k 𝒯 ∧
        c.Vhat (𝒯 / σz) = 81 / 10000 ∧
        √(c.Vhat (𝒯 / σz)) = 9 / 100) := by
  dsimp only
  intro σz hσz
  have hk : (0 : ℝ) < 405 / 100000 := by norm_num
  have hlow : 2 * (405 / 100000 : ℝ) < (rationalMMSE (9 / 100) (by norm_num)).V0 := by
    norm_num [rationalMMSE]
  obtain ⟨𝒯, h𝒯, huniq⟩ := thm_law_ii_entry (rationalMMSE (9 / 100) (by norm_num)) hσz hk hlow
  have hV : (rationalMMSE (9 / 100) (by norm_num)).Vhat (𝒯 / σz) = 81 / 10000 := by
    linarith [h𝒯.2.2.1]
  have hrms : √((rationalMMSE (9 / 100) (by norm_num)).Vhat (𝒯 / σz)) = 9 / 100 := by
    rw [hV, show (81 / 10000 : ℝ) = (9 / 100) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine ⟨𝒯, ⟨h𝒯.1, hV, hrms⟩, fun 𝒯' ⟨h𝒯', hV', _⟩ => ?_⟩
  have heq := thm_law_ii_entry_unique (rationalMMSE (9 / 100) (by norm_num)) hσz hk hlow
  obtain ⟨𝒯0, _, hu⟩ := heq
  exact (hu 𝒯' h𝒯').trans (hu 𝒯 h𝒯.1).symm

/-- Witness (i) scaling check: quadrupling `k = 0.00405` to `k' = 0.01620` doubles
the equilibrium RMS error from `9%` (`0.09`) to `18%` (`0.18`). -/
theorem witness_i_quadruple_k :
    let k : ℝ := 405 / 100000
    let k' : ℝ := 1620 / 100000
    k' = 4 * k ∧
    2 * k = 81 / 10000 ∧ √(2 * k) = 9 / 100 ∧
    2 * k' = 324 / 10000 ∧ √(2 * k') = 18 / 100 ∧
    √(2 * k') = 2 * √(2 * k) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, ?_, ?_⟩
  · rw [show (2 * (405 / 100000 : ℝ)) = (9 / 100) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  · rw [show (2 * (1620 / 100000 : ℝ)) = (18 / 100) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  · rw [show (2 * (1620 / 100000 : ℝ)) = (18 / 100) ^ 2 by norm_num,
        show (2 * (405 / 100000 : ℝ)) = (9 / 100) ^ 2 by norm_num,
        sqrt_sq (by norm_num), sqrt_sq (by norm_num)]
    norm_num

/-- Witness (ii): `V₀ = 0.36` (RMS 60%), `k = 0.00405` → SAME unique equilibrium
variance `V = 0.0081` (RMS 9%) as Witness (i), and doubling `σ_z` doubles `𝒯`
and noise-trader loss while leaving `V` unchanged (instantiating `prop_bill_scaling`). -/
theorem witness_ii :
    let c₁ := rationalMMSE (9 / 100) (by norm_num)
    let c₂ := rationalMMSE (36 / 100) (by norm_num)
    let k : ℝ := 405 / 100000
    (∀ σz : ℝ, 0 < σz →
      ∃ 𝒯₁ 𝒯₂ : ℝ,
        IsCompEquil c₁ σz k 𝒯₁ ∧ IsCompEquil c₂ σz k 𝒯₂ ∧
        c₁.Vhat (𝒯₁ / σz) = 81 / 10000 ∧
        c₂.Vhat (𝒯₂ / σz) = 81 / 10000 ∧
        c₁.Vhat (𝒯₁ / σz) = c₂.Vhat (𝒯₂ / σz) ∧
        √(c₂.Vhat (𝒯₂ / σz)) = 9 / 100 ∧
        IsCompEquil c₁ (2 * σz) k (2 * 𝒯₁) ∧
        c₁.Vhat ((2 * 𝒯₁) / (2 * σz)) = 81 / 10000 ∧
        (2 * k * (2 * 𝒯₁)) / (2 * k * 𝒯₁) = 2) := by
  dsimp only
  intro σz hσz
  have hk : (0 : ℝ) < 405 / 100000 := by norm_num
  obtain ⟨𝒯₁, h𝒯₁, _⟩ := thm_law_ii_entry (rationalMMSE (9 / 100) (by norm_num))
    hσz hk (by norm_num [rationalMMSE])
  obtain ⟨𝒯₂, h𝒯₂, _⟩ := thm_law_ii_entry (rationalMMSE (36 / 100) (by norm_num))
    hσz hk (by norm_num [rationalMMSE])
  have hV₁ : (rationalMMSE (9 / 100) (by norm_num)).Vhat (𝒯₁ / σz) = 81 / 10000 := by
    linarith [h𝒯₁.2.2.1]
  have hV₂ : (rationalMMSE (36 / 100) (by norm_num)).Vhat (𝒯₂ / σz) = 81 / 10000 := by
    linarith [h𝒯₂.2.2.1]
  have hs_pos : 0 < 𝒯₁ / σz := div_pos h𝒯₁.2.1 hσz
  have hscale := prop_bill_scaling (k := 405 / 100000) (s_star := 𝒯₁ / σz)
    (σz₁ := σz) (σz₂ := 2 * σz) (α := 4) hσz (by norm_num) hk hs_pos
  have hdiv2 : (2 * 𝒯₁) / (2 * σz) = 𝒯₁ / σz := by field_simp
  have hV₁_2 : (rationalMMSE (9 / 100) (by norm_num)).Vhat ((2 * 𝒯₁) / (2 * σz)) = 81 / 10000 := by
    rw [hdiv2, hV₁]
  have hEq2 : IsCompEquil (rationalMMSE (9 / 100) (by norm_num)) (2 * σz) (405 / 100000) (2 * 𝒯₁) := by
    refine ⟨by linarith [h𝒯₁.1.1], fun _ => by linarith [hV₁_2], by linarith [hV₁_2]⟩
  have hloss2 : (2 * (405 / 100000 : ℝ) * (2 * 𝒯₁)) / (2 * (405 / 100000 : ℝ) * 𝒯₁) = 2 := by
    have h1 : σz * (𝒯₁ / σz) = 𝒯₁ := by field_simp
    have h2 : 2 * σz * (𝒯₁ / σz) = 2 * 𝒯₁ := by field_simp
    have hratio := hscale.1
    simp only [h1, h2] at hratio
    rw [hratio]
    field_simp
  refine ⟨𝒯₁, 𝒯₂, h𝒯₁.1, h𝒯₂.1, hV₁, hV₂, hV₁.trans hV₂.symm, ?_, hEq2, hV₁_2, hloss2⟩
  rw [hV₂, show (81 / 10000 : ℝ) = (9 / 100) ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- Witness (iii): `V₀ = 0.09`, `k = 0.05` (so `2k = 0.10 ≥ 0.09 = V₀`) →
no trade (`𝒯 = 0` is the unique equilibrium, and `V = V₀ = 0.09`). -/
theorem witness_iii :
    let c := rationalMMSE (9 / 100) (by norm_num)
    let k : ℝ := 5 / 100
    (∀ σz : ℝ, 0 < σz →
      (∀ 𝒯 : ℝ, IsCompEquil c σz k 𝒯 ↔ 𝒯 = 0) ∧
      c.Vhat (0 / σz) = 9 / 100) := by
  dsimp only
  intro σz hσz
  exact thm_law_ii_no_entry (rationalMMSE (9 / 100) (by norm_num)) hσz (by norm_num [rationalMMSE])

/-- Nonvacuous witness for the universal lower bound (Theorem B.2(iii)):
1 trader on `ℝ` with `k = 0.00405`, `T = 1`, `e = 0.09`, `x = 0.09`. -/
theorem witness_universal_lb :
    let k : ℝ := 405 / 100000
    let e : ℝ := 9 / 100
    2 * k ≤ ‖e‖ ^ 2 := by
  dsimp only
  refine thm_law_iii_universal_lb (Finset.univ : Finset (Fin 1)) (405 / 100000)
    (9 / 100 : ℝ) (fun _ => 1) (fun _ => 9 / 100) ?_ ?_
  · exact ⟨0, Finset.mem_univ 0, by norm_num⟩
  · intro i _ _
    simp [capPay]
    norm_num

/-- Nonvacuous witness for the finite-rival rate bound (Theorem B.3(ii)):
`k = 0.015`, `V = 0.032` (strictly above `2k = 0.030`), `θ = 1/16`, yielding
`0 < 1 - 2k/V = 1/16 ≤ 25/256 = θ (1 + √θ)²`. -/
theorem witness_finite_ii :
    let k : ℝ := 15 / 1000
    let V : ℝ := 32 / 1000
    let θ : ℝ := 1 / 16
    0 < 1 - 2 * k / V ∧
    1 - 2 * k / V ≤ θ * (1 + √θ) ^ 2 ∧
    θ * (1 + √θ) ^ 2 = 25 / 256 := by
  dsimp only
  have h := thm_finite_ii (k := 15 / 1000) (V := 32 / 1000) (θ := 1 / 16)
    (by norm_num) (by norm_num) (by norm_num)
    (fun ε hε => by nlinarith [sq_nonneg ε])
  have hsqrt : √(1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine ⟨by norm_num, h.2, ?_⟩
  rw [hsqrt]
  norm_num

/-! ## Section 7. Axiom checks -/

#print axioms pointwise_pay_eq
#print axioms pointwise_pay_le
#print axioms hilbert_unit_pay_eq
#print axioms hilbert_unit_pay_eq_iff
#print axioms hilbert_cap_pay_le
#print axioms causalAvg_strictAntiOn_of_tendsto
#print axioms causalAvg_continuousOn
#print axioms tendsto_zero_of_rolling_bound
#print axioms MMSECurve.existsUnique_root
#print axioms girsanov_likelihood_cancel
#print axioms thm_law_i
#print axioms thm_law_ii_entry
#print axioms thm_law_ii_entry_unique
#print axioms thm_law_ii_no_entry
#print axioms thm_law_ii_min
#print axioms thm_law_iii_universal_lb
#print axioms random_capacity_counterexample
#print axioms thm_finite_i
#print axioms thm_finite_i_total
#print axioms thm_finite_ii
#print axioms thm_finite_iii_theta_bound
#print axioms thm_finite_iii_tendsto
#print axioms MMSECurve.tendsto_of_tendsto_Vhat
#print axioms thm_finite_iii_cap_tendsto
#print axioms prop_exist_gain_bound
#print axioms legendre_quadratic
#print axioms prop_costs_ii
#print axioms prop_costs_iii
#print axioms prop_costs_iv
#print axioms prop_costs_v_pos
#print axioms prop_bill_scaling
#print axioms rms_cost_scaling
#print axioms witness_i
#print axioms witness_i_quadruple_k
#print axioms witness_ii
#print axioms witness_iii
#print axioms witness_universal_lb
#print axioms witness_finite_ii

end

end Result1
