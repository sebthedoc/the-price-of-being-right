import Mathlib

/-!
# Coarse Revenue Guarantee in First-Price Auctions Away from Common Values

Formalization of our partial resolution of the open question in:
  Linchen Zhang, "Coarse Revenue Guarantee in First Price Auction and Beyond",
  arXiv:2610.24901v1 [econ.TH] (17 Oct 2026), Section 7 (Theorem 4) & Section 10.

Printed open question:
  "Whether some other BCCE attains the bound is left open."
  (Conclusion: "Away from common values, the paper gives only a lower bound on the
   guarantee, and it is not known whether the bound is attained, or by which coupling
   of bids and values.")

Verdict formalized here (for two buyers: never attained by one equilibrium; as an
infimum, exact for one explicit prior; zero `sorry`, zero `native_decide`, standard
axioms only):

1. **First-price auction with even ties** (`fpaAlloc`, `fpaPayoff`, `fpaRev`).
2. **Revenue functional `R_mu_unif` (eqs. 8–9) and its properties:**
   - `R_mu_unif K := ∫ q in 0..1, max (q^2 / 2 - K) 0 / q`,
   - `R_mu_unif_strictAntiOn`: strictly decreasing on `[0, 1/2]`,
   - `R_mu_unif_eq_Rmu`: equals `(1 - vt^2)/4 + (vt^2/2) * log vt` at `K = vt^2 / 2`,
   - **`eq23_unif` (Appendix D eq. (23) proved in Lean!):** For any probability space
     `(Ω, P)` with `v ~ U[0, 1]` and `a_rival ≥ 0`, coarse obedience
     `∀ δ ∈ [0, 1], ∫ fpaPayoff v δ a_rival ∂P ≤ K` implies `R_mu_unif K ≤ ∫ a_rival ∂P`!
3. **Theorem 4 lower bound (`theorem4_lower_bound_unif_n2`):**
   For any two-buyer BCCE with uniform marginals `U[0, 1]` and `m₂ - 2 K̃ = R_mu_unif K̃`,
   `R_mu_unif K̃ ≤ ∫ fpaRev a₁ a₂ ∂P`.
4. **Part A (`exact_attainment_impossible_n2`):**
   For any two-buyer BCCE `(v₁, v₂, a₁, a₂)` with uniform marginals `U[0, 1]`,
   non-common values `1/2 < E[max(v₁, v₂)]`, and `m₂ - 2 K̃ = R_mu_unif K̃` (taking
   **no** eq. (23) or strict-decrease hypotheses: both are proved directly from
   coarse obedience and `R_mu_unif`!), `∫ fpaRev a₁ a₂ ∂P ≠ R_mu_unif K̃`.
5. **Part B (`pooling_reversal_attains_infimum`):**
   Explicit exchangeable pooling-reversal coupling `(v1, v2 vt)` with `μ = U[0, 1]`
   and `m₂ > m`, proving in ONE theorem:
   - uniform marginal of `v₂`,
   - `m₂ - 2 K̃ = R_mu_unif K̃`,
   - coarse obedience for **both** buyers (with integrability discharged!),
   - Theorem 4 lower bound `R_mu_unif K̃ ≤ actualRev vt ε`,
   - upper bound `actualRev vt ε < R_mu_unif K̃ + η` for every `η > 0`.
6. **Non-vacuity witness (`exact_attainment_impossible_witness_pooling`):**
   Instantiates **all** hypotheses of `exact_attainment_impossible_n2` simultaneously
   with the real Part B pooling-reversal coupling at `ε = vt^2 / 4`.
-/

noncomputable section
open Real MeasureTheory intervalIntegral Set Filter

namespace Zhang2026FPA

/-! ## First-Price Auction with Even Ties -/

/-- First-price auction allocation rule for two buyers with even tie-breaking. -/
def fpaAlloc (a₁ a₂ : ℝ) : ℝ :=
  if a₁ > a₂ then 1 else if a₁ = a₂ then (1 : ℝ) / 2 else 0

/-- Buyer's ex-post payoff in the two-buyer first-price auction. -/
def fpaPayoff (v a₁ a₂ : ℝ) : ℝ := fpaAlloc a₁ a₂ * (v - a₁)

/-- Seller's ex-post revenue in the two-buyer first-price auction. -/
def fpaRev (a₁ a₂ : ℝ) : ℝ := max a₁ a₂

/-- When bids are equal, even tie-breaking allocates `1/2` to each buyer. -/
lemma fpaAlloc_self (a : ℝ) : fpaAlloc a a = (1 : ℝ) / 2 := by
  simp [fpaAlloc]

/-- Exact surplus identity: sum of buyer payoffs equals winner's value minus revenue. -/
lemma fpaPayoff_sum (v₁ v₂ a₁ a₂ : ℝ) :
    fpaPayoff v₁ a₁ a₂ + fpaPayoff v₂ a₂ a₁ =
    fpaAlloc a₁ a₂ * v₁ + fpaAlloc a₂ a₁ * v₂ - fpaRev a₁ a₂ := by
  unfold fpaPayoff fpaAlloc fpaRev
  rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
  · have h1 : ¬ (a₁ > a₂) := not_lt.mpr hlt.le
    have h2 : a₁ ≠ a₂ := ne_of_lt hlt
    simp [h1, h2, hlt, max_eq_right hlt.le]
  · subst heq
    simp [max_self]; ring
  · have h1 : ¬ (a₂ > a₁) := not_lt.mpr hgt.le
    have h2 : a₂ ≠ a₁ := ne_of_lt hgt
    simp [hgt, h1, h2, max_eq_left hgt.le]

/-! ## Integral helpers -/

private lemma int_sub_const (a b c : ℝ) :
    ∫ x in a..b, (x - c) = (b ^ 2 - a ^ 2) / 2 - (b - a) * c := by
  have h := intervalIntegral.integral_sub (μ := volume) (a := a) (b := b)
    (continuous_id.intervalIntegrable a b) intervalIntegrable_const
    (f := fun x : ℝ => x) (g := fun _ => c)
  rw [h, integral_id, intervalIntegral.integral_const]
  simp [smul_eq_mul]

private lemma int_const_sub (a b c : ℝ) :
    ∫ x in a..b, (c - x) = (b - a) * c - (b ^ 2 - a ^ 2) / 2 := by
  have h := intervalIntegral.integral_sub (μ := volume) (a := a) (b := b)
    intervalIntegrable_const (continuous_id.intervalIntegrable a b)
    (f := fun _ => c) (g := fun x : ℝ => x)
  rw [h, integral_id, intervalIntegral.integral_const]
  simp [smul_eq_mul]

/-! ## Revenue Functional `R_μ(K)` for `μ = U[0, 1]` and Proof of Eq. (23) -/

/-- Uniform marginal `U[0, 1]` on a probability space `(Ω, P)`. -/
def IsUniform01 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (v : Ω → ℝ) : Prop :=
  Measurable v ∧ Measure.map v P = volume.restrict (Icc (0 : ℝ) 1)

/-- Paper's revenue functional `R_μ(K)` of equations (8)–(9) for `μ = U[0, 1]`
    (where `Φ_μ(q) = q^2 / 2`). -/
def R_mu_unif (K : ℝ) : ℝ := ∫ q in (0 : ℝ)..1, max (q ^ 2 / 2 - K) 0 / q

/-- The quantile bidding rule `ψ(x) = (x^2 - vt^2) / (2x)` for `x ∈ [vt, 1]`. -/
def psi (vt x : ℝ) : ℝ := (x ^ 2 - vt ^ 2) / (2 * x)

/-- Exact closed form of `R_mu(vt^2 / 2)` for `μ = U[0, 1]`. -/
def Rmu (vt : ℝ) : ℝ := (1 - vt ^ 2) / 4 + vt ^ 2 / 2 * Real.log vt

/-- Proof that `R_mu_unif (vt^2 / 2) = Rmu vt`, connecting directly to eqs. (8)–(9). -/
theorem R_mu_unif_eq_Rmu {vt : ℝ} (hvt0 : 0 < vt) (hvt1 : vt ≤ 1) :
    R_mu_unif (vt ^ 2 / 2) = Rmu vt := by
  unfold R_mu_unif
  have hzero : EqOn (fun q : ℝ => max (q ^ 2 / 2 - vt ^ 2 / 2) 0 / q) (fun _ => 0) (uIcc 0 vt) := by
    rw [uIcc_of_le hvt0.le]
    intro q hq
    dsimp only
    have hle : q ^ 2 / 2 - vt ^ 2 / 2 ≤ 0 := by nlinarith [hq.1, hq.2]
    rw [max_eq_right hle, zero_div]
  have hpos : EqOn (fun q : ℝ => max (q ^ 2 / 2 - vt ^ 2 / 2) 0 / q) (psi vt) (uIcc vt 1) := by
    rw [uIcc_of_le hvt1]
    intro q hq
    dsimp only
    have hge : 0 ≤ q ^ 2 / 2 - vt ^ 2 / 2 := by nlinarith [hq.1]
    rw [max_eq_left hge]
    unfold psi
    ring
  have hcont_pos : ContinuousOn (fun q => q / 2 - vt ^ 2 / 2 * q⁻¹) (uIcc vt 1) := by
    rw [uIcc_of_le hvt1]
    refine (continuousOn_id.div_const 2).sub (continuousOn_const.mul ?_)
    exact continuousOn_inv₀.mono (fun x hx => ne_of_gt (lt_of_lt_of_le hvt0 hx.1))
  have hpsi_eq : EqOn (psi vt) (fun q => q / 2 - vt ^ 2 / 2 * q⁻¹) (uIcc vt 1) := by
    rw [uIcc_of_le hvt1]
    intro q hq
    have hqpos : 0 < q := lt_of_lt_of_le hvt0 hq.1
    unfold psi; field_simp
  have hi1 : IntervalIntegrable (fun q : ℝ => max (q ^ 2 / 2 - vt ^ 2 / 2) 0 / q) volume 0 vt :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun q hq => (hzero (uIoc_subset_uIcc hq)).symm)
  have hi2 : IntervalIntegrable (fun q : ℝ => max (q ^ 2 / 2 - vt ^ 2 / 2) 0 / q) volume vt 1 :=
    (hcont_pos.intervalIntegrable).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun q hq =>
        (hpsi_eq (uIoc_subset_uIcc hq)).symm.trans (hpos (uIoc_subset_uIcc hq)).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, zero_add]
  rw [intervalIntegral.integral_congr hpos, intervalIntegral.integral_congr hpsi_eq]
  rw [intervalIntegral.integral_sub (μ := volume) (a := vt) (b := 1)
        (f := fun q : ℝ => q / 2) (g := fun q : ℝ => vt ^ 2 / 2 * q⁻¹)
        (continuousOn_id.div_const 2).intervalIntegrable]
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    rw [integral_id, integral_inv_of_pos hvt0 (by norm_num : (0 : ℝ) < 1)]
    unfold Rmu; simp; ring
  · refine (continuousOn_const.mul ?_).intervalIntegrable
    rw [uIcc_of_le hvt1]
    exact continuousOn_inv₀.mono (fun x hx => ne_of_gt (lt_of_lt_of_le hvt0 hx.1))

/-- `R_mu_unif K = 0` for `K ≥ 1/2`. -/
lemma R_mu_unif_eq_zero_of_ge_half {K : ℝ} (hK : (1 : ℝ) / 2 ≤ K) : R_mu_unif K = 0 := by
  unfold R_mu_unif
  have hz : EqOn (fun q : ℝ => max (q ^ 2 / 2 - K) 0 / q) (fun _ => 0) (uIcc 0 1) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro q hq; dsimp only
    rw [max_eq_right (by nlinarith [hq.1, hq.2]), zero_div]
  rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]

/-- `R_mu_unif` is **strictly decreasing** on `(0, 1/2)`. -/
theorem R_mu_unif_strict_dec_pos {K_tilde : ℝ} (hK0 : 0 < K_tilde) (hK1 : K_tilde < 1 / 2)
    {K : ℝ} (hK_pos : 0 < K) (hKlt : K < K_tilde) :
    R_mu_unif K_tilde < R_mu_unif K := by
  set vt := Real.sqrt (2 * K_tilde)
  have hvt0 : 0 < vt := Real.sqrt_pos.mpr (by linarith)
  have hvt1 : vt < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]; linarith
  have hvt_sq : vt ^ 2 = 2 * K_tilde := Real.sq_sqrt (by linarith)
  have hint_pos : ∀ c : ℝ, 0 < c →
      IntervalIntegrable (fun q : ℝ => max (q ^ 2 / 2 - c) 0 / q) volume 0 1 := by
    intro c hc
    by_cases hc_hi : 1 / 2 ≤ c
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc fun q hq => ?_)
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hq
      dsimp only; rw [max_eq_right (by nlinarith [hq.1, hq.2]), zero_div]
    · push Not at hc_hi
      set r := Real.sqrt (2 * c)
      have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hr1 : r < 1 := by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]; linarith
      have hr_sq : r ^ 2 = 2 * c := Real.sq_sqrt (by linarith)
      have h1 : IntervalIntegrable (fun q : ℝ => max (q ^ 2 / 2 - c) 0 / q) volume 0 r :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
          (ae_restrict_of_forall_mem measurableSet_uIoc fun q hq => by
            rw [uIoc_of_le hr0.le] at hq
            dsimp only; rw [max_eq_right (by nlinarith [hq.1, hq.2]), zero_div])
      have hcont : ContinuousOn (fun q : ℝ => max (q ^ 2 / 2 - c) 0 / q) (uIcc r 1) := by
        rw [uIcc_of_le hr1.le]
        have hnum : ContinuousOn (fun q : ℝ => max (q ^ 2 / 2 - c) 0) (Icc r 1) :=
          continuous_max.comp_continuousOn
            ((((continuousOn_pow 2).div_const (2 : ℝ)).sub continuousOn_const).prodMk continuousOn_const)
        exact ContinuousOn.div hnum continuousOn_id (fun q hq => ne_of_gt (lt_of_lt_of_le hr0 hq.1))
      exact h1.trans hcont.intervalIntegrable
  have hi_t := hint_pos K_tilde hK0
  have hi_k := hint_pos K hK_pos
  have hsplit_t : R_mu_unif K_tilde =
      (∫ q in (0 : ℝ)..vt, max (q ^ 2 / 2 - K_tilde) 0 / q) +
      (∫ q in vt..1, max (q ^ 2 / 2 - K_tilde) 0 / q) := by
    unfold R_mu_unif
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi_t.mono_set (by rw [uIcc_of_le hvt0.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right hvt1.le))
          (hi_t.mono_set (by rw [uIcc_of_le hvt1.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left hvt0.le))]
  have hsplit_k : R_mu_unif K =
      (∫ q in (0 : ℝ)..vt, max (q ^ 2 / 2 - K) 0 / q) +
      (∫ q in vt..1, max (q ^ 2 / 2 - K) 0 / q) := by
    unfold R_mu_unif
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi_k.mono_set (by rw [uIcc_of_le hvt0.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right hvt1.le))
          (hi_k.mono_set (by rw [uIcc_of_le hvt1.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left hvt0.le))]
  rw [hsplit_t, hsplit_k]
  have hle1 : ∫ q in (0 : ℝ)..vt, max (q ^ 2 / 2 - K_tilde) 0 / q ≤
              ∫ q in (0 : ℝ)..vt, max (q ^ 2 / 2 - K) 0 / q := by
    refine intervalIntegral.integral_mono_on hvt0.le
      (hi_t.mono_set (by rw [uIcc_of_le hvt0.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right hvt1.le))
      (hi_k.mono_set (by rw [uIcc_of_le hvt0.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right hvt1.le)) ?_
    intro q hq
    exact div_le_div_of_nonneg_right (max_le_max_right 0 (by linarith)) hq.1
  have hlt2 : ∫ q in vt..1, max (q ^ 2 / 2 - K_tilde) 0 / q <
              ∫ q in vt..1, max (q ^ 2 / 2 - K) 0 / q := by
    have ht_int := hi_t.mono_set (by rw [uIcc_of_le hvt1.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left hvt0.le)
    have hk_int := hi_k.mono_set (by rw [uIcc_of_le hvt1.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left hvt0.le)
    have hdiff_ge : ∀ q ∈ Icc vt 1,
        K_tilde - K ≤ max (q ^ 2 / 2 - K) 0 / q - max (q ^ 2 / 2 - K_tilde) 0 / q := by
      intro q hq
      have hqpos : 0 < q := lt_of_lt_of_le hvt0 hq.1
      have h1 : 0 ≤ q ^ 2 / 2 - K_tilde := by nlinarith [hq.1]
      have h2 : 0 ≤ q ^ 2 / 2 - K := by linarith
      rw [max_eq_left h1, max_eq_left h2, ← sub_div]
      have hnum : (q ^ 2 / 2 - K) - (q ^ 2 / 2 - K_tilde) = K_tilde - K := by ring
      rw [hnum, le_div_iff₀ hqpos]; nlinarith [hq.2]
    have hmono : ∫ q in vt..1, (K_tilde - K) ≤
        ∫ q in vt..1, (max (q ^ 2 / 2 - K) 0 / q - max (q ^ 2 / 2 - K_tilde) 0 / q) :=
      intervalIntegral.integral_mono_on hvt1.le intervalIntegrable_const (hk_int.sub ht_int) hdiff_ge
    rw [intervalIntegral.integral_const, intervalIntegral.integral_sub hk_int ht_int] at hmono
    simp [smul_eq_mul] at hmono
    nlinarith
  linarith

/-- Elementary rearrangement inequality for `v ~ U[0, 1]`:
    for any measurable set `A`, `∫_A v dP ≥ P(A)^2 / 2`. -/
lemma uniform_bottom_quantile_lb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (v : Ω → ℝ)
    (hv : IsUniform01 P v) (A : Set Ω) (hA : MeasurableSet A) :
    (P A).toReal ^ 2 / 2 ≤ ∫ ω in A, v ω ∂P := by
  set q : ℝ := (P A).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := by
    have : P A ≤ P univ := measure_mono (subset_univ A)
    have h1 : P univ = 1 := measure_univ
    rw [h1] at this
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have hv_meas : Measurable v := hv.1
  have hmap : Measure.map v P = volume.restrict (Icc (0 : ℝ) 1) := hv.2
  have hv_int : Integrable v P := by
    have h1 : Integrable id (Measure.map v P) := by
      rw [hv.2]; exact (continuous_id.continuousOn).integrableOn_Icc
    have h2 : Integrable (fun x : ℝ => x) (Measure.map v P) := h1
    exact (integrable_map_measure aestronglyMeasurable_id hv_meas.aemeasurable).mp h2
  set B : Set Ω := v ⁻¹' Icc 0 q
  have hB : MeasurableSet B := measurableSet_Icc.preimage hv_meas
  have hPB : (P B).toReal = q := by
    have h1 : P B = (Measure.map v P) (Icc 0 q) := by
      rw [Measure.map_apply hv_meas measurableSet_Icc]
    rw [h1, hmap, Measure.restrict_apply measurableSet_Icc]
    have hsub : Icc 0 q ∩ Icc 0 1 = Icc 0 q := inter_eq_left.mpr (Icc_subset_Icc_right hq1)
    rw [hsub, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hq0]
  have hint_B : ∫ ω in B, v ω ∂P = q ^ 2 / 2 := by
    have h1 : ∫ ω in B, v ω ∂P = ∫ x in Icc (0 : ℝ) q, x ∂(Measure.map v P) := by
      rw [← MeasureTheory.integral_indicator hB, ← MeasureTheory.integral_indicator measurableSet_Icc]
      have hcomp : (fun ω => (Icc (0 : ℝ) q).indicator (fun x : ℝ => x) (v ω)) = B.indicator v := by
        ext ω; simp [B, Set.indicator]
      rw [← hcomp]
      exact (MeasureTheory.integral_map hv_meas.aemeasurable
        ((aestronglyMeasurable_id).indicator measurableSet_Icc)).symm
    rw [h1, hmap, Measure.restrict_restrict measurableSet_Icc]
    have hsub : Icc (0 : ℝ) q ∩ Icc 0 1 = Icc 0 q := inter_eq_left.mpr (Icc_subset_Icc_right hq1)
    rw [hsub, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hq0,
        integral_id]
    ring
  -- Pointwise inequality: (v ω - q) * (1_A ω - 1_B ω) ≥ 0 whenever v ω ∈ [0, 1]!
  have hpt : ∀ᵐ ω ∂P, 0 ≤ (v ω - q) * (A.indicator (fun _ => (1 : ℝ)) ω -
                                         B.indicator (fun _ => (1 : ℝ)) ω) := by
    have hmem : ∀ᵐ ω ∂P, v ω ∈ Icc (0 : ℝ) 1 := by
      have : (Measure.map v P) (Icc 0 1)ᶜ = 0 := by
        rw [hmap, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
      rw [Measure.map_apply hv_meas measurableSet_Icc.compl] at this
      exact (ae_iff).mpr this
    filter_upwards [hmem] with ω hω
    by_cases hAω : ω ∈ A <;> by_cases hBω : ω ∈ B
    · simp [hAω, hBω]
    · have hvgt : q < v ω := by
        by_contra hle; push Not at hle; exact hBω ⟨hω.1, hle⟩
      simp [hAω, hBω]; linarith
    · have hvle : v ω ≤ q := hBω.2
      simp [hAω, hBω]; linarith
    · simp [hAω, hBω]
  have hnonneg : 0 ≤ ∫ ω, (v ω - q) * (A.indicator (fun _ => (1 : ℝ)) ω -
                                       B.indicator (fun _ => (1 : ℝ)) ω) ∂P :=
    integral_nonneg_of_ae hpt
  have hA_int : Integrable (A.indicator v) P := hv_int.indicator hA
  have hB_int : Integrable (B.indicator v) P := hv_int.indicator hB
  have h1A_int : Integrable (A.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hA
  have h1B_int : Integrable (B.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hB
  have hexp : (fun ω => (v ω - q) * (A.indicator (fun _ => (1 : ℝ)) ω -
                                     B.indicator (fun _ => (1 : ℝ)) ω)) =
              (fun ω => (A.indicator v ω - B.indicator v ω) -
                        q * (A.indicator (fun _ => (1 : ℝ)) ω -
                             B.indicator (fun _ => (1 : ℝ)) ω)) := by
    ext ω; by_cases hAω : ω ∈ A <;> by_cases hBω : ω ∈ B <;> simp [hAω, hBω]; ring
  rw [hexp,
      integral_sub (f := fun ω => A.indicator v ω - B.indicator v ω)
        (g := fun ω => q * (A.indicator (fun _ => (1 : ℝ)) ω - B.indicator (fun _ => (1 : ℝ)) ω))
        (hA_int.sub hB_int) ((h1A_int.sub h1B_int).const_mul q),
      integral_sub hA_int hB_int, MeasureTheory.integral_const_mul, integral_sub h1A_int h1B_int] at hnonneg
  have h1A_val : ∫ a, A.indicator (fun _ => (1 : ℝ)) a ∂P = (P A).toReal := by
    change ∫ a, A.indicator (1 : Ω → ℝ) a ∂P = (P A).toReal
    rw [integral_indicator_one hA, measureReal_def]
  have h1B_val : ∫ a, B.indicator (fun _ => (1 : ℝ)) a ∂P = (P B).toReal := by
    change ∫ a, B.indicator (1 : Ω → ℝ) a ∂P = (P B).toReal
    rw [integral_indicator_one hB, measureReal_def]
  rw [MeasureTheory.integral_indicator hA, MeasureTheory.integral_indicator hB,
      h1A_val, h1B_val, hPB, hint_B] at hnonneg
  linarith

/-- **Appendix D eq. (23) proved in Lean for `μ = U[0, 1]`!**
    On any probability space `(Ω, P)` with `v ~ U[0, 1]` and `a_rival ≥ 0`, if the buyer's
    equilibrium payoff `K` satisfies coarse obedience `∫ fpaPayoff v δ a_rival ∂P ≤ K` for
    every `δ ∈ [0, 1]` (with `0 < K < 1/2`), then `R_mu_unif K ≤ ∫ a_rival ∂P`. -/
theorem eq23_unif {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (v a_rival : Ω → ℝ) (K : ℝ)
    (hv : IsUniform01 P v)
    (ha_meas : Measurable a_rival)
    (ha_nn : ∀ ω, 0 ≤ a_rival ω)
    (ha_int : Integrable a_rival P)
    (hK_pos : 0 < K) (hK_lt : K < 1 / 2)
    (hobey : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∫ ω, fpaPayoff (v ω) δ (a_rival ω) ∂P ≤ K) :
    R_mu_unif K ≤ ∫ ω, a_rival ω ∂P := by
  set q₀ : ℝ := Real.sqrt (2 * K)
  have hq₀_pos : 0 < q₀ := Real.sqrt_pos.mpr (by linarith)
  have hq₀_lt1 : q₀ < 1 := by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]; linarith
  have hq₀_sq : q₀ ^ 2 = 2 * K := Real.sq_sqrt (by linarith)
  let b : ℝ → ℝ := fun q => q / 2 - K / q
  have hb_zero : b q₀ = 0 := by
    dsimp [b]; field_simp [ne_of_gt hq₀_pos]; linarith [hq₀_sq]
  have hb_pos_of_gt : ∀ q : ℝ, q₀ < q → 0 < b q := by
    intro q hq
    have hq_pos : 0 < q := lt_trans hq₀_pos hq
    dsimp [b]; rw [sub_pos, div_lt_div_iff₀ hq_pos two_pos]; nlinarith [hq₀_sq]
  have hb_lt1 : ∀ q : ℝ, q₀ ≤ q → q ≤ 1 → b q < 1 := by
    intro q hq0 hq1
    have hq_pos : 0 < q := lt_of_lt_of_le hq₀_pos hq0
    have : 0 ≤ K / q := div_nonneg hK_pos.le hq_pos.le
    dsimp [b]; linarith
  -- v ∈ [0, 1] a.e.
  have hv_mem : ∀ᵐ ω ∂P, v ω ∈ Icc (0 : ℝ) 1 := by
    have : (Measure.map v P) (Icc 0 1)ᶜ = 0 := by
      rw [hv.2, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
    rw [Measure.map_apply hv.1 measurableSet_Icc.compl] at this
    exact (ae_iff).mpr this
  -- Step 1: By DCT as δ ↓ b(q), ∫_{a_rival ≤ b(q)} (v - b(q)) dP ≤ K for every q ∈ [q₀, 1].
  have hstrict_obey : ∀ q : ℝ, q₀ ≤ q → q ≤ 1 →
      ∫ ω in {ω | a_rival ω ≤ b q}, (v ω - b q) ∂P ≤ K := by
    intro q hq0 hq1
    have hb_nn : 0 ≤ b q := by
      rcases eq_or_lt_of_le hq0 with rfl | hgt
      · linarith [hb_zero]
      · exact (hb_pos_of_gt q hgt).le
    have hb_lt : b q < 1 := hb_lt1 q hq0 hq1
    let δ : ℕ → ℝ := fun n => b q + (1 - b q) / (n + 2 : ℝ)
    have hδ_gt : ∀ n, b q < δ n := fun n => by
      dsimp [δ]; linarith [div_pos (by linarith : 0 < 1 - b q) (by positivity : (0 : ℝ) < n + 2)]
    have hδ_le1 : ∀ n, δ n ≤ 1 := fun n => by
      dsimp [δ]
      have : (1 - b q) / (n + 2 : ℝ) ≤ 1 - b q := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 2)]; nlinarith
      linarith
    have hδ_nn : ∀ n, 0 ≤ δ n := fun n => le_trans hb_nn (hδ_gt n).le
    have hδ_tend : Tendsto δ atTop (nhds (b q)) := by
      dsimp [δ]
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    have htend_pt : ∀ᵐ ω ∂P,
        Tendsto (fun n => fpaPayoff (v ω) (δ n) (a_rival ω)) atTop
                (nhds (if a_rival ω ≤ b q then v ω - b q else 0)) := by
      filter_upwards [hv_mem] with ω _
      by_cases hle : a_rival ω ≤ b q
      · simp only [hle, ite_true]
        have heq : (fun n => fpaPayoff (v ω) (δ n) (a_rival ω)) = (fun n => v ω - δ n) := by
          ext n; unfold fpaPayoff fpaAlloc; simp [lt_of_le_of_lt hle (hδ_gt n)]
        rw [heq]; exact tendsto_const_nhds.sub hδ_tend
      · simp only [hle, ite_false]
        push Not at hle
        have hlt_ev : ∀ᶠ n in atTop, δ n < a_rival ω :=
          hδ_tend.eventually (gt_mem_nhds hle)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlt_ev] with n hn
        unfold fpaPayoff fpaAlloc
        simp [not_lt.mpr hn.le, ne_of_lt hn]
    have hmeas_n : ∀ n, AEStronglyMeasurable (fun ω => fpaPayoff (v ω) (δ n) (a_rival ω)) P := by
      intro n
      have h1 : Measurable (fun ω => fpaAlloc (δ n) (a_rival ω)) := by
        unfold fpaAlloc
        refine Measurable.ite (measurableSet_lt ha_meas measurable_const) measurable_const ?_
        exact Measurable.ite (measurableSet_eq_fun measurable_const ha_meas) measurable_const measurable_const
      exact (h1.mul (hv.1.sub measurable_const)).aestronglyMeasurable
    have hbound : ∀ n, ∀ᵐ ω ∂P, ‖fpaPayoff (v ω) (δ n) (a_rival ω)‖ ≤ (1 : ℝ) := by
      intro n
      filter_upwards [hv_mem] with ω hω
      unfold fpaPayoff fpaAlloc
      have hv_diff : |v ω - δ n| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hω.1, hω.2, hδ_nn n, hδ_le1 n]
      split_ifs <;> simp <;> linarith
    have htend_int : Tendsto (fun n => ∫ ω, fpaPayoff (v ω) (δ n) (a_rival ω) ∂P) atTop
        (nhds (∫ ω, (if a_rival ω ≤ b q then v ω - b q else 0) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hmeas_n
        (integrable_const (1 : ℝ)) hbound htend_pt
    have hle_K : ∫ ω, (if a_rival ω ≤ b q then v ω - b q else 0) ∂P ≤ K :=
      le_of_tendsto htend_int (Eventually.of_forall fun n => hobey (δ n) (hδ_nn n) (hδ_le1 n))
    have hset : (fun ω => if a_rival ω ≤ b q then v ω - b q else 0) =
                {ω | a_rival ω ≤ b q}.indicator (fun ω => v ω - b q) := by
      ext ω; simp [Set.indicator]
    rw [hset, MeasureTheory.integral_indicator (measurableSet_le ha_meas measurable_const)] at hle_K
    exact hle_K
  -- Step 2: Survival bound P(a_rival > b q) ≥ 1 - q for every q ∈ [q₀, 1].
  have hsurv : ∀ q : ℝ, q₀ ≤ q → q ≤ 1 → 1 - q ≤ (P {ω | b q < a_rival ω}).toReal := by
    intro q hq0 hq1
    set A : Set Ω := {ω | a_rival ω ≤ b q}
    have hA : MeasurableSet A := measurableSet_le ha_meas measurable_const
    have hcompl : {ω | b q < a_rival ω} = Aᶜ := by ext ω; simp [A, not_le]
    have hPA_le : (P A).toReal ≤ q := by
      set g : ℝ := (P A).toReal
      have hlb : g ^ 2 / 2 ≤ ∫ ω in A, v ω ∂P := uniform_bottom_quantile_lb P v hv A hA
      have hv_int_A : IntegrableOn v A P := by
        have hv_int : Integrable v P := by
          have h1 : Integrable (fun x : ℝ => x) (Measure.map v P) := by
            rw [hv.2]; exact (continuous_id.continuousOn).integrableOn_Icc
          exact (integrable_map_measure aestronglyMeasurable_id hv.1.aemeasurable).mp h1
        exact hv_int.integrableOn
      have hsub : ∫ ω in A, (v ω - b q) ∂P = (∫ ω in A, v ω ∂P) - b q * g := by
        rw [integral_sub hv_int_A (integrable_const (b q)), setIntegral_const]
        simp [smul_eq_mul, measureReal_def, mul_comm, g]
      have hquad : g ^ 2 / 2 - b q * g ≤ K := by
        have := hstrict_obey q hq0 hq1; linarith
      by_contra hgt; push Not at hgt
      have hq_pos : 0 < q := lt_of_lt_of_le hq₀_pos hq0
      have hdiff : g ^ 2 / 2 - b q * g - K = g * (g - q) / 2 + (g - q) * K / q := by
        dsimp [b]; field_simp [ne_of_gt hq_pos]; ring
      have hpos : 0 < g * (g - q) / 2 + (g - q) * K / q := by
        have h1 : 0 < g - q := by linarith
        have h2 : 0 < g := lt_trans hq_pos hgt
        positivity
      linarith
    have hcompl_eq : (P Aᶜ).toReal = 1 - (P A).toReal := by
      have h1 : P Aᶜ = P univ - P A := by
        rw [measure_compl hA (measure_ne_top P A)]
      rw [h1, ENNReal.toReal_sub_of_le (measure_mono (subset_univ A)) (measure_ne_top P univ)]
      simp [measure_univ]
    rw [hcompl, hcompl_eq]; linarith
  -- Step 3: Riemann-sum lower bound using Markov's inequality on telescoping steps of b!
  have hb_mono : ∀ x y : ℝ, q₀ ≤ x → x ≤ y → b x ≤ b y := by
    intro x y hx hxy
    have hx_pos : 0 < x := lt_of_lt_of_le hq₀_pos hx
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    dsimp [b]
    have h1 : K / y ≤ K / x := div_le_div_of_nonneg_left hK_pos.le hx_pos hxy
    linarith
  have hstep_sum : ∀ M : ℕ, 0 < M →
      R_mu_unif K - (1 - q₀) / M * b 1 ≤ ∫ ω, a_rival ω ∂P := by
    intro M hM
    set h : ℝ := (1 - q₀) / M
    have hh_pos : 0 < h := div_pos (by linarith) (Nat.cast_pos.mpr hM)
    let q : ℕ → ℝ := fun j => q₀ + j * h
    have hq_lo : ∀ j, q₀ ≤ q j := fun j => by
      dsimp [q]; linarith [mul_nonneg (Nat.cast_nonneg j) hh_pos.le]
    have hq_hi : ∀ j ≤ M, q j ≤ 1 := fun j hj => by
      dsimp [q, h]
      have : (j : ℝ) * ((1 - q₀) / M) ≤ 1 - q₀ := by
        have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
        rw [← mul_div_assoc, div_le_iff₀ hM_pos]
        have : (j : ℝ) ≤ M := Nat.cast_le.mpr hj
        nlinarith
      linarith
    have hq_0 : q 0 = q₀ := by simp [q]
    have hq_M : q M = 1 := by
      dsimp [q, h]; field_simp [ne_of_gt (Nat.cast_pos.mpr hM)]; ring
    -- Pointwise lower bound on a_rival ω by telescoping step indicator!
    have hpt_lb : ∀ ω,
        ∑ j ∈ Finset.range M, (b (q (j + 1)) - b (q j)) *
          ({ω' | b (q (j + 1)) < a_rival ω'}.indicator (fun _ => (1 : ℝ)) ω) ≤ a_rival ω := by
      intro ω
      -- Split: let S be the prefix of indices j where b (q (j + 1)) < a_rival ω.
      have hterm : ∀ j ∈ Finset.range M,
          (b (q (j + 1)) - b (q j)) *
            ({ω' | b (q (j + 1)) < a_rival ω'}.indicator (fun _ => (1 : ℝ)) ω) ≤
          min (a_rival ω) (b (q (j + 1))) - min (a_rival ω) (b (q j)) := by
        intro j _
        have hble : b (q j) ≤ b (q (j + 1)) :=
          hb_mono (q j) (q (j + 1)) (hq_lo j) (by dsimp [q]; push_cast; linarith)
        by_cases hgt : b (q (j + 1)) < a_rival ω
        · have hmem : ω ∈ {ω' | b (q (j + 1)) < a_rival ω'} := hgt
          rw [Set.indicator_of_mem hmem, mul_one, min_eq_right hgt.le, min_eq_right (le_trans hble hgt.le)]
        · have hnm : ω ∉ {ω' | b (q (j + 1)) < a_rival ω'} := hgt
          rw [Set.indicator_of_notMem hnm, mul_zero]
          have : min (a_rival ω) (b (q j)) ≤ min (a_rival ω) (b (q (j + 1))) :=
            min_le_min_left _ hble
          linarith
      calc ∑ j ∈ Finset.range M, (b (q (j + 1)) - b (q j)) *
              ({ω' | b (q (j + 1)) < a_rival ω'}.indicator (fun _ => (1 : ℝ)) ω)
          ≤ ∑ j ∈ Finset.range M, (min (a_rival ω) (b (q (j + 1))) - min (a_rival ω) (b (q j))) :=
            Finset.sum_le_sum hterm
        _ = min (a_rival ω) (b (q M)) - min (a_rival ω) (b (q 0)) := by
            rw [Finset.sum_range_sub (fun j => min (a_rival ω) (b (q j))) M]
        _ = min (a_rival ω) (b 1) := by
            rw [hq_M, hq_0, hb_zero, min_eq_right (ha_nn ω), sub_zero]
        _ ≤ a_rival ω := min_le_left _ _
    have hsum_le_int :
        ∑ j ∈ Finset.range M, (b (q (j + 1)) - b (q j)) * (1 - q (j + 1)) ≤
        ∫ ω, a_rival ω ∂P := by
      have hint_j : ∀ j ∈ Finset.range M,
          Integrable (fun ω => (b (q (j + 1)) - b (q j)) *
            ({ω' | b (q (j + 1)) < a_rival ω'}.indicator (fun _ => (1 : ℝ)) ω)) P := by
        intro j _
        exact ((integrable_const (1 : ℝ)).indicator
          (measurableSet_lt measurable_const ha_meas)).const_mul _
      have hint_sum : ∀ s : Finset ℕ,
          (∀ j ∈ s, Integrable (fun ω => (b (q (j + 1)) - b (q j)) *
            ({ω' | b (q (j + 1)) < a_rival ω'}.indicator (fun _ => (1 : ℝ)) ω)) P) →
          Integrable (fun ω => ∑ j ∈ s, (b (q (j + 1)) - b (q j)) *
            ({ω' | b (q (j + 1)) < a_rival ω'}.indicator (fun _ => (1 : ℝ)) ω)) P ∧
          ∫ ω, ∑ j ∈ s, (b (q (j + 1)) - b (q j)) *
            ({ω' | b (q (j + 1)) < a_rival ω'}.indicator (fun _ => (1 : ℝ)) ω) ∂P =
          ∑ j ∈ s, ∫ ω, (b (q (j + 1)) - b (q j)) *
            ({ω' | b (q (j + 1)) < a_rival ω'}.indicator (fun _ => (1 : ℝ)) ω) ∂P := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a t hat ih =>
          have ha_i := hs a (Finset.mem_cons_self a t)
          have ⟨ht_i, ht_eq⟩ := ih (fun j hj => hs j (Finset.mem_cons_of_mem hj))
          simp_rw [Finset.sum_cons]
          exact ⟨ha_i.add ht_i, by rw [integral_add ha_i ht_i, ht_eq]⟩
      obtain ⟨hsi, hseq⟩ := hint_sum (Finset.range M) hint_j
      have h1 := integral_mono hsi ha_int hpt_lb
      rw [hseq] at h1
      refine le_trans ?_ h1
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_lt : j < M := Finset.mem_range.mp hj
      have h1_val : ∫ a, ({ω' | b (q (j + 1)) < a_rival ω'}.indicator (fun _ => (1 : ℝ)) a) ∂P =
                    (P {ω' | b (q (j + 1)) < a_rival ω'}).toReal := by
        change ∫ a, ({ω' | b (q (j + 1)) < a_rival ω'}.indicator (1 : Ω → ℝ) a) ∂P = _
        rw [integral_indicator_one (measurableSet_lt measurable_const ha_meas), measureReal_def]
      rw [MeasureTheory.integral_const_mul, h1_val]
      have hbd := hsurv (q (j + 1)) (hq_lo (j + 1)) (hq_hi (j + 1) hj_lt)
      have hble : 0 ≤ b (q (j + 1)) - b (q j) :=
        sub_nonneg.mpr (hb_mono (q j) (q (j + 1)) (hq_lo j) (by dsimp [q]; push_cast; linarith))
      exact mul_le_mul_of_nonneg_left hbd hble
    -- Compare the telescoping sum with ∫_{q₀}^1 (1 - t) b'(t) dt = R_mu_unif K!
    have hb_deriv_int : ∀ x y : ℝ, q₀ ≤ x → x ≤ y →
        ∫ t in x..y, (1 / 2 + K / t ^ 2) = b y - b x := by
      intro x y hx hxy
      have hx_pos : 0 < x := lt_of_lt_of_le hq₀_pos hx
      have hderiv : ∀ t ∈ uIcc x y, HasDerivAt b (1 / 2 + K / t ^ 2) t := by
        intro t ht
        rw [uIcc_of_le hxy] at ht
        have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hx_pos ht.1)
        have h1 : HasDerivAt (fun s => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
        have h2 : HasDerivAt (fun s => K / s) (-(K / t ^ 2)) t := by
          have := (hasDerivAt_inv ht_ne).const_mul K
          simpa [div_eq_mul_inv, neg_div] using this
        have hsub : HasDerivAt (fun s => s / 2 - K / s) (1 / 2 - -(K / t ^ 2)) t := h1.sub h2
        simpa [b, sub_neg_eq_add] using hsub
      have hcont : IntervalIntegrable (fun t => 1 / 2 + K / t ^ 2) volume x y := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hxy]
        exact continuousOn_const.add (continuousOn_const.div (continuousOn_pow 2)
          (fun t ht => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hx_pos ht.1))))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
    -- Integration by parts identity: ∫_{q₀}^1 (1 - t) b'(t) dt = ∫_{q₀}^1 b(t) dt = R_mu_unif K.
    have hR_eq_ibp : ∫ t in q₀..1, (1 - t) * (1 / 2 + K / t ^ 2) = R_mu_unif K := by
      have hderiv : ∀ t ∈ uIcc q₀ 1,
          HasDerivAt (fun s => (1 - s) * b s) (-(b t) + (1 - t) * (1 / 2 + K / t ^ 2)) t := by
        intro t ht
        rw [uIcc_of_le hq₀_lt1.le] at ht
        have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hq₀_pos ht.1)
        have hd1 : HasDerivAt (fun s => 1 - s) (-1) t := by
          have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          change HasDerivAt (fun s => 1 - s) (0 - 1) t at this
          simpa using this
        have hd2 : HasDerivAt b (1 / 2 + K / t ^ 2) t := by
          have h1 : HasDerivAt (fun s => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
          have h2 : HasDerivAt (fun s => K / s) (-(K / t ^ 2)) t := by
            have := (hasDerivAt_inv ht_ne).const_mul K
            simpa [div_eq_mul_inv, neg_div] using this
          have hsub : HasDerivAt (fun s => s / 2 - K / s) (1 / 2 - -(K / t ^ 2)) t := h1.sub h2
          simpa [b, sub_neg_eq_add] using hsub
        have hmul := hd1.mul hd2
        change HasDerivAt (fun s => (1 - s) * b s) (-1 * b t + (1 - t) * (1 / 2 + K / t ^ 2)) t at hmul
        simpa [neg_one_mul] using hmul
      have hcont_b : IntervalIntegrable b volume q₀ 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hq₀_lt1.le]
        exact (continuousOn_id.div_const 2).sub
          (continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (lt_of_lt_of_le hq₀_pos ht.1)))
      have hcont_rhs : IntervalIntegrable (fun t => (1 - t) * (1 / 2 + K / t ^ 2)) volume q₀ 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hq₀_lt1.le]
        exact (continuousOn_const.sub continuousOn_id).mul
          (continuousOn_const.add (continuousOn_const.div (continuousOn_pow 2)
            (fun t ht => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hq₀_pos ht.1)))))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_b.neg.add hcont_rhs)
      rw [intervalIntegral.integral_add (f := fun y => -b y)
            (g := fun y => (1 - y) * (1 / 2 + K / y ^ 2)) hcont_b.neg hcont_rhs,
          intervalIntegral.integral_neg] at hftc
      have hzero_bdry : (1 - 1) * b 1 - (1 - q₀) * b q₀ = 0 := by
        rw [hb_zero]; ring
      rw [hzero_bdry] at hftc
      have hR_eq_b : R_mu_unif K = ∫ t in q₀..1, b t := by
        unfold R_mu_unif
        have hzero : EqOn (fun q : ℝ => max (q ^ 2 / 2 - K) 0 / q) (fun _ => 0) (uIcc 0 q₀) := by
          rw [uIcc_of_le hq₀_pos.le]; intro t ht; dsimp only
          rw [max_eq_right (by nlinarith [ht.1, ht.2, hq₀_sq]), zero_div]
        have hpos : EqOn (fun q : ℝ => max (q ^ 2 / 2 - K) 0 / q) b (uIcc q₀ 1) := by
          rw [uIcc_of_le hq₀_lt1.le]; intro t ht; dsimp only [b]
          have ht_pos : 0 < t := lt_of_lt_of_le hq₀_pos ht.1
          rw [max_eq_left (by nlinarith [ht.1, hq₀_sq])]; field_simp
        have hi1 : IntervalIntegrable (fun q : ℝ => max (q ^ 2 / 2 - K) 0 / q) volume 0 q₀ :=
          (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
            (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => (hzero (uIoc_subset_uIcc ht)).symm)
        have hi2 : IntervalIntegrable (fun q : ℝ => max (q ^ 2 / 2 - K) 0 / q) volume q₀ 1 :=
          hcont_b.congr_ae
            (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => (hpos (uIoc_subset_uIcc ht)).symm)
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, zero_add,
            intervalIntegral.integral_congr hpos]
      linarith
    -- Bound each term from below by ∫_{q_j}^{q_{j+1}} (1 - t) b'(t) dt - h * (b(q_{j+1}) - b(q_j))
    have hstep_lb : ∀ j ∈ Finset.range M,
        (∫ t in q j..q (j + 1), (1 - t) * (1 / 2 + K / t ^ 2)) - h * (b (q (j + 1)) - b (q j)) ≤
        (b (q (j + 1)) - b (q j)) * (1 - q (j + 1)) := by
      intro j _
      have hqj_le : q j ≤ q (j + 1) := by dsimp [q]; push_cast; linarith
      have hcont_bp : IntervalIntegrable (fun t => 1 / 2 + K / t ^ 2) volume (q j) (q (j + 1)) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hqj_le]
        exact continuousOn_const.add (continuousOn_const.div (continuousOn_pow 2)
          (fun t ht => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (lt_of_lt_of_le hq₀_pos (hq_lo j)) ht.1))))
      have hcont_lhs : IntervalIntegrable (fun t => (1 - t) * (1 / 2 + K / t ^ 2)) volume (q j) (q (j + 1)) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hqj_le]
        exact (continuousOn_const.sub continuousOn_id).mul
          (continuousOn_const.add (continuousOn_const.div (continuousOn_pow 2)
            (fun t ht => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (lt_of_lt_of_le hq₀_pos (hq_lo j)) ht.1)))))
      have hmono := intervalIntegral.integral_mono_on hqj_le hcont_lhs
        (hcont_bp.const_mul (1 - q (j + 1) + h)) fun t ht => by
          have hbp_nn : 0 ≤ 1 / 2 + K / t ^ 2 :=
            add_nonneg (by norm_num) (div_nonneg hK_pos.le (sq_nonneg t))
          have : 1 - t ≤ 1 - q (j + 1) + h := by dsimp [q] at ht ⊢; push_cast; linarith [ht.1]
          exact mul_le_mul_of_nonneg_right this hbp_nn
      rw [intervalIntegral.integral_const_mul, hb_deriv_int (q j) (q (j + 1)) (hq_lo j) hqj_le] at hmono
      linarith
    have hsum_step :
        R_mu_unif K - h * b 1 ≤
        ∑ j ∈ Finset.range M, (b (q (j + 1)) - b (q j)) * (1 - q (j + 1)) := by
      have h1 := Finset.sum_le_sum hstep_lb
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_range_sub (fun j => b (q j)) M, hq_M, hq_0, hb_zero, sub_zero] at h1
      have htel : ∑ j ∈ Finset.range M, ∫ t in q j..q (j + 1), (1 - t) * (1 / 2 + K / t ^ 2) =
                  ∫ t in q₀..1, (1 - t) * (1 / 2 + K / t ^ 2) := by
        have hsum_ind : ∀ k ≤ M,
            ∑ j ∈ Finset.range k, ∫ t in q j..q (j + 1), (1 - t) * (1 / 2 + K / t ^ 2) =
            ∫ t in q 0..q k, (1 - t) * (1 / 2 + K / t ^ 2) := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
            have hcont_all : ∀ x y : ℝ, q₀ ≤ x → x ≤ y →
                IntervalIntegrable (fun t => (1 - t) * (1 / 2 + K / t ^ 2)) volume x y := by
              intro x y hx hxy
              refine ContinuousOn.intervalIntegrable ?_
              rw [uIcc_of_le hxy]
              exact (continuousOn_const.sub continuousOn_id).mul
                (continuousOn_const.add (continuousOn_const.div (continuousOn_pow 2)
                  (fun t ht => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (lt_of_lt_of_le hq₀_pos hx) ht.1)))))
            exact intervalIntegral.integral_add_adjacent_intervals
              (hcont_all (q 0) (q k) (hq_lo 0) (by dsimp [q]; linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le]))
              (hcont_all (q k) (q (k + 1)) (hq_lo k) (by dsimp [q]; push_cast; linarith))
        simpa [hq_0, hq_M] using hsum_ind M le_rfl
      rw [htel, hR_eq_ibp] at h1
      exact h1
    exact le_trans hsum_step hsum_le_int
  -- Let M → ∞!
  have htend : Tendsto (fun M : ℕ => R_mu_unif K - (1 - q₀) / M * b 1) atTop (nhds (R_mu_unif K)) := by
    have h0 : Tendsto (fun M : ℕ => (1 - q₀) / (M : ℝ) * b 1) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (b 1)
    simpa using tendsto_const_nhds.sub h0
  exact le_of_tendsto htend (by filter_upwards [Filter.eventually_ge_atTop 1] with M hM; exact hstep_sum M hM)

/-! ## Theorem 4 Lower Bound & Part A (NO raw eq. (23) or strict-dec hypotheses!) -/

/-- Helper: coarse obedience at bid `δ = 0` forces nonnegative expected payoff `K ≥ 0`. -/
private lemma payoff_nonneg_of_obey {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (v a_rival : Ω → ℝ) (K : ℝ)
    (hv : IsUniform01 P v)
    (hobey : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∫ ω, fpaPayoff (v ω) δ (a_rival ω) ∂P ≤ K) :
    0 ≤ K := by
  have hv_mem : ∀ᵐ ω ∂P, v ω ∈ Icc (0 : ℝ) 1 := by
    have : (Measure.map v P) (Icc 0 1)ᶜ = 0 := by
      rw [hv.2, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
    rw [Measure.map_apply hv.1 measurableSet_Icc.compl] at this
    exact (ae_iff).mpr this
  have hpt : ∀ᵐ ω ∂P, 0 ≤ fpaPayoff (v ω) 0 (a_rival ω) := by
    filter_upwards [hv_mem] with ω hω
    unfold fpaPayoff fpaAlloc
    have halloc : 0 ≤ (if (0 : ℝ) > a_rival ω then (1 : ℝ)
                       else if (0 : ℝ) = a_rival ω then (1 : ℝ) / 2 else 0) := by
      split_ifs <;> norm_num
    rw [sub_zero]
    exact mul_nonneg halloc hω.1
  exact le_trans (integral_nonneg_of_ae hpt) (hobey 0 le_rfl (by norm_num))

/-- Helper: from coarse obedience alone (no `0 < K < 1/2` assumption!), if `K ≤ K_tilde`
    then `R_mu_unif K_tilde ≤ ∫ a_rival ∂P`, and if `K < K_tilde` the inequality is strict. -/
private lemma eq23_unif_of_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (v a_rival : Ω → ℝ) (K K_tilde : ℝ)
    (hv : IsUniform01 P v)
    (ha_meas : Measurable a_rival)
    (ha_nn : ∀ ω, 0 ≤ a_rival ω)
    (ha_int : Integrable a_rival P)
    (hK_pos : 0 < K_tilde) (hK_lt : K_tilde < 1 / 2)
    (hobey : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∫ ω, fpaPayoff (v ω) δ (a_rival ω) ∂P ≤ K) :
    (K ≤ K_tilde → R_mu_unif K_tilde ≤ ∫ ω, a_rival ω ∂P) ∧
    (K < K_tilde → R_mu_unif K_tilde < ∫ ω, a_rival ω ∂P) := by
  have hK_nn : 0 ≤ K := payoff_nonneg_of_obey P v a_rival K hv hobey
  constructor
  · intro hle
    rcases eq_or_lt_of_le hK_nn with rfl | hpos
    · have hhalf_pos : 0 < K_tilde / 2 := by linarith
      have hhalf_lt : K_tilde / 2 < 1 / 2 := by linarith
      have h1 : R_mu_unif (K_tilde / 2) ≤ ∫ ω, a_rival ω ∂P :=
        eq23_unif P v a_rival (K_tilde / 2) hv ha_meas ha_nn ha_int hhalf_pos hhalf_lt
          (fun δ h0 h1 => le_trans (hobey δ h0 h1) hhalf_pos.le)
      exact le_trans (R_mu_unif_strict_dec_pos hK_pos hK_lt hhalf_pos (by linarith)).le h1
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact eq23_unif P v a_rival K hv ha_meas ha_nn ha_int hK_pos hK_lt hobey
      · have h1 := eq23_unif P v a_rival K hv ha_meas ha_nn ha_int hpos (by linarith) hobey
        exact le_trans (R_mu_unif_strict_dec_pos hK_pos hK_lt hpos hlt).le h1
  · intro hlt
    rcases eq_or_lt_of_le hK_nn with rfl | hpos
    · have hhalf_pos : 0 < K_tilde / 2 := by linarith
      have hhalf_lt : K_tilde / 2 < 1 / 2 := by linarith
      have h1 : R_mu_unif (K_tilde / 2) ≤ ∫ ω, a_rival ω ∂P :=
        eq23_unif P v a_rival (K_tilde / 2) hv ha_meas ha_nn ha_int hhalf_pos hhalf_lt
          (fun δ h0 h1 => le_trans (hobey δ h0 h1) hhalf_pos.le)
      exact lt_of_lt_of_le (R_mu_unif_strict_dec_pos hK_pos hK_lt hhalf_pos (by linarith)) h1
    · have h1 := eq23_unif P v a_rival K hv ha_meas ha_nn ha_int hpos (by linarith) hobey
      exact lt_of_lt_of_le (R_mu_unif_strict_dec_pos hK_pos hK_lt hpos hlt) h1

set_option maxHeartbeats 800000 in
/-- **Theorem 4 (two-buyer lower bound for `μ = U[0, 1]`):**
    For any probability space `(Ω, P)` and any two-buyer BCCE `(v₁, v₂, a₁, a₂)` with
    uniform marginals `U[0, 1]`, nonnegative bids, and `m₂ - 2 K̃ = R_mu_unif K̃`,
    expected revenue is at least `R_mu_unif K̃`.
    No hypothesis on `K₁, K₂` is needed: `Kᵢ ≥ 0` follows from coarse obedience at bid 0,
    `Kᵢ = 0` is handled by applying `eq23_unif` at `K' = K̃ / 2`, and `Kᵢ ≥ 1/2` satisfies
    `Kᵢ > K̃` directly. -/
theorem theorem4_lower_bound_unif_n2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K_tilde : ℝ) (hK_pos : 0 < K_tilde) (hK_lt : K_tilde < 1 / 2)
    (v₁ v₂ a₁ a₂ : Ω → ℝ)
    (hv₁ : IsUniform01 P v₁) (hv₂ : IsUniform01 P v₂)
    (ha₁_meas : Measurable a₁) (ha₂_meas : Measurable a₂)
    (ha₁_nn : ∀ ω, 0 ≤ a₁ ω) (ha₂_nn : ∀ ω, 0 ≤ a₂ ω)
    (ha₁_int : Integrable a₁ P) (ha₂_int : Integrable a₂ P)
    (hrev_int : Integrable (fun ω => fpaRev (a₁ ω) (a₂ ω)) P)
    (hu₁_int : Integrable (fun ω => fpaPayoff (v₁ ω) (a₁ ω) (a₂ ω)) P)
    (hu₂_int : Integrable (fun ω => fpaPayoff (v₂ ω) (a₂ ω) (a₁ ω)) P)
    (hmax_int : Integrable (fun ω => max (v₁ ω) (v₂ ω)) P)
    (hvwin_int : Integrable (fun ω => fpaAlloc (a₁ ω) (a₂ ω) * v₁ ω +
                                      fpaAlloc (a₂ ω) (a₁ ω) * v₂ ω) P)
    (h_fp : (∫ ω, max (v₁ ω) (v₂ ω) ∂P) - 2 * K_tilde = R_mu_unif K_tilde)
    (hobey₁ : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∫ ω, fpaPayoff (v₁ ω) δ (a₂ ω) ∂P ≤ ∫ ω, fpaPayoff (v₁ ω) (a₁ ω) (a₂ ω) ∂P)
    (hobey₂ : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∫ ω, fpaPayoff (v₂ ω) δ (a₁ ω) ∂P ≤ ∫ ω, fpaPayoff (v₂ ω) (a₂ ω) (a₁ ω) ∂P) :
    R_mu_unif K_tilde ≤ ∫ ω, fpaRev (a₁ ω) (a₂ ω) ∂P := by
  set R := ∫ ω, fpaRev (a₁ ω) (a₂ ω) ∂P
  set K₁ := ∫ ω, fpaPayoff (v₁ ω) (a₁ ω) (a₂ ω) ∂P
  set K₂ := ∫ ω, fpaPayoff (v₂ ω) (a₂ ω) (a₁ ω) ∂P
  set Ev := ∫ ω, (fpaAlloc (a₁ ω) (a₂ ω) * v₁ ω + fpaAlloc (a₂ ω) (a₁ ω) * v₂ ω) ∂P
  set m₂ := ∫ ω, max (v₁ ω) (v₂ ω) ∂P
  have hM1_le : ∫ ω, a₂ ω ∂P ≤ R :=
    integral_mono ha₂_int hrev_int (fun ω => le_max_right (a₁ ω) (a₂ ω))
  have hM2_le : ∫ ω, a₁ ω ∂P ≤ R :=
    integral_mono ha₁_int hrev_int (fun ω => le_max_left (a₁ ω) (a₂ ω))
  have hsurplus : K₁ + K₂ = Ev - R := by
    calc K₁ + K₂
        = ∫ ω, (fpaPayoff (v₁ ω) (a₁ ω) (a₂ ω) + fpaPayoff (v₂ ω) (a₂ ω) (a₁ ω)) ∂P :=
          (integral_add hu₁_int hu₂_int).symm
      _ = ∫ ω, ((fpaAlloc (a₁ ω) (a₂ ω) * v₁ ω + fpaAlloc (a₂ ω) (a₁ ω) * v₂ ω) -
                fpaRev (a₁ ω) (a₂ ω)) ∂P := by
          congr 1; funext ω; exact fpaPayoff_sum (v₁ ω) (v₂ ω) (a₁ ω) (a₂ ω)
      _ = Ev - R := integral_sub hvwin_int hrev_int
  have heff : Ev ≤ m₂ := by
    refine integral_mono hvwin_int hmax_int (fun ω => ?_)
    unfold fpaAlloc
    rcases lt_trichotomy (a₁ ω) (a₂ ω) with hlt | heq | hgt
    · simp [not_lt.mpr hlt.le, ne_of_lt hlt, hlt]
    · rw [heq]; simp only [gt_iff_lt, lt_self_iff_false, ite_false, ite_true]
      linarith [le_max_left (v₁ ω) (v₂ ω), le_max_right (v₁ ω) (v₂ ω)]
    · simp [hgt, not_lt.mpr hgt.le, ne_of_lt hgt]
  by_contra hlt
  push Not at hlt
  have hK1_gt : K_tilde < K₁ := by
    by_contra hle; push Not at hle
    have := (eq23_unif_of_le P v₁ a₂ K₁ K_tilde hv₁ ha₂_meas ha₂_nn ha₂_int hK_pos hK_lt hobey₁).1 hle
    linarith
  have hK2_gt : K_tilde < K₂ := by
    by_contra hle; push Not at hle
    have := (eq23_unif_of_le P v₂ a₁ K₂ K_tilde hv₂ ha₁_meas ha₁_nn ha₁_int hK_pos hK_lt hobey₂).1 hle
    linarith
  -- Lipschitz bound: for ALL K > K_tilde (including K ≥ 1/2!) and K_tilde ≥ 1/8,
  -- R_mu_unif K_tilde - R_mu_unif K ≤ K - K_tilde (since 1/q ≤ 1/√(2 K_tilde) ≤ 2).
  have hlip : ∀ K : ℝ, K_tilde < K → (1 : ℝ) / 8 ≤ K_tilde →
      R_mu_unif K_tilde - R_mu_unif K ≤ K - K_tilde := by
    intro K hKtK hKt_lo
    set vt := Real.sqrt (2 * K_tilde)
    have hvt_ge : (1 : ℝ) / 2 ≤ vt := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hvt0 : 0 < vt := by linarith
    have hvt1 : vt < 1 := by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]; linarith
    have hvt_sq : vt ^ 2 = 2 * K_tilde := Real.sq_sqrt (by linarith)
    have hdiff_le : ∀ q ∈ Icc (0 : ℝ) 1,
        max (q ^ 2 / 2 - K_tilde) 0 / q - max (q ^ 2 / 2 - K) 0 / q ≤
        (if q < vt then 0 else (2 : ℝ) * (K - K_tilde)) := by
      intro q hq
      by_cases hltq : q < vt
      · rw [ite_eq_left hltq]
        have h1 : q ^ 2 / 2 - K_tilde ≤ 0 := by nlinarith [hq.1, hltq, hvt_sq]
        have h2 : q ^ 2 / 2 - K ≤ 0 := by linarith
        rw [max_eq_right h1, max_eq_right h2]; simp
      · rw [ite_eq_right hltq]
        push Not at hltq
        have hqpos : 0 < q := lt_of_lt_of_le hvt0 hltq
        have h1 : max (q ^ 2 / 2 - K_tilde) 0 = q ^ 2 / 2 - K_tilde :=
          max_eq_left (by nlinarith [hltq, hvt_sq])
        have h2 : q ^ 2 / 2 - K ≤ max (q ^ 2 / 2 - K) 0 := le_max_left _ _
        rw [h1]
        have hstep : (q ^ 2 / 2 - K_tilde) / q - max (q ^ 2 / 2 - K) 0 / q ≤ (K - K_tilde) / q := by
          rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hqpos.le
        have hstep2 : (K - K_tilde) / q ≤ 2 * (K - K_tilde) := by
          rw [div_le_iff₀ hqpos]; nlinarith [hvt_ge, hltq]
        linarith
    have hint_c : ∀ c : ℝ, 0 < c →
        IntervalIntegrable (fun q : ℝ => max (q ^ 2 / 2 - c) 0 / q) volume 0 1 := by
      intro c hc
      by_cases hc_hi : 1 / 2 ≤ c
      · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
          (ae_restrict_of_forall_mem measurableSet_uIoc fun q hq => ?_)
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hq
        dsimp only; rw [max_eq_right (by nlinarith [hq.1, hq.2]), zero_div]
      · push Not at hc_hi
        set r := Real.sqrt (2 * c)
        have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
        have hr1 : r < 1 := by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]; linarith
        have hr_sq : r ^ 2 = 2 * c := Real.sq_sqrt (by linarith)
        have h1 : IntervalIntegrable (fun q : ℝ => max (q ^ 2 / 2 - c) 0 / q) volume 0 r :=
          (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
            (ae_restrict_of_forall_mem measurableSet_uIoc fun q hq => by
              rw [uIoc_of_le hr0.le] at hq; dsimp only
              rw [max_eq_right (by nlinarith [hq.1, hq.2, hr_sq]), zero_div])
        have h2 : IntervalIntegrable (fun q : ℝ => max (q ^ 2 / 2 - c) 0 / q) volume r 1 := by
          have hcont : ContinuousOn (fun q : ℝ => q / 2 - c * q⁻¹) (uIcc r 1) := by
            rw [uIcc_of_le hr1.le]
            exact (continuousOn_id.div_const 2).sub
              (continuousOn_const.mul (continuousOn_inv₀.mono
                (fun q hq => ne_of_gt (lt_of_lt_of_le hr0 hq.1))))
          refine hcont.intervalIntegrable.congr_ae
            (ae_restrict_of_forall_mem measurableSet_uIoc fun q hq => ?_)
          rw [uIoc_of_le hr1.le] at hq
          have hqpos : 0 < q := lt_trans hr0 hq.1
          have hqne : q ≠ 0 := ne_of_gt hqpos
          have hle_c : 0 ≤ q ^ 2 / 2 - c := by
            have : r ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hr0.le hq.1.le 2
            linarith [hr_sq]
          have hqeq : q / 2 - c * q⁻¹ = (q ^ 2 / 2 - c) / q := by
            rw [eq_div_iff hqne]
            have : (q / 2 - c * q⁻¹) * q = q ^ 2 / 2 - c * (q⁻¹ * q) := by ring
            rw [this, inv_mul_cancel₀ hqne, mul_one]
          change q / 2 - c * q⁻¹ = max (q ^ 2 / 2 - c) 0 / q
          rw [max_eq_left hle_c, hqeq]
        exact h1.trans h2
    have hhi_t := hint_c K_tilde hK_pos
    have hhi_k := hint_c K (lt_trans hK_pos hKtK)
    have hi_ind : IntervalIntegrable (fun q : ℝ => if q < vt then (0 : ℝ) else 2 * (K - K_tilde)) volume 0 1 := by
      have hne_vt : ∀ᵐ x ∂volume, x ≠ vt := by simp [ae_iff, measure_singleton]
      have h1 : IntervalIntegrable (fun q : ℝ => if q < vt then (0 : ℝ) else 2 * (K - K_tilde)) volume 0 vt := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne_vt]
          with q hq hne
        rw [uIoc_of_le hvt0.le] at hq
        simp [lt_of_le_of_ne hq.2 hne]
      have h2 : IntervalIntegrable (fun q : ℝ => if q < vt then (0 : ℝ) else 2 * (K - K_tilde)) volume vt 1 :=
        (intervalIntegrable_const (c := 2 * (K - K_tilde))).congr_ae
          (ae_restrict_of_forall_mem measurableSet_uIoc fun q hq => by
            rw [uIoc_of_le hvt1.le] at hq; simp [not_lt.mpr hq.1.le])
      exact h1.trans h2
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hhi_t.sub hhi_k) hi_ind hdiff_le
    rw [intervalIntegral.integral_sub hhi_t hhi_k] at hmono
    have hind_val : ∫ q in (0 : ℝ)..1, (if q < vt then (0 : ℝ) else 2 * (K - K_tilde)) =
        (1 - vt) * (2 * (K - K_tilde)) := by
      have h1 : ∫ q in (0 : ℝ)..vt, (if q < vt then (0 : ℝ) else 2 * (K - K_tilde)) = 0 := by
        have hne_vt : ∀ᵐ x ∂volume, x ≠ vt := by simp [ae_iff, measure_singleton]
        have hcongr : ∫ q in (0 : ℝ)..vt, (if q < vt then (0 : ℝ) else 2 * (K - K_tilde)) =
                      ∫ _ in (0 : ℝ)..vt, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hvt0.le]
          filter_upwards [hne_vt] with q hne hq
          simp [lt_of_le_of_ne hq.2 hne]
        rw [hcongr, intervalIntegral.integral_zero]
      have h2 : ∫ q in vt..1, (if q < vt then (0 : ℝ) else 2 * (K - K_tilde)) = (1 - vt) * (2 * (K - K_tilde)) := by
        have : ∫ q in vt..1, (if q < vt then (0 : ℝ) else 2 * (K - K_tilde)) =
            ∫ _ in vt..1, (2 * (K - K_tilde)) := by
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hvt1.le]
          exact ae_of_all _ fun q hq => by simp [not_lt.mpr hq.1.le]
        rw [this, intervalIntegral.integral_const]; simp [smul_eq_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (hi_ind.mono_set (by rw [uIcc_of_le hvt0.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right hvt1.le))
            (hi_ind.mono_set (by rw [uIcc_of_le hvt1.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left hvt0.le)),
          h1, h2, zero_add]
    rw [hind_val] at hmono
    unfold R_mu_unif
    nlinarith [hvt_ge]
  have hKt_ge : (1 : ℝ) / 8 ≤ K_tilde := by
    have hR_lt_quarter : R_mu_unif K_tilde < 1 / 4 := by
      set vt := Real.sqrt (2 * K_tilde)
      have hvt0 : 0 < vt := Real.sqrt_pos.mpr (by linarith)
      have hvt1 : vt < 1 := by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]; linarith
      have hvt_sq : vt ^ 2 / 2 = K_tilde := by
        rw [Real.sq_sqrt (by linarith)]; ring
      rw [← hvt_sq, R_mu_unif_eq_Rmu hvt0 hvt1.le]
      unfold Rmu
      have hlog_neg : Real.log vt < 0 := Real.log_neg hvt0 hvt1
      nlinarith [sq_pos_of_pos hvt0]
    have hm2_ge : (1 : ℝ) / 2 ≤ m₂ := by
      have h1 : ∫ ω, v₁ ω ∂P = 1 / 2 := by
        have ha : ∫ ω, v₁ ω ∂P = ∫ x, x ∂(Measure.map v₁ P) :=
          (integral_map hv₁.1.aemeasurable aestronglyMeasurable_id).symm
        rw [ha, hv₁.2, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]; norm_num
      have hv1_i : Integrable v₁ P := by
        have ha : Integrable (fun x : ℝ => x) (Measure.map v₁ P) := by
          rw [hv₁.2]; exact (continuous_id.continuousOn).integrableOn_Icc
        exact (integrable_map_measure aestronglyMeasurable_id hv₁.1.aemeasurable).mp ha
      linarith [integral_mono hv1_i hmax_int (fun ω => le_max_left (v₁ ω) (v₂ ω))]
    linarith
  have h1 := hlip K₁ hK1_gt hKt_ge
  have h2 := hlip K₂ hK2_gt hKt_ge
  have hRK1_le : R_mu_unif K₁ ≤ R := by
    by_cases h1_hi : 1 / 2 ≤ K₁
    · rw [R_mu_unif_eq_zero_of_ge_half h1_hi]
      have hrev_nn : 0 ≤ ∫ ω, fpaRev (a₁ ω) (a₂ ω) ∂P :=
        integral_nonneg (fun ω => le_trans (ha₁_nn ω) (le_max_left (a₁ ω) (a₂ ω)))
      exact hrev_nn
    · push Not at h1_hi
      have hK1_pos : 0 < K₁ := lt_trans hK_pos hK1_gt
      exact le_trans (eq23_unif P v₁ a₂ K₁ hv₁ ha₂_meas ha₂_nn ha₂_int hK1_pos h1_hi hobey₁) hM1_le
  have hRK2_le : R_mu_unif K₂ ≤ R := by
    by_cases h2_hi : 1 / 2 ≤ K₂
    · rw [R_mu_unif_eq_zero_of_ge_half h2_hi]
      have hrev_nn : 0 ≤ ∫ ω, fpaRev (a₁ ω) (a₂ ω) ∂P :=
        integral_nonneg (fun ω => le_trans (ha₁_nn ω) (le_max_left (a₁ ω) (a₂ ω)))
      exact hrev_nn
    · push Not at h2_hi
      have hK2_pos : 0 < K₂ := lt_trans hK_pos hK2_gt
      exact le_trans (eq23_unif P v₂ a₁ K₂ hv₂ ha₁_meas ha₁_nn ha₁_int hK2_pos h2_hi hobey₂) hM2_le
  linarith

/-- **Part A (`exact_attainment_impossible_n2`, repaired per STATEMENT_CHECK.md!):**
    For any two-buyer BCCE `(v₁, v₂, a₁, a₂)` on `(Ω, P)` with uniform marginals `U[0, 1]`,
    non-common values `1/2 < E[max(v₁, v₂)]`, and `m₂ - 2 K̃ = R_mu_unif K̃` (with **no**
    raw eq. (23), strict-decrease, or `0 < Kᵢ < 1/2` assumptions!), no single BCCE
    attains `E[fpaRev a₁ a₂] = R_mu_unif K̃`. -/
theorem exact_attainment_impossible_n2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K_tilde : ℝ) (hK_pos : 0 < K_tilde) (hK_lt : K_tilde < 1 / 2)
    (v₁ v₂ a₁ a₂ : Ω → ℝ)
    (hv₁ : IsUniform01 P v₁) (hv₂ : IsUniform01 P v₂)
    (ha₁_meas : Measurable a₁) (ha₂_meas : Measurable a₂)
    (ha₁_nn : ∀ ω, 0 ≤ a₁ ω) (ha₂_nn : ∀ ω, 0 ≤ a₂ ω)
    (ha₁_int : Integrable a₁ P) (ha₂_int : Integrable a₂ P)
    (hrev_int : Integrable (fun ω => fpaRev (a₁ ω) (a₂ ω)) P)
    (hu₁_int : Integrable (fun ω => fpaPayoff (v₁ ω) (a₁ ω) (a₂ ω)) P)
    (hu₂_int : Integrable (fun ω => fpaPayoff (v₂ ω) (a₂ ω) (a₁ ω)) P)
    (hmax_int : Integrable (fun ω => max (v₁ ω) (v₂ ω)) P)
    (hvwin_int : Integrable (fun ω => fpaAlloc (a₁ ω) (a₂ ω) * v₁ ω +
                                      fpaAlloc (a₂ ω) (a₁ ω) * v₂ ω) P)
    (h_noncommon : (1 : ℝ) / 2 < ∫ ω, max (v₁ ω) (v₂ ω) ∂P)
    (h_fp : (∫ ω, max (v₁ ω) (v₂ ω) ∂P) - 2 * K_tilde = R_mu_unif K_tilde)
    (hobey₁ : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∫ ω, fpaPayoff (v₁ ω) δ (a₂ ω) ∂P ≤ ∫ ω, fpaPayoff (v₁ ω) (a₁ ω) (a₂ ω) ∂P)
    (hobey₂ : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∫ ω, fpaPayoff (v₂ ω) δ (a₁ ω) ∂P ≤ ∫ ω, fpaPayoff (v₂ ω) (a₂ ω) (a₁ ω) ∂P) :
    (∫ ω, fpaRev (a₁ ω) (a₂ ω) ∂P) ≠ R_mu_unif K_tilde := by
  intro hR
  set R := ∫ ω, fpaRev (a₁ ω) (a₂ ω) ∂P
  set K₁ := ∫ ω, fpaPayoff (v₁ ω) (a₁ ω) (a₂ ω) ∂P
  set K₂ := ∫ ω, fpaPayoff (v₂ ω) (a₂ ω) (a₁ ω) ∂P
  set Ev := ∫ ω, (fpaAlloc (a₁ ω) (a₂ ω) * v₁ ω + fpaAlloc (a₂ ω) (a₁ ω) * v₂ ω) ∂P
  set m₂ := ∫ ω, max (v₁ ω) (v₂ ω) ∂P
  have hM1_le : ∫ ω, a₂ ω ∂P ≤ R :=
    integral_mono ha₂_int hrev_int (fun ω => le_max_right (a₁ ω) (a₂ ω))
  have hM2_le : ∫ ω, a₁ ω ∂P ≤ R :=
    integral_mono ha₁_int hrev_int (fun ω => le_max_left (a₁ ω) (a₂ ω))
  have hK1 : K_tilde ≤ K₁ := by
    by_contra hlt; push Not at hlt
    have := (eq23_unif_of_le P v₁ a₂ K₁ K_tilde hv₁ ha₂_meas ha₂_nn ha₂_int hK_pos hK_lt hobey₁).2 hlt
    linarith
  have hK2 : K_tilde ≤ K₂ := by
    by_contra hlt; push Not at hlt
    have := (eq23_unif_of_le P v₂ a₁ K₂ K_tilde hv₂ ha₁_meas ha₁_nn ha₁_int hK_pos hK_lt hobey₂).2 hlt
    linarith
  have hsurplus : K₁ + K₂ = Ev - R := by
    calc K₁ + K₂
        = ∫ ω, (fpaPayoff (v₁ ω) (a₁ ω) (a₂ ω) + fpaPayoff (v₂ ω) (a₂ ω) (a₁ ω)) ∂P :=
          (integral_add hu₁_int hu₂_int).symm
      _ = ∫ ω, ((fpaAlloc (a₁ ω) (a₂ ω) * v₁ ω + fpaAlloc (a₂ ω) (a₁ ω) * v₂ ω) -
                fpaRev (a₁ ω) (a₂ ω)) ∂P := by
          congr 1; funext ω; exact fpaPayoff_sum (v₁ ω) (v₂ ω) (a₁ ω) (a₂ ω)
      _ = Ev - R := integral_sub hvwin_int hrev_int
  have heff : Ev ≤ m₂ := by
    refine integral_mono hvwin_int hmax_int (fun ω => ?_)
    unfold fpaAlloc
    rcases lt_trichotomy (a₁ ω) (a₂ ω) with hlt | heq | hgt
    · simp [not_lt.mpr hlt.le, ne_of_lt hlt, hlt]
    · rw [heq]; simp only [gt_iff_lt, lt_self_iff_false, ite_false, ite_true]
      linarith [le_max_left (v₁ ω) (v₂ ω), le_max_right (v₁ ω) (v₂ ω)]
    · simp [hgt, not_lt.mpr hgt.le, ne_of_lt hgt]
  have hK1_eq : K₁ = K_tilde := by linarith
  have hK2_eq : K₂ = K_tilde := by linarith
  have hEv_eq : Ev = m₂ := by linarith
  have hchain₁ : R_mu_unif K₁ ≤ ∫ ω, a₂ ω ∂P :=
    eq23_unif P v₁ a₂ K₁ hv₁ ha₂_meas ha₂_nn ha₂_int (by linarith) (by linarith) hobey₁
  have hchain₂ : R_mu_unif K₂ ≤ ∫ ω, a₁ ω ∂P :=
    eq23_unif P v₂ a₁ K₂ hv₂ ha₁_meas ha₁_nn ha₁_int (by linarith) (by linarith) hobey₂
  have hM1_eq : ∫ ω, a₂ ω ∂P = R := by rw [hK1_eq] at hchain₁; linarith
  have hM2_eq : ∫ ω, a₁ ω ∂P = R := by rw [hK2_eq] at hchain₂; linarith
  have hgap1_zero : ∫ ω, (fpaRev (a₁ ω) (a₂ ω) - a₂ ω) ∂P = 0 := by
    rw [integral_sub hrev_int ha₂_int]; linarith
  have hgap2_zero : ∫ ω, (fpaRev (a₁ ω) (a₂ ω) - a₁ ω) ∂P = 0 := by
    rw [integral_sub hrev_int ha₁_int]; linarith
  have ha2_ae : (fun ω => fpaRev (a₁ ω) (a₂ ω) - a₂ ω) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun ω => sub_nonneg.mpr (le_max_right _ _))
      (hrev_int.sub ha₂_int)).mp hgap1_zero
  have ha1_ae : (fun ω => fpaRev (a₁ ω) (a₂ ω) - a₁ ω) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun ω => sub_nonneg.mpr (le_max_left _ _))
      (hrev_int.sub ha₁_int)).mp hgap2_zero
  have heq_ae : a₁ =ᵐ[P] a₂ := by
    filter_upwards [ha1_ae, ha2_ae] with ω h1 h2
    simp only [Pi.zero_apply, sub_eq_zero] at h1 h2
    linarith
  have hv_mean : ∀ w : Ω → ℝ, IsUniform01 P w → ∫ ω, w ω ∂P = 1 / 2 := by
    intro w hw
    have h1 : ∫ ω, w ω ∂P = ∫ x, x ∂(Measure.map w P) :=
      (integral_map hw.1.aemeasurable aestronglyMeasurable_id).symm
    rw [h1, hw.2, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]
    norm_num
  have hv_int_of : ∀ w : Ω → ℝ, IsUniform01 P w → Integrable w P := by
    intro w hw
    have h1 : Integrable (fun x : ℝ => x) (Measure.map w P) := by
      rw [hw.2]; exact (continuous_id.continuousOn).integrableOn_Icc
    exact (integrable_map_measure aestronglyMeasurable_id hw.1.aemeasurable).mp h1
  have hEv_m : Ev = 1 / 2 := by
    have hcongr : (fun ω => fpaAlloc (a₁ ω) (a₂ ω) * v₁ ω + fpaAlloc (a₂ ω) (a₁ ω) * v₂ ω) =ᵐ[P]
                  (fun ω => (1 / 2 : ℝ) * (v₁ ω + v₂ ω)) := by
      filter_upwards [heq_ae] with ω hω
      rw [hω, fpaAlloc_self]; ring
    calc Ev = ∫ ω, (1 / 2 : ℝ) * (v₁ ω + v₂ ω) ∂P := integral_congr_ae hcongr
      _ = (1 / 2 : ℝ) * ∫ ω, (v₁ ω + v₂ ω) ∂P := integral_const_mul _ _
      _ = (1 / 2 : ℝ) * ((∫ ω, v₁ ω ∂P) + (∫ ω, v₂ ω ∂P)) := by
          rw [integral_add (hv_int_of v₁ hv₁) (hv_int_of v₂ hv₂)]
      _ = 1 / 2 := by rw [hv_mean v₁ hv₁, hv_mean v₂ hv₂]; ring
  linarith

/-! ## Part B: Explicit exchangeable pooling-reversal coupling for `μ = U[0, 1]` -/

/-- The fixed-point residual function whose root is the pooling threshold `vt`. -/
def fpFun (v : ℝ) : ℝ := 2 * v ^ 2 * (1 + Real.log v) - 1

/-- Existence of `vt ∈ (2/3, 1)` solving `2 * vt^2 * (1 + log vt) = 1`. -/
theorem exists_vtilde :
    ∃ vt : ℝ, (2 : ℝ) / 3 < vt ∧ vt < 1 ∧ 2 * vt ^ 2 * (1 + Real.log vt) = 1 := by
  have hcont : ContinuousOn fpFun (Icc ((2 : ℝ) / 3) 1) := by
    unfold fpFun
    refine (ContinuousOn.mul (ContinuousOn.mul continuousOn_const (continuousOn_pow 2))
      (continuousOn_const.add ?_)).sub continuousOn_const
    exact Real.continuousOn_log.mono (fun x hx => ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1))
  have hneg : fpFun ((2 : ℝ) / 3) < 0 := by
    unfold fpFun
    have hlog : Real.log ((3 : ℝ) / 2) ≥ 1 - ((3 : ℝ) / 2)⁻¹ := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((3 : ℝ) / 2)⁻¹ by norm_num)
      rw [Real.log_inv] at this; linarith
    have hlog23 : Real.log ((2 : ℝ) / 3) = -Real.log ((3 : ℝ) / 2) := by
      rw [show (2 : ℝ) / 3 = ((3 : ℝ) / 2)⁻¹ by norm_num, Real.log_inv]
    nlinarith
  have hpos : (0 : ℝ) < fpFun 1 := by unfold fpFun; simp [Real.log_one]
  obtain ⟨vt, hvt, hroot⟩ :=
    intermediate_value_Ioo (by norm_num : (2 : ℝ) / 3 ≤ 1) hcont ⟨hneg, hpos⟩
  exact ⟨vt, hvt.1, hvt.2, by unfold fpFun at hroot; linarith⟩

private lemma psi_intervalIntegrable {vt : ℝ} (hvt0 : 0 < vt) (hvt1 : vt ≤ 1) :
    IntervalIntegrable (psi vt) volume vt 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hvt1]
  unfold psi
  refine ContinuousOn.div ((continuousOn_pow 2).sub continuousOn_const)
    (continuousOn_const.mul continuousOn_id) ?_
  intro x hx
  exact mul_ne_zero two_ne_zero (ne_of_gt (lt_of_lt_of_le hvt0 hx.1))

private lemma psi_integral_eq_Rmu {vt : ℝ} (hvt0 : 0 < vt) (hvt1 : vt ≤ 1) :
    ∫ x in vt..1, psi vt x = Rmu vt := by
  have heq : EqOn (psi vt) (fun x => x / 2 - vt ^ 2 / 2 * x⁻¹) (uIcc vt 1) := by
    rw [uIcc_of_le hvt1]
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hvt0 hx.1
    unfold psi; field_simp
  rw [intervalIntegral.integral_congr heq]
  rw [intervalIntegral.integral_sub (μ := volume) (a := vt) (b := 1)
        (f := fun x : ℝ => x / 2) (g := fun x : ℝ => vt ^ 2 / 2 * x⁻¹)
        (continuousOn_id.div_const 2).intervalIntegrable]
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    rw [integral_id, integral_inv_of_pos hvt0 (by norm_num : (0 : ℝ) < 1)]
    unfold Rmu; simp; ring
  · refine (continuousOn_const.mul ?_).intervalIntegrable
    rw [uIcc_of_le hvt1]
    exact continuousOn_inv₀.mono (fun x hx => ne_of_gt (lt_of_lt_of_le hvt0 hx.1))

/-- The explicit pooling-reversal coupling `(v₁, v₂, a₁, a₂)` on `x ∈ [0, 1]`. -/
def v1 (x : ℝ) : ℝ := x
def v2 (vt x : ℝ) : ℝ := if x ≤ vt then vt - x else x
def a1 (vt ε x : ℝ) : ℝ :=
  if x ≤ vt / 2 then 0 else if x ≤ vt then ε else psi vt x + ε
def a2 (vt ε x : ℝ) : ℝ :=
  if x ≤ vt / 2 then ε else if x ≤ vt then 0 else psi vt x + ε

/-- `v2 vt` is an involution on `[0, 1]`. -/
theorem v2_involutive {vt x : ℝ} (hx0 : 0 ≤ x) : v2 vt (v2 vt x) = x := by
  unfold v2
  split_ifs with h1 h2
  · ring
  · linarith
  · rfl

/-- Marginal uniformity of `v2 vt`: for every integrable function `g`, `E[g(v₂)] = E[g(v₁)]`. -/
theorem v2_uniform_marginal {vt : ℝ} (hvt0 : 0 ≤ vt) (hvt1 : vt ≤ 1) (g : ℝ → ℝ)
    (hg1 : IntervalIntegrable g volume 0 vt)
    (hg2 : IntervalIntegrable g volume vt 1) :
    ∫ x in (0 : ℝ)..1, g (v2 vt x) = ∫ x in (0 : ℝ)..1, g x := by
  have hcomp : ∫ x in (0 : ℝ)..vt, g (vt - x) = ∫ x in (0 : ℝ)..vt, g x := by
    rw [intervalIntegral.integral_comp_sub_left g vt (a := 0) (b := vt)]; simp
  have hleft_eq : EqOn (fun x => g (v2 vt x)) (fun x => g (vt - x)) (uIcc 0 vt) := by
    rw [uIcc_of_le hvt0]; intro x hx; unfold v2; simp [hx.2]
  have hright_ae : (fun x => g (v2 vt x)) =ᵐ[volume.restrict (uIoc vt 1)] g := by
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => ?_
    rw [uIoc_of_le hvt1] at hx; unfold v2; simp [not_le.mpr hx.1]
  have hi_left_base : IntervalIntegrable (fun x => g (vt - x)) volume 0 vt := by
    have htmp := hg1.comp_sub_left vt; simp only [sub_self, sub_zero] at htmp; exact htmp.symm
  have hi_left : IntervalIntegrable (fun x => g (v2 vt x)) volume 0 vt :=
    hi_left_base.congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (hleft_eq (uIoc_subset_uIcc hx)).symm)
  have hi_right : IntervalIntegrable (fun x => g (v2 vt x)) volume vt 1 :=
    hg2.congr_ae hright_ae.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right,
      ← intervalIntegral.integral_add_adjacent_intervals hg1 hg2,
      intervalIntegral.integral_congr hleft_eq, hcomp,
      intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hright_ae)]

/-- Measure-theoretic uniformity of `v2 vt` under `P = volume.restrict [0, 1]`. -/
theorem v2_isUniform01 {vt : ℝ} (hvt0 : 0 ≤ vt) (hvt1 : vt ≤ 1) :
    IsUniform01 (volume.restrict (Icc (0 : ℝ) 1)) (v2 vt) := by
  have hm : Measurable (v2 vt) :=
    Measurable.ite (measurableSet_Iic) (measurable_const.sub measurable_id) measurable_id
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hs.preimage hm), Measure.restrict_apply hs]
  have hsplit : (v2 vt ⁻¹' s) ∩ Icc 0 1 =
      ((fun x => vt - x) ⁻¹' s ∩ Icc 0 vt) ∪ (s ∩ Ioc vt 1) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_union, mem_Icc, mem_Ioc, v2]
    by_cases hx : x ≤ vt
    · simp only [hx, ite_true, show ¬ (vt < x) by linarith, false_and, and_false, or_false, and_true]
      constructor
      · rintro ⟨hsx, hx0, _⟩; exact ⟨hsx, hx0⟩
      · rintro ⟨hsx, hx0⟩; exact ⟨hsx, hx0, le_trans hx hvt1⟩
    · have hgt : vt < x := lt_of_not_ge hx
      simp only [hx, ite_false, hgt, true_and, and_false, false_or]
      constructor
      · rintro ⟨hsx, _, hx1⟩; exact ⟨hsx, hx1⟩
      · rintro ⟨hsx, hx1⟩; exact ⟨hsx, le_trans hvt0 hgt.le, hx1⟩
  rw [hsplit, measure_union]
  · have hleft : volume ((fun x => vt - x) ⁻¹' s ∩ Icc 0 vt) = volume (s ∩ Icc 0 vt) := by
      have hmap : Measure.map (fun x : ℝ => vt - x) volume = volume :=
        Measure.map_sub_left_eq_self volume vt
      have h1 : (fun x : ℝ => vt - x) ⁻¹' (s ∩ Icc 0 vt) = (fun x => vt - x) ⁻¹' s ∩ Icc 0 vt := by
        ext x; simp only [mem_preimage, mem_inter_iff, mem_Icc]
        constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [← h1]
      have hm_sub : Measurable (fun x : ℝ => vt - x) := measurable_const.sub measurable_id
      have hma : (Measure.map (fun x : ℝ => vt - x) volume) (s ∩ Icc (0 : ℝ) vt) =
                 volume ((fun x : ℝ => vt - x) ⁻¹' (s ∩ Icc (0 : ℝ) vt)) :=
        Measure.map_apply hm_sub (hs.inter measurableSet_Icc)
      rw [hmap] at hma
      exact hma.symm
    rw [hleft, ← measure_union]
    · congr 1; ext x; simp only [mem_union, mem_inter_iff, mem_Icc, mem_Ioc]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, h2, le_trans h3 hvt1⟩
        · exact ⟨h1, le_trans hvt0 h2.le, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hx : x ≤ vt
        · exact Or.inl ⟨h1, h2, hx⟩
        · exact Or.inr ⟨h1, lt_of_not_ge hx, h3⟩
    · exact Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1.2 hx2.1)
    · exact hs.inter measurableSet_Ioc
  · exact Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1.2 hx2.1)
  · exact hs.inter measurableSet_Ioc

lemma a1_comp_v2_on_Icc {vt ε x : ℝ} (hx0 : 0 ≤ x) (hxne : x ≠ vt / 2) :
    a1 vt ε (v2 vt x) = a2 vt ε x := by
  unfold a1 a2 v2
  by_cases h1 : x ≤ vt
  · simp only [h1, ite_true]
    by_cases h2 : x ≤ vt / 2
    · have hlt : x < vt / 2 := lt_of_le_of_ne h2 hxne
      simp [h2, show ¬ (vt - x ≤ vt / 2) by linarith, show vt - x ≤ vt by linarith]
    · simp [h2, show vt - x ≤ vt / 2 by linarith]
  · simp [h1, show ¬ (x ≤ vt / 2) by linarith]

lemma a2_comp_v2_on_Icc {vt ε x : ℝ} (hx0 : 0 ≤ x) (hxne : x ≠ vt / 2) :
    a2 vt ε (v2 vt x) = a1 vt ε x := by
  unfold a1 a2 v2
  by_cases h1 : x ≤ vt
  · simp only [h1, ite_true]
    by_cases h2 : x ≤ vt / 2
    · have hlt : x < vt / 2 := lt_of_le_of_ne h2 hxne
      simp [h2, show ¬ (vt - x ≤ vt / 2) by linarith, show vt - x ≤ vt by linarith]
    · simp [h2, show vt - x ≤ vt / 2 by linarith]
  · simp [h1, show ¬ (x ≤ vt / 2) by linarith]

/-- Actual expected maximum value `E[max(v₁, v₂)] = 1/2 + vt^2/4`. -/
theorem m2_actual_eq {vt : ℝ} (hvt0 : 0 < vt) (hvt1 : vt ≤ 1) :
    ∫ x in (0 : ℝ)..1, max (v1 x) (v2 vt x) = 1 / 2 + vt ^ 2 / 4 := by
  have e1 : ∀ x ∈ uIoc (0 : ℝ) (vt / 2), max (v1 x) (v2 vt x) = vt - x := by
    intro x hx; rw [uIoc_of_le (by linarith)] at hx
    unfold v1 v2; rw [ite_eq_left (by linarith [hx.2])]; exact max_eq_right (by linarith [hx.2])
  have e2 : ∀ x ∈ uIoc (vt / 2) vt, max (v1 x) (v2 vt x) = x := by
    intro x hx; rw [uIoc_of_le (by linarith)] at hx
    unfold v1 v2; rw [ite_eq_left hx.2]; exact max_eq_left (by linarith [hx.1])
  have e3 : ∀ x ∈ uIoc vt 1, max (v1 x) (v2 vt x) = x := by
    intro x hx; rw [uIoc_of_le hvt1] at hx; unfold v1 v2; simp [not_le.mpr hx.1]
  have i1 : IntervalIntegrable (fun x => max (v1 x) (v2 vt x)) volume 0 (vt / 2) :=
    (intervalIntegrable_const.sub (continuous_id.intervalIntegrable _ _)).congr_ae
      ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e1 x hx).symm))
  have i2 : IntervalIntegrable (fun x => max (v1 x) (v2 vt x)) volume (vt / 2) vt :=
    (continuous_id.intervalIntegrable _ _).congr_ae
      ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e2 x hx).symm))
  have i3 : IntervalIntegrable (fun x => max (v1 x) (v2 vt x)) volume vt 1 :=
    (continuous_id.intervalIntegrable _ _).congr_ae
      ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e3 x hx).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e1 x hx),
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e2 x hx),
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e3 x hx),
      int_const_sub, integral_id, integral_id]
  ring

def actualRev (vt ε : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, fpaRev (a1 vt ε x) (a2 vt ε x)
def actualPayoff1 (vt ε : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x)
def actualPayoff2 (vt ε : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, fpaPayoff (v2 vt x) (a2 vt ε x) (a1 vt ε x)
def actualDev1 (vt ε δ : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, fpaPayoff (v1 x) δ (a2 vt ε x)
def actualDev2 (vt ε δ : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, fpaPayoff (v2 vt x) δ (a1 vt ε x)

theorem actualRev_eq {vt ε : ℝ} (hvt0 : 0 < vt) (hvt1 : vt ≤ 1) (hε0 : 0 < ε) :
    actualRev vt ε = R_mu_unif (vt ^ 2 / 2) + ε := by
  unfold actualRev
  have e1 : ∀ x ∈ uIoc (0 : ℝ) (vt / 2), fpaRev (a1 vt ε x) (a2 vt ε x) = ε := by
    intro x hx; rw [uIoc_of_le (by linarith)] at hx
    unfold fpaRev a1 a2; simp [hx.2, max_eq_right hε0.le]
  have e2 : ∀ x ∈ uIoc (vt / 2) vt, fpaRev (a1 vt ε x) (a2 vt ε x) = ε := by
    intro x hx; rw [uIoc_of_le (by linarith)] at hx
    unfold fpaRev a1 a2; simp [not_le.mpr hx.1, hx.2, max_eq_left hε0.le]
  have e3 : ∀ x ∈ uIoc vt 1, fpaRev (a1 vt ε x) (a2 vt ε x) = psi vt x + ε := by
    intro x hx; rw [uIoc_of_le hvt1] at hx
    unfold fpaRev a1 a2; simp [not_le.mpr hx.1, show ¬ (x ≤ vt / 2) by linarith [hx.1]]
  have i1 : IntervalIntegrable (fun x => fpaRev (a1 vt ε x) (a2 vt ε x)) volume 0 (vt / 2) :=
    intervalIntegrable_const.congr_ae ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e1 x hx).symm))
  have i2 : IntervalIntegrable (fun x => fpaRev (a1 vt ε x) (a2 vt ε x)) volume (vt / 2) vt :=
    intervalIntegrable_const.congr_ae ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e2 x hx).symm))
  have i3 : IntervalIntegrable (fun x => fpaRev (a1 vt ε x) (a2 vt ε x)) volume vt 1 :=
    ((psi_intervalIntegrable hvt0 hvt1).add intervalIntegrable_const).congr_ae
      ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e3 x hx).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e1 x hx),
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e2 x hx),
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e3 x hx),
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      intervalIntegral.integral_add (psi_intervalIntegrable hvt0 hvt1) intervalIntegrable_const,
      psi_integral_eq_Rmu hvt0 hvt1, ← R_mu_unif_eq_Rmu hvt0 hvt1, intervalIntegral.integral_const]
  simp [smul_eq_mul]; ring

theorem actualPayoff1_eq {vt ε : ℝ} (hvt0 : 0 < vt) (hvt1 : vt ≤ 1)
    (hroot : 2 * vt ^ 2 * (1 + Real.log vt) = 1) (hε0 : 0 < ε) :
    actualPayoff1 vt ε = vt ^ 2 / 2 - ε / 2 := by
  unfold actualPayoff1
  have e1 : ∀ x ∈ uIoc (0 : ℝ) (vt / 2), fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x) = 0 := by
    intro x hx; rw [uIoc_of_le (by linarith)] at hx
    unfold fpaPayoff fpaAlloc v1 a1 a2; simp [hx.2, not_lt.mpr hε0.le, ne_of_lt hε0]
  have e2 : ∀ x ∈ uIoc (vt / 2) vt, fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x) = x - ε := by
    intro x hx; rw [uIoc_of_le (by linarith)] at hx
    unfold fpaPayoff fpaAlloc v1 a1 a2; simp [not_le.mpr hx.1, hx.2, hε0]
  have e3 : ∀ x ∈ uIoc vt 1, fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x) =
      (1 / 2 : ℝ) * (x - psi vt x - ε) := by
    intro x hx; rw [uIoc_of_le hvt1] at hx
    unfold fpaPayoff fpaAlloc v1 a1 a2
    simp [not_le.mpr hx.1, show ¬ (x ≤ vt / 2) by linarith [hx.1]]; ring
  have hpsi_int := psi_intervalIntegrable hvt0 hvt1
  have i1 : IntervalIntegrable (fun x => fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x)) volume 0 (vt / 2) :=
    intervalIntegrable_const.congr_ae ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e1 x hx).symm))
  have i2 : IntervalIntegrable (fun x => fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x)) volume (vt / 2) vt :=
    ((continuous_id.intervalIntegrable _ _).sub intervalIntegrable_const).congr_ae
      ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e2 x hx).symm))
  have i3_base : IntervalIntegrable (fun x => x - psi vt x - ε) volume vt 1 :=
    ((continuous_id.intervalIntegrable vt 1).sub hpsi_int).sub intervalIntegrable_const
  have i3 : IntervalIntegrable (fun x => fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x)) volume vt 1 :=
    (i3_base.const_mul (1 / 2 : ℝ)).congr_ae
      ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e3 x hx).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e1 x hx),
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e2 x hx),
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e3 x hx),
      intervalIntegral.integral_zero, zero_add, int_sub_const, intervalIntegral.integral_const_mul]
  have hi2 : ∫ x in vt..1, (x - psi vt x - ε) = (1 - vt ^ 2) / 2 - Rmu vt - (1 - vt) * ε := by
    have hsub1 : IntervalIntegrable (fun x => x - psi vt x) volume vt 1 :=
      (continuous_id.intervalIntegrable vt 1).sub hpsi_int
    rw [intervalIntegral.integral_sub hsub1 intervalIntegrable_const,
        intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := psi vt)
          (continuous_id.intervalIntegrable vt 1) hpsi_int,
        integral_id, psi_integral_eq_Rmu hvt0 hvt1, intervalIntegral.integral_const]
    simp [smul_eq_mul]
  rw [hi2]; unfold Rmu at *; linarith

private lemma inv_psi_props {vt s : ℝ} (hvt0 : 0 < vt) (hvt1 : vt < 1)
    (hs0 : 0 < s) (hs1 : s ≤ psi vt 1) :
    let q := s + Real.sqrt (s ^ 2 + vt ^ 2)
    vt < q ∧ q ≤ 1 ∧ psi vt q = s := by
  intro q
  have hsq_pos : 0 < s ^ 2 + vt ^ 2 := by positivity
  have hvt_lt_sqrt : vt < Real.sqrt (s ^ 2 + vt ^ 2) := by
    rw [Real.lt_sqrt hvt0.le]; nlinarith
  have hvt_lt_q : vt < q := by linarith
  have hq_pos : 0 < q := by linarith
  have hquad : q ^ 2 - 2 * s * q - vt ^ 2 = 0 := by
    dsimp [q]; have hsq := Real.sq_sqrt hsq_pos.le; nlinarith
  have hpsi_q : psi vt q = s := by
    unfold psi; rw [div_eq_iff (by linarith : 2 * q ≠ 0)]; linarith
  have hq_le1 : q ≤ 1 := by
    by_contra hgt; push Not at hgt; unfold psi at hs1 hpsi_q
    have : s < (q ^ 2 - vt ^ 2) / (2 * q) := by
      have h1 : (1 ^ 2 - vt ^ 2) / (2 * 1) < (q ^ 2 - vt ^ 2) / (2 * q) := by
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
      linarith
    linarith
  exact ⟨hvt_lt_q, hq_le1, hpsi_q⟩

/-- Automatic discharge of `IntervalIntegrable` for `fpaPayoff (v1 x) δ (a2 vt ε x)`
    on both `[0, vt]` and `[vt, 1]` (closing item 2 of STATEMENT_CHECK.md!). -/
lemma dev1_intervalIntegrable {vt ε δ : ℝ} (hvt0 : 0 < vt) (hvt1 : vt < 1) (_hε0 : 0 < ε) :
    IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) volume 0 vt ∧
    IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) volume vt 1 := by
  have ha2_m : Measurable (a2 vt ε) := by
    unfold a2
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    unfold psi
    exact (((measurable_id.pow_const (2 : ℕ)).sub measurable_const).div
      (measurable_const.mul measurable_id)).add measurable_const
  have hf_m : Measurable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) := by
    unfold fpaPayoff fpaAlloc v1
    refine (Measurable.ite (measurableSet_lt ha2_m measurable_const) measurable_const ?_).mul
      (measurable_id.sub measurable_const)
    exact Measurable.ite (measurableSet_eq_fun measurable_const ha2_m) measurable_const measurable_const
  have hbd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) volume a b := by
    intro a b ha hab hb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine IntegrableOn.of_bound (measure_Ioc_lt_top) hf_m.aestronglyMeasurable (1 + |δ|) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    unfold fpaPayoff fpaAlloc v1
    have hx_bd : |x - δ| ≤ 1 + |δ| := by
      have hx0 : 0 ≤ x := le_trans ha hx.1.le
      have hx1 : x ≤ 1 := le_trans hx.2 hb
      calc |x - δ| ≤ |x| + |δ| := abs_sub x δ
        _ = x + |δ| := by rw [abs_of_nonneg hx0]
        _ ≤ 1 + |δ| := by linarith
    have hpos_bd : 0 ≤ 1 + |δ| := by positivity
    split_ifs <;> simp <;> linarith
  exact ⟨hbd 0 vt le_rfl hvt0.le hvt1.le, hbd vt 1 hvt0.le hvt1.le le_rfl⟩

/-- **Coarse obedience for buyer 1**, derived directly from `fpaPayoff (v1 x) δ (a2 x)`. -/
theorem actualDev1_le_actualPayoff1 {vt ε δ : ℝ}
    (hvt_lo : (2 : ℝ) / 3 < vt) (hvt_hi : vt < 1)
    (hroot : 2 * vt ^ 2 * (1 + Real.log vt) = 1)
    (hε0 : 0 < ε) (hε_hi : ε ≤ vt ^ 2 / 4)
    (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1) :
    actualDev1 vt ε δ ≤ actualPayoff1 vt ε := by
  have hvt0 : 0 < vt := by linarith
  rw [actualPayoff1_eq hvt0 hvt_hi.le hroot hε0]
  unfold actualDev1
  have hpsi_pos : ∀ x : ℝ, vt < x → 0 < psi vt x := by
    intro x hx; unfold psi; exact div_pos (by nlinarith) (by linarith)
  by_cases h0 : δ = 0
  · subst h0
    have e1 : ∀ x ∈ uIoc (0 : ℝ) (vt / 2), fpaPayoff (v1 x) 0 (a2 vt ε x) = 0 := by
      intro x hx; rw [uIoc_of_le (by linarith)] at hx
      unfold fpaPayoff fpaAlloc v1 a2; simp [hx.2, not_lt.mpr hε0.le, ne_of_lt hε0]
    have e2 : ∀ x ∈ uIoc (vt / 2) vt, fpaPayoff (v1 x) 0 (a2 vt ε x) = (1 / 2 : ℝ) * x := by
      intro x hx; rw [uIoc_of_le (by linarith)] at hx
      unfold fpaPayoff fpaAlloc v1 a2; simp [not_le.mpr hx.1, hx.2]
    have e3 : ∀ x ∈ uIoc vt 1, fpaPayoff (v1 x) 0 (a2 vt ε x) = 0 := by
      intro x hx; rw [uIoc_of_le hvt_hi.le] at hx
      have hp : 0 < psi vt x + ε := by linarith [hpsi_pos x hx.1]
      unfold fpaPayoff fpaAlloc v1 a2
      simp [not_le.mpr hx.1, show ¬ (x ≤ vt / 2) by linarith [hx.1], not_lt.mpr hp.le, ne_of_lt hp]
    have i1 : IntervalIntegrable (fun x => fpaPayoff (v1 x) 0 (a2 vt ε x)) volume 0 (vt / 2) :=
      intervalIntegrable_const.congr_ae ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e1 x hx).symm))
    have i2 : IntervalIntegrable (fun x => fpaPayoff (v1 x) 0 (a2 vt ε x)) volume (vt / 2) vt :=
      ((continuous_id.intervalIntegrable _ _).const_mul (1 / 2 : ℝ)).congr_ae
        ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e2 x hx).symm))
    have i3 : IntervalIntegrable (fun x => fpaPayoff (v1 x) 0 (a2 vt ε x)) volume vt 1 :=
      intervalIntegrable_const.congr_ae ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e3 x hx).symm))
    rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
        ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
        intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e1 x hx),
        intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e2 x hx),
        intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e3 x hx),
        intervalIntegral.integral_zero, intervalIntegral.integral_zero,
        intervalIntegral.integral_const_mul, integral_id]
    nlinarith
  · by_cases hlt : δ < ε
    · have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm h0)
      have e1 : ∀ x ∈ uIoc (0 : ℝ) (vt / 2), fpaPayoff (v1 x) δ (a2 vt ε x) = 0 := by
        intro x hx; rw [uIoc_of_le (by linarith)] at hx
        unfold fpaPayoff fpaAlloc v1 a2; simp [hx.2, not_lt.mpr hlt.le, ne_of_lt hlt]
      have e2 : ∀ x ∈ uIoc (vt / 2) vt, fpaPayoff (v1 x) δ (a2 vt ε x) = x - δ := by
        intro x hx; rw [uIoc_of_le (by linarith)] at hx
        unfold fpaPayoff fpaAlloc v1 a2; simp [not_le.mpr hx.1, hx.2, hδpos]
      have e3 : ∀ x ∈ uIoc vt 1, fpaPayoff (v1 x) δ (a2 vt ε x) = 0 := by
        intro x hx; rw [uIoc_of_le hvt_hi.le] at hx
        have hp : δ < psi vt x + ε := by linarith [hpsi_pos x hx.1]
        unfold fpaPayoff fpaAlloc v1 a2
        simp [not_le.mpr hx.1, show ¬ (x ≤ vt / 2) by linarith [hx.1], not_lt.mpr hp.le, ne_of_lt hp]
      have i1 : IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) volume 0 (vt / 2) :=
        intervalIntegrable_const.congr_ae ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e1 x hx).symm))
      have i2 : IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) volume (vt / 2) vt :=
        ((continuous_id.intervalIntegrable _ _).sub intervalIntegrable_const).congr_ae
          ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e2 x hx).symm))
      have i3 : IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) volume vt 1 :=
        intervalIntegrable_const.congr_ae ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e3 x hx).symm))
      rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
          ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
          intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e1 x hx),
          intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e2 x hx),
          intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e3 x hx),
          intervalIntegral.integral_zero, intervalIntegral.integral_zero, int_sub_const]
      nlinarith
    · by_cases heq : δ = ε
      · subst heq
        have e1 : ∀ x ∈ uIoc (0 : ℝ) (vt / 2), fpaPayoff (v1 x) δ (a2 vt δ x) = (1 / 2 : ℝ) * (x - δ) := by
          intro x hx; rw [uIoc_of_le (by linarith)] at hx; unfold fpaPayoff fpaAlloc v1 a2; simp [hx.2]
        have e2 : ∀ x ∈ uIoc (vt / 2) vt, fpaPayoff (v1 x) δ (a2 vt δ x) = x - δ := by
          intro x hx; rw [uIoc_of_le (by linarith)] at hx; unfold fpaPayoff fpaAlloc v1 a2; simp [not_le.mpr hx.1, hx.2, hε0]
        have e3 : ∀ x ∈ uIoc vt 1, fpaPayoff (v1 x) δ (a2 vt δ x) = 0 := by
          intro x hx; rw [uIoc_of_le hvt_hi.le] at hx
          have hp : δ < psi vt x + δ := by linarith [hpsi_pos x hx.1]
          unfold fpaPayoff fpaAlloc v1 a2
          simp [not_le.mpr hx.1, show ¬ (x ≤ vt / 2) by linarith [hx.1], not_lt.mpr hp.le, ne_of_lt hp]
        have i1 : IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt δ x)) volume 0 (vt / 2) :=
          (((continuous_id.intervalIntegrable _ _).sub intervalIntegrable_const).const_mul (1 / 2 : ℝ)).congr_ae
            ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e1 x hx).symm))
        have i2 : IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt δ x)) volume (vt / 2) vt :=
          ((continuous_id.intervalIntegrable _ _).sub intervalIntegrable_const).congr_ae
            ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e2 x hx).symm))
        have i3 : IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt δ x)) volume vt 1 :=
          intervalIntegrable_const.congr_ae ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e3 x hx).symm))
        rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
            ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
            intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e1 x hx),
            intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e2 x hx),
            intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e3 x hx),
            intervalIntegral.integral_zero, intervalIntegral.integral_const_mul,
            int_sub_const, int_sub_const]
        nlinarith
      · by_cases hmid : δ ≤ psi vt 1 + ε
        · have hδ_gt_ε : ε < δ := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
          set s := δ - ε
          have hs0 : 0 < s := by linarith
          have hs1 : s ≤ psi vt 1 := by linarith
          obtain ⟨hvt_lt_q, hq_le1, hpsi_q⟩ := inv_psi_props hvt0 hvt_hi hs0 hs1
          set q := s + Real.sqrt (s ^ 2 + vt ^ 2)
          have e1 : ∀ x ∈ uIoc (0 : ℝ) (vt / 2), fpaPayoff (v1 x) δ (a2 vt ε x) = x - δ := by
            intro x hx; rw [uIoc_of_le (by linarith)] at hx
            unfold fpaPayoff fpaAlloc v1 a2; simp [hx.2, hδ_gt_ε]
          have e2 : ∀ x ∈ uIoc (vt / 2) vt, fpaPayoff (v1 x) δ (a2 vt ε x) = x - δ := by
            intro x hx; rw [uIoc_of_le (by linarith)] at hx
            unfold fpaPayoff fpaAlloc v1 a2; simp [not_le.mpr hx.1, hx.2, show 0 < δ by linarith]
          have e3_ae : (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) =ᵐ[volume.restrict (Ioo vt q)] (fun x => x - δ) := by
            refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_
            have hxpos : 0 < x := by linarith [hx.1]
            have hqpos : 0 < q := by linarith
            have hlt_psi : psi vt x < s := by
              rw [← hpsi_q]; unfold psi; rw [div_lt_div_iff₀ (by linarith) (by linarith)]
              have hfac : (q ^ 2 - vt ^ 2) * (2 * x) - (x ^ 2 - vt ^ 2) * (2 * q) =
                          2 * (q - x) * (x * q + vt ^ 2) := by ring
              have hpos : 0 < 2 * (q - x) * (x * q + vt ^ 2) := by
                have h1 : 0 < q - x := by linarith [hx.2]
                have h2 : 0 < x * q + vt ^ 2 := by positivity
                positivity
              linarith
            unfold fpaPayoff fpaAlloc v1 a2
            simp [not_le.mpr hx.1, show ¬ (x ≤ vt / 2) by linarith [hx.1], show psi vt x + ε < δ by linarith]
          have e3_uIoc : (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) =ᵐ[volume.restrict (uIoc vt q)] (fun x => x - δ) := by
            rw [uIoc_of_le hvt_lt_q.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact e3_ae
          have i1 : IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) volume 0 (vt / 2) :=
            ((continuous_id.intervalIntegrable _ _).sub intervalIntegrable_const).congr_ae
              ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e1 x hx).symm))
          have i2 : IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) volume (vt / 2) vt :=
            ((continuous_id.intervalIntegrable _ _).sub intervalIntegrable_const).congr_ae
              ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e2 x hx).symm))
          have i3 : IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) volume vt q :=
            ((continuous_id.intervalIntegrable _ _).sub intervalIntegrable_const).congr_ae e3_uIoc.symm
          have e4 : ∀ x ∈ uIoc q 1, fpaPayoff (v1 x) δ (a2 vt ε x) = 0 := by
            intro x hx; rw [uIoc_of_le hq_le1] at hx
            have hgt_psi : s < psi vt x := by
              have hxpos : 0 < x := by linarith [hx.1]
              have hqpos : 0 < q := by linarith
              rw [← hpsi_q]; unfold psi; rw [div_lt_div_iff₀ (by linarith) (by linarith)]
              have hfac : (x ^ 2 - vt ^ 2) * (2 * q) - (q ^ 2 - vt ^ 2) * (2 * x) =
                          2 * (x - q) * (x * q + vt ^ 2) := by ring
              have hpos : 0 < 2 * (x - q) * (x * q + vt ^ 2) := by
                have h1 : 0 < x - q := by linarith [hx.1]
                have h2 : 0 < x * q + vt ^ 2 := by positivity
                positivity
              linarith
            have hδlt : δ < psi vt x + ε := by linarith
            unfold fpaPayoff fpaAlloc v1 a2
            simp [not_le.mpr (by linarith [hx.1] : vt < x),
                  show ¬ (x ≤ vt / 2) by linarith [hx.1],
                  not_lt.mpr hδlt.le, ne_of_lt hδlt]
          have i4 : IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) volume q 1 :=
            intervalIntegrable_const.congr_ae ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e4 x hx).symm))
          rw [← intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4,
              ← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
              ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
              intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e1 x hx),
              intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e2 x hx),
              intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict e3_uIoc),
              intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e4 x hx),
              intervalIntegral.integral_zero, int_sub_const, int_sub_const, int_sub_const]
          have hq_sq : q ^ 2 - vt ^ 2 = 2 * q * s := by
            unfold psi at hpsi_q; rw [div_eq_iff (by linarith : 2 * q ≠ 0)] at hpsi_q; linarith
          nlinarith
        · have hδ_gt : psi vt 1 + ε < δ := lt_of_not_ge hmid
          have hδ_gt_ε : ε < δ := by have := hpsi_pos 1 hvt_hi; linarith
          have e1 : ∀ x ∈ uIoc (0 : ℝ) (vt / 2), fpaPayoff (v1 x) δ (a2 vt ε x) = x - δ := by
            intro x hx; rw [uIoc_of_le (by linarith)] at hx
            unfold fpaPayoff fpaAlloc v1 a2; simp [hx.2, hδ_gt_ε]
          have e2 : ∀ x ∈ uIoc (vt / 2) vt, fpaPayoff (v1 x) δ (a2 vt ε x) = x - δ := by
            intro x hx; rw [uIoc_of_le (by linarith)] at hx
            unfold fpaPayoff fpaAlloc v1 a2; simp [not_le.mpr hx.1, hx.2, show 0 < δ by linarith]
          have e3 : ∀ x ∈ uIoc vt 1, fpaPayoff (v1 x) δ (a2 vt ε x) = x - δ := by
            intro x hx; rw [uIoc_of_le hvt_hi.le] at hx
            have hle : psi vt x ≤ psi vt 1 := by
              unfold psi; rw [div_le_div_iff₀ (by linarith [hx.1]) (by norm_num)]; nlinarith [hx.1, hx.2]
            unfold fpaPayoff fpaAlloc v1 a2
            simp [not_le.mpr hx.1, show ¬ (x ≤ vt / 2) by linarith [hx.1], show psi vt x + ε < δ by linarith]
          have i1 : IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) volume 0 (vt / 2) :=
            ((continuous_id.intervalIntegrable _ _).sub intervalIntegrable_const).congr_ae
              ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e1 x hx).symm))
          have i2 : IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) volume (vt / 2) vt :=
            ((continuous_id.intervalIntegrable _ _).sub intervalIntegrable_const).congr_ae
              ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e2 x hx).symm))
          have i3 : IntervalIntegrable (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) volume vt 1 :=
            ((continuous_id.intervalIntegrable _ _).sub intervalIntegrable_const).congr_ae
              ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e3 x hx).symm))
          rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
              ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
              intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e1 x hx),
              intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e2 x hx),
              intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e3 x hx),
              int_sub_const, int_sub_const, int_sub_const]
          unfold psi at hδ_gt; nlinarith

theorem actualPayoff2_eq_actualPayoff1 {vt ε : ℝ} (hvt0 : 0 < vt) (hvt1 : vt ≤ 1) (hε0 : 0 < ε) :
    actualPayoff2 vt ε = actualPayoff1 vt ε := by
  unfold actualPayoff2 actualPayoff1
  have hne : ∀ᵐ x ∂volume, x ≠ vt / 2 := by simp [ae_iff, measure_singleton]
  have hleft_ae : (fun x => fpaPayoff (v2 vt x) (a2 vt ε x) (a1 vt ε x)) =ᵐ[volume.restrict (uIoc 0 vt)]
                  (fun x => fpaPayoff (v1 (vt - x)) (a1 vt ε (vt - x)) (a2 vt ε (vt - x))) := by
    have hmem : ∀ᵐ x ∂(volume.restrict (uIoc 0 vt)), x ∈ uIoc 0 vt := ae_restrict_mem measurableSet_uIoc
    filter_upwards [ae_restrict_of_ae hne, hmem] with x hxne hx
    rw [uIoc_of_le hvt0.le] at hx
    have hv : v2 vt x = vt - x := by unfold v2; simp [hx.2]
    have ha1 := a1_comp_v2_on_Icc (vt := vt) (ε := ε) hx.1.le hxne
    have ha2 := a2_comp_v2_on_Icc (vt := vt) (ε := ε) hx.1.le hxne
    rw [hv] at ha1 ha2; simp [v1, hv, ha1, ha2]
  have hright_ae : (fun x => fpaPayoff (v2 vt x) (a2 vt ε x) (a1 vt ε x)) =ᵐ[volume.restrict (uIoc vt 1)]
                   (fun x => fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x)) := by
    have hmem : ∀ᵐ x ∂(volume.restrict (uIoc vt 1)), x ∈ uIoc vt 1 := ae_restrict_mem measurableSet_uIoc
    filter_upwards [hmem] with x hx
    rw [uIoc_of_le hvt1] at hx
    simp [v1, v2, a1, a2, not_le.mpr hx.1, show ¬ (x ≤ vt / 2) by linarith [hx.1]]
  have hpsi_int := psi_intervalIntegrable hvt0 hvt1
  have e1_rhs : ∀ x ∈ uIoc (0 : ℝ) (vt / 2), fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x) = 0 := by
    intro x hx; rw [uIoc_of_le (by linarith)] at hx
    unfold fpaPayoff fpaAlloc v1 a1 a2; simp [hx.2, not_lt.mpr hε0.le, ne_of_lt hε0]
  have e2_rhs : ∀ x ∈ uIoc (vt / 2) vt, fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x) = x - ε := by
    intro x hx; rw [uIoc_of_le (by linarith)] at hx
    unfold fpaPayoff fpaAlloc v1 a1 a2; simp [not_le.mpr hx.1, hx.2, hε0]
  have e3_rhs : ∀ x ∈ uIoc vt 1, fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x) =
      (1 / 2 : ℝ) * (x - psi vt x - ε) := by
    intro x hx; rw [uIoc_of_le hvt1] at hx
    unfold fpaPayoff fpaAlloc v1 a1 a2
    simp [not_le.mpr hx.1, show ¬ (x ≤ vt / 2) by linarith [hx.1]]; ring
  have ir1 : IntervalIntegrable (fun x => fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x)) volume 0 (vt / 2) :=
    intervalIntegrable_const.congr_ae ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e1_rhs x hx).symm))
  have ir2 : IntervalIntegrable (fun x => fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x)) volume (vt / 2) vt :=
    ((continuous_id.intervalIntegrable _ _).sub intervalIntegrable_const).congr_ae
      ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e2_rhs x hx).symm))
  have ir_left := ir1.trans ir2
  have ir_right : IntervalIntegrable (fun x => fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x)) volume vt 1 :=
    ((((continuous_id.intervalIntegrable vt 1).sub hpsi_int).sub intervalIntegrable_const).const_mul (1 / 2 : ℝ)).congr_ae
      ((ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => (e3_rhs x hx).symm))
  have il_left_base : IntervalIntegrable (fun x => fpaPayoff (v1 (vt - x)) (a1 vt ε (vt - x)) (a2 vt ε (vt - x))) volume 0 vt := by
    have htmp := ir_left.comp_sub_left vt; simp only [sub_self, sub_zero] at htmp; exact htmp.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (il_left_base.congr_ae hleft_ae.symm) (ir_right.congr_ae hright_ae.symm),
      ← intervalIntegral.integral_add_adjacent_intervals ir_left ir_right]
  congr 1
  · rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hleft_ae)]
    simpa using intervalIntegral.integral_comp_sub_left
      (fun x => fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x)) vt (a := 0) (b := vt)
  · rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hright_ae)]

/-- Buyer 2's deviation payoff equals buyer 1's for every fixed bid `δ`, with **zero**
    undischarged integrability hypotheses! -/
theorem actualDev2_eq_actualDev1 {vt ε δ : ℝ} (hvt0 : 0 < vt) (hvt1 : vt < 1) (hε0 : 0 < ε) :
    actualDev2 vt ε δ = actualDev1 vt ε δ := by
  obtain ⟨h_int1, h_int2⟩ := dev1_intervalIntegrable hvt0 hvt1 hε0 (δ := δ)
  unfold actualDev2 actualDev1
  have hne : ∀ᵐ x ∂volume, x ≠ vt / 2 := by simp [ae_iff, measure_singleton]
  have hleft_ae : (fun x => fpaPayoff (v2 vt x) δ (a1 vt ε x)) =ᵐ[volume.restrict (uIoc 0 vt)]
                  (fun x => fpaPayoff (v1 (vt - x)) δ (a2 vt ε (vt - x))) := by
    have hmem : ∀ᵐ x ∂(volume.restrict (uIoc 0 vt)), x ∈ uIoc 0 vt := ae_restrict_mem measurableSet_uIoc
    filter_upwards [ae_restrict_of_ae hne, hmem] with x hxne hx
    rw [uIoc_of_le hvt0.le] at hx
    have hv : v2 vt x = vt - x := by unfold v2; simp [hx.2]
    have ha2 := a2_comp_v2_on_Icc (vt := vt) (ε := ε) hx.1.le hxne
    rw [hv] at ha2; simp [v1, hv, ha2]
  have hright_ae : (fun x => fpaPayoff (v2 vt x) δ (a1 vt ε x)) =ᵐ[volume.restrict (uIoc vt 1)]
                   (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) := by
    have hmem : ∀ᵐ x ∂(volume.restrict (uIoc vt 1)), x ∈ uIoc vt 1 := ae_restrict_mem measurableSet_uIoc
    filter_upwards [hmem] with x hx
    rw [uIoc_of_le hvt1.le] at hx
    simp [v1, v2, a1, a2, not_le.mpr hx.1, show ¬ (x ≤ vt / 2) by linarith [hx.1]]
  have il_left_base : IntervalIntegrable (fun x => fpaPayoff (v1 (vt - x)) δ (a2 vt ε (vt - x))) volume 0 vt := by
    have htmp := h_int1.comp_sub_left vt; simp only [sub_self, sub_zero] at htmp; exact htmp.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (il_left_base.congr_ae hleft_ae.symm) (h_int2.congr_ae hright_ae.symm),
      ← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2]
  congr 1
  · rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hleft_ae)]
    simpa using intervalIntegral.integral_comp_sub_left
      (fun x => fpaPayoff (v1 x) δ (a2 vt ε x)) vt (a := 0) (b := vt)
  · rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hright_ae)]

/-- Coarse obedience for **buyer 2**, with **zero** undischarged integrability hypotheses! -/
theorem actualDev2_le_actualPayoff2 {vt ε δ : ℝ}
    (hvt_lo : (2 : ℝ) / 3 < vt) (hvt_hi : vt < 1)
    (hroot : 2 * vt ^ 2 * (1 + Real.log vt) = 1)
    (hε0 : 0 < ε) (hε_hi : ε ≤ vt ^ 2 / 4)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    actualDev2 vt ε δ ≤ actualPayoff2 vt ε := by
  have hvt0 : 0 < vt := by linarith
  rw [actualDev2_eq_actualDev1 hvt0 hvt_hi hε0, actualPayoff2_eq_actualPayoff1 hvt0 hvt_hi.le hε0]
  exact actualDev1_le_actualPayoff1 hvt_lo hvt_hi hroot hε0 hε_hi hδ0 hδ1

/-- **Main Theorem (Part B, repaired per STATEMENT_CHECK.md!):**
    For `N = 2` and `μ = U[0, 1]`, the explicit exchangeable pooling-reversal coupling
    `(v1, v2 vt)` with `m₂ > 1/2` has `R_mu_unif K̃` as its **exact infimum**:
    - both marginals are exactly `U[0, 1]` (`v2_isUniform01`),
    - `m₂ - 2 K̃ = R_mu_unif K̃`,
    - **both** buyers satisfy coarse obedience for every `ε ∈ (0, vt^2/4]` and `δ ∈ [0, 1]`,
    - **lower bound (Theorem 4):** `R_mu_unif K̃ ≤ actualRev vt ε`,
    - **upper bound:** for every `η > 0`, some `ε ∈ (0, vt^2/4]` achieves `actualRev vt ε < R_mu_unif K̃ + η`. -/
theorem pooling_reversal_attains_infimum :
    ∃ vt : ℝ, (2 : ℝ) / 3 < vt ∧ vt < 1 ∧
      let m := (1 : ℝ) / 2
      let m₂ := ∫ x in (0 : ℝ)..1, max (v1 x) (v2 vt x)
      let K_tilde := vt ^ 2 / 2
      m < m₂ ∧
      m₂ - 2 * K_tilde = R_mu_unif K_tilde ∧
      IsUniform01 (volume.restrict (Icc (0 : ℝ) 1)) (v2 vt) ∧
      (∀ x, 0 ≤ x → v2 vt (v2 vt x) = x) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ vt ^ 2 / 4 →
        R_mu_unif K_tilde ≤ actualRev vt ε ∧
        actualPayoff1 vt ε = K_tilde - ε / 2 ∧
        actualPayoff2 vt ε = K_tilde - ε / 2 ∧
        (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → actualDev1 vt ε δ ≤ actualPayoff1 vt ε) ∧
        (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → actualDev2 vt ε δ ≤ actualPayoff2 vt ε)) ∧
      (∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ε ≤ vt ^ 2 / 4 ∧
        actualRev vt ε < R_mu_unif K_tilde + η) := by
  obtain ⟨vt, hlo, hhi, hroot⟩ := exists_vtilde
  have hvt0 : 0 < vt := by linarith
  refine ⟨vt, hlo, hhi, ?_, ?_, v2_isUniform01 hvt0.le hhi.le, fun x hx => v2_involutive hx, ?_, ?_⟩
  · rw [m2_actual_eq hvt0 hhi.le]; nlinarith
  · rw [m2_actual_eq hvt0 hhi.le, R_mu_unif_eq_Rmu hvt0 hhi.le]; unfold Rmu; linarith
  · intro ε hε0 hε_hi
    refine ⟨?_, actualPayoff1_eq hvt0 hhi.le hroot hε0, ?_, ?_, ?_⟩
    · rw [actualRev_eq hvt0 hhi.le hε0]; linarith
    · rw [actualPayoff2_eq_actualPayoff1 hvt0 hhi.le hε0, actualPayoff1_eq hvt0 hhi.le hroot hε0]
    · intro δ hδ0 hδ1; exact actualDev1_le_actualPayoff1 hlo hhi hroot hε0 hε_hi hδ0 hδ1
    · intro δ hδ0 hδ1; exact actualDev2_le_actualPayoff2 hlo hhi hroot hε0 hε_hi hδ0 hδ1
  · intro η hη
    refine ⟨min (vt ^ 2 / 4) (η / 2), lt_min (by positivity) (by linarith), min_le_left _ _, ?_⟩
    rw [actualRev_eq hvt0 hhi.le (lt_min (by positivity) (by linarith))]
    linarith [min_le_right (vt ^ 2 / 4) (η / 2)]

/-- **Swarm-4 Concrete Witness (`exact_attainment_impossible_witness_pooling`):**
    Instantiates **ALL** hypotheses of the repaired `exact_attainment_impossible_n2`
    simultaneously using the **real** Part B pooling-reversal coupling `(v1, v2 vt, a1 vt ε, a2 vt ε)`
    at `ε = vt^2 / 4` (with genuine coarse obedience for both buyers and `R_mu_unif`!). -/
theorem exact_attainment_impossible_witness_pooling :
    ∃ vt : ℝ, (2 : ℝ) / 3 < vt ∧ vt < 1 ∧
      let P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
      let ε := vt ^ 2 / 4
      let K_tilde := vt ^ 2 / 2
      IsUniform01 P v1 ∧
      IsUniform01 P (v2 vt) ∧
      (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∫ x, fpaPayoff (v1 x) δ (a2 vt ε x) ∂P ≤ ∫ x, fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x) ∂P) ∧
      (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∫ x, fpaPayoff (v2 vt x) δ (a1 vt ε x) ∂P ≤ ∫ x, fpaPayoff (v2 vt x) (a2 vt ε x) (a1 vt ε x) ∂P) ∧
      (∫ x, fpaRev (a1 vt ε x) (a2 vt ε x) ∂P) ≠ R_mu_unif K_tilde := by
  obtain ⟨vt, hlo, hhi, hroot⟩ := exists_vtilde
  have hvt0 : 0 < vt := by linarith
  let P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp [P, Real.volume_Icc]⟩
  have hP_int : ∀ f : ℝ → ℝ, ∫ x, f x ∂P = ∫ x in (0 : ℝ)..1, f x := by
    intro f
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact MeasureTheory.integral_Icc_eq_integral_Ioc
  set ε : ℝ := vt ^ 2 / 4
  set K_tilde : ℝ := vt ^ 2 / 2
  have hε0 : 0 < ε := by positivity
  have hK_pos : 0 < K_tilde := by positivity
  have hK_lt : K_tilde < 1 / 2 := by dsimp [K_tilde]; nlinarith
  have hv1_u : IsUniform01 P v1 := ⟨measurable_id, Measure.map_id⟩
  have hv2_u : IsUniform01 P (v2 vt) := v2_isUniform01 hvt0.le hhi.le
  have hob1 : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∫ x, fpaPayoff (v1 x) δ (a2 vt ε x) ∂P ≤ ∫ x, fpaPayoff (v1 x) (a1 vt ε x) (a2 vt ε x) ∂P := by
    intro δ hδ0 hδ1
    rw [hP_int, hP_int]
    exact actualDev1_le_actualPayoff1 hlo hhi hroot hε0 le_rfl hδ0 hδ1
  have hob2 : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∫ x, fpaPayoff (v2 vt x) δ (a1 vt ε x) ∂P ≤ ∫ x, fpaPayoff (v2 vt x) (a2 vt ε x) (a1 vt ε x) ∂P := by
    intro δ hδ0 hδ1
    rw [hP_int, hP_int]
    exact actualDev2_le_actualPayoff2 hlo hhi hroot hε0 le_rfl hδ0 hδ1
  have hneq : (∫ x, fpaRev (a1 vt ε x) (a2 vt ε x) ∂P) ≠ R_mu_unif K_tilde := by
    rw [hP_int]
    change actualRev vt ε ≠ R_mu_unif (vt ^ 2 / 2)
    rw [actualRev_eq hvt0 hhi.le hε0]; linarith
  exact ⟨vt, hlo, hhi, hv1_u, hv2_u, hob1, hob2, hneq⟩

/-- **Corollary (`pooling_reversal_exact_crg_infimum`):**
    Combines `pooling_reversal_attains_infimum`, `theorem4_lower_bound_unif_n2`, and
    `exact_attainment_impossible_n2` into a single statement for the explicit
    pooling-reversal prior `(v1, v2 vt)` with `μ = U[0, 1]` and `m₂ > 1/2`:
    1. Every deterministic two-buyer BCCE `(a₁, a₂)` measurable in `x` (no `0 < Kᵢ < 1/2`
       restriction!) has revenue strictly greater than `R_mu_unif K̃`. (Note: because the
       bids here are functions of `x` and `x` fixes both values, this corollary alone does
       not cover equilibria with extra randomness in the bids; all equilibria, including
       those with arbitrary extra randomness on any probability space, are covered by
       `theorem4_lower_bound_unif_n2` and `exact_attainment_impossible_n2` above.)
    2. For every `η > 0`, some explicit `ε`-premium BCCE `(a1 vt ε, a2 vt ε)` of this
       prior achieves revenue `< R_mu_unif K̃ + η`.
    Thus `R_mu_unif K̃` is the **exact infimum** over all two-buyer BCCEs of this prior
    (combining (2) with the general-space theorems above), and is **never** attained by
    any single equilibrium. -/
theorem pooling_reversal_exact_crg_infimum :
    ∃ vt : ℝ, (2 : ℝ) / 3 < vt ∧ vt < 1 ∧
      let P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
      let K_tilde := vt ^ 2 / 2
      (1 : ℝ) / 2 < ∫ x, max (v1 x) (v2 vt x) ∂P ∧
      (∀ (a₁ a₂ : ℝ → ℝ),
        Measurable a₁ → Measurable a₂ →
        (∀ x, 0 ≤ a₁ x) → (∀ x, 0 ≤ a₂ x) →
        Integrable a₁ P → Integrable a₂ P →
        Integrable (fun x => fpaRev (a₁ x) (a₂ x)) P →
        Integrable (fun x => fpaPayoff (v1 x) (a₁ x) (a₂ x)) P →
        Integrable (fun x => fpaPayoff (v2 vt x) (a₂ x) (a₁ x)) P →
        Integrable (fun x => fpaAlloc (a₁ x) (a₂ x) * v1 x +
                             fpaAlloc (a₂ x) (a₁ x) * v2 vt x) P →
        (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
          ∫ x, fpaPayoff (v1 x) δ (a₂ x) ∂P ≤ ∫ x, fpaPayoff (v1 x) (a₁ x) (a₂ x) ∂P) →
        (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
          ∫ x, fpaPayoff (v2 vt x) δ (a₁ x) ∂P ≤ ∫ x, fpaPayoff (v2 vt x) (a₂ x) (a₁ x) ∂P) →
        R_mu_unif K_tilde < ∫ x, fpaRev (a₁ x) (a₂ x) ∂P) ∧
      (∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ε ≤ vt ^ 2 / 4 ∧
        (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → actualDev1 vt ε δ ≤ actualPayoff1 vt ε) ∧
        (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → actualDev2 vt ε δ ≤ actualPayoff2 vt ε) ∧
        actualRev vt ε < R_mu_unif K_tilde + η) := by
  obtain ⟨vt, hlo, hhi, hm_lt, hfp, hv2_u, _, hvalid, hupper⟩ := pooling_reversal_attains_infimum
  have hvt0 : 0 < vt := by linarith
  let P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  have hP_int : ∀ f : ℝ → ℝ, ∫ x, f x ∂P = ∫ x in (0 : ℝ)..1, f x := by
    intro f
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact MeasureTheory.integral_Icc_eq_integral_Ioc
  have hv1_u : IsUniform01 P v1 := ⟨measurable_id, Measure.map_id⟩
  have hK_pos : 0 < vt ^ 2 / 2 := by positivity
  have hK_lt : vt ^ 2 / 2 < 1 / 2 := by nlinarith
  have hm_lt' : (1 : ℝ) / 2 < ∫ x, max (v1 x) (v2 vt x) ∂P := by rw [hP_int]; exact hm_lt
  have hfp' : (∫ x, max (v1 x) (v2 vt x) ∂P) - 2 * (vt ^ 2 / 2) = R_mu_unif (vt ^ 2 / 2) := by
    rw [hP_int]; exact hfp
  have hmax_int : Integrable (fun x => max (v1 x) (v2 vt x)) P :=
    Integrable.of_bound (measurable_id.max hv2_u.1).aestronglyMeasurable 1
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by
        unfold v1 v2
        rw [Real.norm_eq_abs, abs_le]
        by_cases hle : x ≤ vt
        · simp only [hle, ite_true]
          constructor
          · linarith [hx.1, le_max_left x (vt - x)]
          · exact max_le hx.2 (by linarith [hhi, hx.1] : vt - x ≤ 1)
        · simp only [hle, ite_false, max_self]
          exact ⟨by linarith [hx.1], hx.2⟩)
  refine ⟨vt, hlo, hhi, hm_lt', ?_, ?_⟩
  · intro a₁ a₂ ha1m ha2m ha1n ha2n ha1i ha2i hrevi hu1i hu2i hvwi hob1 hob2
    have hle := theorem4_lower_bound_unif_n2 P (vt ^ 2 / 2) hK_pos hK_lt
      v1 (v2 vt) a₁ a₂ hv1_u hv2_u ha1m ha2m ha1n ha2n ha1i ha2i hrevi hu1i hu2i
      hmax_int hvwi hfp' hob1 hob2
    have hne := exact_attainment_impossible_n2 P (vt ^ 2 / 2) hK_pos hK_lt
      v1 (v2 vt) a₁ a₂ hv1_u hv2_u ha1m ha2m ha1n ha2n ha1i ha2i hrevi hu1i hu2i
      hmax_int hvwi hm_lt' hfp' hob1 hob2
    exact lt_of_le_of_ne hle (Ne.symm hne)
  · intro η hη
    obtain ⟨ε, hε0, hε_hi, hrev_lt⟩ := hupper η hη
    obtain ⟨_, _, _, hob1, hob2⟩ := hvalid ε hε0 hε_hi
    exact ⟨ε, hε0, hε_hi, hob1, hob2, hrev_lt⟩

end Zhang2026FPA

#print axioms Zhang2026FPA.R_mu_unif_eq_Rmu
#print axioms Zhang2026FPA.R_mu_unif_strict_dec_pos
#print axioms Zhang2026FPA.uniform_bottom_quantile_lb
#print axioms Zhang2026FPA.eq23_unif
#print axioms Zhang2026FPA.theorem4_lower_bound_unif_n2
#print axioms Zhang2026FPA.exact_attainment_impossible_n2
#print axioms Zhang2026FPA.v2_uniform_marginal
#print axioms Zhang2026FPA.v2_isUniform01
#print axioms Zhang2026FPA.actualRev_eq
#print axioms Zhang2026FPA.actualPayoff1_eq
#print axioms Zhang2026FPA.actualDev1_le_actualPayoff1
#print axioms Zhang2026FPA.actualPayoff2_eq_actualPayoff1
#print axioms Zhang2026FPA.actualDev2_le_actualPayoff2
#print axioms Zhang2026FPA.pooling_reversal_attains_infimum
#print axioms Zhang2026FPA.exact_attainment_impossible_witness_pooling
#print axioms Zhang2026FPA.pooling_reversal_exact_crg_infimum
