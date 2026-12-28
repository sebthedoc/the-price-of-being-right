import Mathlib

/-!
# Breon-Drish (2015), Online Appendix, footnote 5: clearing in every state, Bayes beliefs
# only on a set of prices of full probability

Lines from `namespace` to the heading `The new step` are copied unchanged from the published
`Main_v2.lean` (project entry 165): best demand is linear in the signal.
-/

open MeasureTheory Set Filter Topology Real

namespace BreonDrishAE

/-- Unnormalized Gaussian likelihood kernel `exp (-(s - v)² / (2 * σ²))`. -/
noncomputable def gaussKer (σ s v : ℝ) : ℝ :=
  Real.exp (-(s - v) ^ 2 / (2 * σ ^ 2))

/-- Reduced FOC integrand weight `exp (-θ * v - v² / (2 * σ²))`. -/
noncomputable def tiltWeight (σ θ v : ℝ) : ℝ :=
  Real.exp (-θ * v - v ^ 2 / (2 * σ ^ 2))

/-- Normalizing constant `m(s) = ∫ gaussKer σ s v dκ(v)`. -/
noncomputable def normConst (κ : Measure ℝ) (σ s : ℝ) : ℝ :=
  ∫ v, gaussKer σ s v ∂κ

/-- Reduced CARA first-order condition function
`Φ(θ) = ∫ (v - p) * exp (-θ * v - v² / (2 * σ²)) dκ(v)`. -/
noncomputable def focReduced (κ : Measure ℝ) (σ p θ : ℝ) : ℝ :=
  ∫ v, (v - p) * tiltWeight σ θ v ∂κ

lemma gaussKer_pos (σ s v : ℝ) : 0 < gaussKer σ s v :=
  Real.exp_pos _

lemma tiltWeight_pos (σ θ v : ℝ) : 0 < tiltWeight σ θ v :=
  Real.exp_pos _

lemma exp_mul_gaussKer_le {σ : ℝ} (hσ : 0 < σ) (s u v : ℝ) :
    Real.exp (u * v) * gaussKer σ s v ≤ Real.exp (u * s + u ^ 2 * σ ^ 2 / 2) := by
  unfold gaussKer
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hident :
      u * v + -(s - v) ^ 2 / (2 * σ ^ 2) =
        u * s + u ^ 2 * σ ^ 2 / 2 - (v - (s + u * σ ^ 2)) ^ 2 / (2 * σ ^ 2) := by
    field_simp [ne_of_gt hσ]
    ring
  rw [hident]
  have hnn : 0 ≤ (v - (s + u * σ ^ 2)) ^ 2 / (2 * σ ^ 2) := by positivity
  linarith

theorem integrable_exp_mul_gaussKer (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (s u : ℝ) :
    Integrable (fun v : ℝ => Real.exp (u * v) * gaussKer σ s v) κ := by
  refine Integrable.mono' (integrable_const (Real.exp (u * s + u ^ 2 * σ ^ 2 / 2))) ?_ ?_
  · exact (by unfold gaussKer; fun_prop :
      Continuous fun v : ℝ => Real.exp (u * v) * gaussKer σ s v).aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (le_of_lt (gaussKer_pos σ s v)))]
    exact exp_mul_gaussKer_le hσ s u v

theorem integrable_gaussKer (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    Integrable (fun v : ℝ => gaussKer σ s v) κ := by
  simpa using integrable_exp_mul_gaussKer κ hσ s 0

theorem normConst_pos (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    0 < normConst κ σ s := by
  unfold normConst
  exact integral_pos_iff_support_of_nonneg
    (fun v => le_of_lt (gaussKer_pos σ s v))
    (integrable_gaussKer κ hσ s) |>.mpr (by
      have hsupp : Function.support (fun v => gaussKer σ s v) = Set.univ := by
        ext v; simp [ne_of_gt (gaussKer_pos σ s v)]
      rw [hsupp, measure_univ]
      exact one_pos)

lemma tiltWeight_le {σ : ℝ} (hσ : 0 < σ) (θ v : ℝ) :
    tiltWeight σ θ v ≤ Real.exp (θ ^ 2 * σ ^ 2 / 2) := by
  unfold tiltWeight
  apply Real.exp_le_exp.mpr
  have hident : -θ * v - v ^ 2 / (2 * σ ^ 2) =
      θ ^ 2 * σ ^ 2 / 2 - (v + θ * σ ^ 2) ^ 2 / (2 * σ ^ 2) := by
    field_simp [ne_of_gt hσ]
    ring
  rw [hident]
  have hnn : 0 ≤ (v + θ * σ ^ 2) ^ 2 / (2 * σ ^ 2) := by positivity
  linarith

theorem integrable_sub_mul_tiltWeight (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (p θ : ℝ) :
    Integrable (fun v : ℝ => (v - p) * tiltWeight σ θ v) κ := by
  let C : ℝ := Real.exp (-p + (1 - θ) ^ 2 * σ ^ 2 / 2) + Real.exp (p + (-1 - θ) ^ 2 * σ ^ 2 / 2)
  refine Integrable.mono' (integrable_const C) ?_ ?_
  · exact (by unfold tiltWeight; fun_prop :
      Continuous fun v : ℝ => (v - p) * tiltWeight σ θ v).aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (tiltWeight_pos σ θ v)]
    have habs : |v - p| ≤ Real.exp (v - p) + Real.exp (-(v - p)) := by
      have h1 : v - p ≤ Real.exp (v - p) := by linarith [Real.add_one_le_exp (v - p)]
      have h2 : -(v - p) ≤ Real.exp (-(v - p)) := by linarith [Real.add_one_le_exp (-(v - p))]
      rcases le_or_gt 0 (v - p) with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_nonneg (-(v - p))]
      · rw [abs_of_neg h]; linarith [Real.exp_nonneg (v - p)]
    calc |v - p| * tiltWeight σ θ v
        ≤ (Real.exp (v - p) + Real.exp (-(v - p))) * tiltWeight σ θ v :=
          mul_le_mul_of_nonneg_right habs (le_of_lt (tiltWeight_pos σ θ v))
      _ = Real.exp (-p) * tiltWeight σ (θ - 1) v + Real.exp p * tiltWeight σ (θ + 1) v := by
          unfold tiltWeight
          rw [add_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2 <;> ring
      _ ≤ Real.exp (-p) * Real.exp ((θ - 1) ^ 2 * σ ^ 2 / 2) +
          Real.exp p * Real.exp ((θ + 1) ^ 2 * σ ^ 2 / 2) := by
          gcongr
          · exact tiltWeight_le hσ (θ - 1) v
          · exact tiltWeight_le hσ (θ + 1) v
      _ = C := by
          simp only [C, ← Real.exp_add]
          congr 2 <;> ring

lemma foc_integrand_eq {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (s p x v : ℝ) :
    (v - p) * Real.exp (-(x / τ) * (v - p)) * gaussKer σ s v =
      Real.exp (x * p / τ - s ^ 2 / (2 * σ ^ 2)) *
        ((v - p) * tiltWeight σ (x / τ - s / σ ^ 2) v) := by
  unfold gaussKer tiltWeight
  have h1 : (v - p) * Real.exp (-(x / τ) * (v - p)) * Real.exp (-(s - v) ^ 2 / (2 * σ ^ 2)) =
      (v - p) * Real.exp (-(x / τ) * (v - p) + -(s - v) ^ 2 / (2 * σ ^ 2)) := by
    rw [mul_assoc, ← Real.exp_add]
  have h2 : Real.exp (x * p / τ - s ^ 2 / (2 * σ ^ 2)) *
        ((v - p) * Real.exp (-(x / τ - s / σ ^ 2) * v - v ^ 2 / (2 * σ ^ 2))) =
      (v - p) * Real.exp ((x * p / τ - s ^ 2 / (2 * σ ^ 2)) +
        (-(x / τ - s / σ ^ 2) * v - v ^ 2 / (2 * σ ^ 2))) := by
    rw [← mul_assoc, mul_comm (Real.exp _) (v - p), mul_assoc, ← Real.exp_add]
  rw [h1, h2]
  congr 2
  field_simp [ne_of_gt hσ, ne_of_gt hτ]
  ring

theorem foc_iff_reduced (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (s p x : ℝ) :
    (∫ v, (v - p) * Real.exp (-(x / τ) * (v - p)) * (gaussKer σ s v / normConst κ σ s) ∂κ = 0) ↔
      focReduced κ σ p (x / τ - s / σ ^ 2) = 0 := by
  have hm : 0 < normConst κ σ s := normConst_pos κ hσ s
  have heq : (fun v : ℝ =>
      (v - p) * Real.exp (-(x / τ) * (v - p)) * (gaussKer σ s v / normConst κ σ s)) =
      fun v => (Real.exp (x * p / τ - s ^ 2 / (2 * σ ^ 2)) / normConst κ σ s) *
        ((v - p) * tiltWeight σ (x / τ - s / σ ^ 2) v) := by
    ext v
    have h := foc_integrand_eq hσ hτ s p x v
    calc (v - p) * Real.exp (-(x / τ) * (v - p)) * (gaussKer σ s v / normConst κ σ s)
        = ((v - p) * Real.exp (-(x / τ) * (v - p)) * gaussKer σ s v) / normConst κ σ s := by ring
      _ = (Real.exp (x * p / τ - s ^ 2 / (2 * σ ^ 2)) *
            ((v - p) * tiltWeight σ (x / τ - s / σ ^ 2) v)) / normConst κ σ s := by rw [h]
      _ = (Real.exp (x * p / τ - s ^ 2 / (2 * σ ^ 2)) / normConst κ σ s) *
            ((v - p) * tiltWeight σ (x / τ - s / σ ^ 2) v) := by ring
  rw [heq, integral_const_mul]
  have hc_ne : Real.exp (x * p / τ - s ^ 2 / (2 * σ ^ 2)) / normConst κ σ s ≠ 0 :=
    div_ne_zero (ne_of_gt (Real.exp_pos _)) (ne_of_gt hm)
  simp [focReduced, hc_ne]

/-- **Support-Bracketing Lemma:**
If `κ` is a probability measure not concentrated at `{p}` and `focReduced κ σ p θ = 0`
has a solution `θ ∈ ℝ`, then `κ` puts strictly positive mass both strictly below `p`
and strictly above `p`. -/
theorem focReduced_root_implies_both_sides_pos
    (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (p : ℝ) (hnd : κ {p}ᶜ ≠ 0)
    {θ : ℝ} (hroot : focReduced κ σ p θ = 0) :
    0 < κ (Iio p) ∧ 0 < κ (Ioi p) := by
  have hint := integrable_sub_mul_tiltWeight κ hσ p θ
  have hdecomp : ({p}ᶜ : Set ℝ) = Iio p ∪ Ioi p := by
    ext v; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  constructor
  · by_contra hle
    have hzero : κ (Iio p) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hge_ae : ∀ᵐ v ∂κ, p ≤ v := by
      rw [ae_iff]
      have : {a : ℝ | ¬ p ≤ a} = Iio p := by ext a; simp [not_le]
      rw [this]; exact hzero
    have hnn_ae : 0 ≤ᵐ[κ] fun v : ℝ => (v - p) * tiltWeight σ θ v := by
      filter_upwards [hge_ae] with v hv
      exact mul_nonneg (sub_nonneg.mpr hv) (tiltWeight_pos σ θ v).le
    have hIoi_pos : 0 < κ (Ioi p) := by
      have hne : κ (Iio p ∪ Ioi p) ≠ 0 := by rwa [← hdecomp]
      have hle_sum : κ (Iio p ∪ Ioi p) ≤ κ (Iio p) + κ (Ioi p) := measure_union_le _ _
      rw [hzero, zero_add] at hle_sum
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) hle_sum
    have hpos : 0 < ∫ v, (v - p) * tiltWeight σ θ v ∂κ := by
      have heq_abs : ∫ v, (v - p) * tiltWeight σ θ v ∂κ =
          ∫ v, max 0 ((v - p) * tiltWeight σ θ v) ∂κ := by
        apply integral_congr_ae
        filter_upwards [hnn_ae] with v hv
        exact (max_eq_right hv).symm
      rw [heq_abs]
      refine (integral_pos_iff_support_of_nonneg (fun v => le_max_left 0 _)
        ((integrable_const (0 : ℝ)).sup hint)).mpr ?_
      have hsub2 : Ioi p ⊆ Function.support (fun v => max 0 ((v - p) * tiltWeight σ θ v)) := by
        intro v hv
        simp only [mem_Ioi] at hv
        simp only [Function.mem_support, ne_eq]
        have hp' : 0 < (v - p) * tiltWeight σ θ v := mul_pos (sub_pos.mpr hv) (tiltWeight_pos σ θ v)
        linarith [le_max_right (0 : ℝ) ((v - p) * tiltWeight σ θ v)]
      exact lt_of_lt_of_le hIoi_pos (measure_mono hsub2)
    unfold focReduced at hroot
    linarith
  · by_contra hle
    have hzero : κ (Ioi p) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hle_ae : ∀ᵐ v ∂κ, v ≤ p := by
      rw [ae_iff]
      have : {a : ℝ | ¬ a ≤ p} = Ioi p := by ext a; simp [not_le]
      rw [this]; exact hzero
    have hnn_ae : 0 ≤ᵐ[κ] fun v : ℝ => -((v - p) * tiltWeight σ θ v) := by
      filter_upwards [hle_ae] with v hv
      have hnp : (v - p) * tiltWeight σ θ v ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (tiltWeight_pos σ θ v).le
      exact neg_nonneg.mpr hnp
    have hIio_pos : 0 < κ (Iio p) := by
      have hne : κ (Iio p ∪ Ioi p) ≠ 0 := by rwa [← hdecomp]
      have hle_sum : κ (Iio p ∪ Ioi p) ≤ κ (Iio p) + κ (Ioi p) := measure_union_le _ _
      rw [hzero, add_zero] at hle_sum
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) hle_sum
    have hpos : 0 < ∫ v, -((v - p) * tiltWeight σ θ v) ∂κ := by
      have heq_abs : ∫ v, -((v - p) * tiltWeight σ θ v) ∂κ =
          ∫ v, max 0 (-((v - p) * tiltWeight σ θ v)) ∂κ := by
        apply integral_congr_ae
        filter_upwards [hnn_ae] with v hv
        exact (max_eq_right hv).symm
      rw [heq_abs]
      refine (integral_pos_iff_support_of_nonneg (fun v => le_max_left 0 _)
        ((integrable_const (0 : ℝ)).sup hint.neg)).mpr ?_
      have hsub2 : Iio p ⊆ Function.support (fun v => max 0 (-((v - p) * tiltWeight σ θ v))) := by
        intro v hv
        simp only [mem_Iio] at hv
        simp only [Function.mem_support, ne_eq]
        have hp' : 0 < -((v - p) * tiltWeight σ θ v) := by
          have := mul_neg_of_neg_of_pos (sub_neg.mpr hv) (tiltWeight_pos σ θ v)
          linarith
        linarith [le_max_right (0 : ℝ) (-((v - p) * tiltWeight σ θ v))]
      exact lt_of_lt_of_le hIio_pos (measure_mono hsub2)
    rw [integral_neg] at hpos
    unfold focReduced at hroot
    linarith

theorem focReduced_lt_zero_of_root_lt (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (p : ℝ) (hnd : κ {p}ᶜ ≠ 0)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) (hroot : focReduced κ σ p θ₁ = 0) :
    focReduced κ σ p θ₂ < 0 := by
  let g : ℝ → ℝ := fun v =>
    (v - p) * (Real.exp (-(θ₂ - θ₁) * (v - p)) - 1) * tiltWeight σ θ₁ v
  have hg_nonpos : ∀ v : ℝ, g v ≤ 0 := by
    intro v
    have htw : 0 < tiltWeight σ θ₁ v := tiltWeight_pos σ θ₁ v
    have hprod : (v - p) * (Real.exp (-(θ₂ - θ₁) * (v - p)) - 1) ≤ 0 := by
      rcases lt_trichotomy v p with hlt | heq | hgt
      · have harg : 0 < -(θ₂ - θ₁) * (v - p) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have hexp : 0 < Real.exp (-(θ₂ - θ₁) * (v - p)) - 1 := by
          linarith [Real.one_lt_exp_iff.mpr harg]
        exact le_of_lt (mul_neg_of_neg_of_pos (by linarith) hexp)
      · simp [heq]
      · have harg : -(θ₂ - θ₁) * (v - p) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
        have hexp : Real.exp (-(θ₂ - θ₁) * (v - p)) - 1 < 0 := by
          linarith [Real.exp_lt_one_iff.mpr harg]
        exact le_of_lt (mul_neg_of_pos_of_neg (by linarith) hexp)
    exact mul_nonpos_of_nonpos_of_nonneg hprod (le_of_lt htw)
  have hg_neg_of_ne : ∀ v : ℝ, v ≠ p → g v < 0 := by
    intro v hne
    have htw : 0 < tiltWeight σ θ₁ v := tiltWeight_pos σ θ₁ v
    have hprod : (v - p) * (Real.exp (-(θ₂ - θ₁) * (v - p)) - 1) < 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have harg : 0 < -(θ₂ - θ₁) * (v - p) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have hexp : 0 < Real.exp (-(θ₂ - θ₁) * (v - p)) - 1 := by
          linarith [Real.one_lt_exp_iff.mpr harg]
        exact mul_neg_of_neg_of_pos (by linarith) hexp
      · have harg : -(θ₂ - θ₁) * (v - p) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
        have hexp : Real.exp (-(θ₂ - θ₁) * (v - p)) - 1 < 0 := by
          linarith [Real.exp_lt_one_iff.mpr harg]
        exact mul_neg_of_pos_of_neg (by linarith) hexp
    exact mul_neg_of_neg_of_pos hprod htw
  have hg_eq : ∀ v : ℝ, g v =
      Real.exp ((θ₂ - θ₁) * p) * ((v - p) * tiltWeight σ θ₂ v) -
        (v - p) * tiltWeight σ θ₁ v := by
    intro v
    dsimp [g]
    unfold tiltWeight
    have hexp_eq :
        Real.exp (-(θ₂ - θ₁) * (v - p)) * Real.exp (-θ₁ * v - v ^ 2 / (2 * σ ^ 2)) =
          Real.exp ((θ₂ - θ₁) * p) * Real.exp (-θ₂ * v - v ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc (v - p) * (Real.exp (-(θ₂ - θ₁) * (v - p)) - 1) * Real.exp (-θ₁ * v - v ^ 2 / (2 * σ ^ 2))
        = (v - p) * (Real.exp (-(θ₂ - θ₁) * (v - p)) * Real.exp (-θ₁ * v - v ^ 2 / (2 * σ ^ 2))) -
          (v - p) * Real.exp (-θ₁ * v - v ^ 2 / (2 * σ ^ 2)) := by ring
      _ = (v - p) * (Real.exp ((θ₂ - θ₁) * p) * Real.exp (-θ₂ * v - v ^ 2 / (2 * σ ^ 2))) -
          (v - p) * Real.exp (-θ₁ * v - v ^ 2 / (2 * σ ^ 2)) := by rw [hexp_eq]
      _ = Real.exp ((θ₂ - θ₁) * p) * ((v - p) * Real.exp (-θ₂ * v - v ^ 2 / (2 * σ ^ 2))) -
          (v - p) * Real.exp (-θ₁ * v - v ^ 2 / (2 * σ ^ 2)) := by ring
  have hint1 := integrable_sub_mul_tiltWeight κ hσ p θ₁
  have hint2 := integrable_sub_mul_tiltWeight κ hσ p θ₂
  have hg_int : Integrable g κ := by
    have : g = fun v => Real.exp ((θ₂ - θ₁) * p) * ((v - p) * tiltWeight σ θ₂ v) -
        (v - p) * tiltWeight σ θ₁ v := funext hg_eq
    rw [this]
    exact (hint2.const_mul _).sub hint1
  have hneg_int_pos : 0 < ∫ v, -g v ∂κ := by
    refine (integral_pos_iff_support_of_nonneg
      (fun v => show (0 : ℝ) ≤ -g v by linarith [hg_nonpos v]) hg_int.neg).mpr ?_
    have hsub : ({p}ᶜ : Set ℝ) ⊆ Function.support (fun v => -g v) := by
      intro v hv
      simp only [mem_compl_iff, mem_singleton_iff] at hv
      simp only [Function.mem_support, ne_eq]
      linarith [hg_neg_of_ne v hv]
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hnd) (measure_mono hsub)
  have hcalc : ∫ v, g v ∂κ = Real.exp ((θ₂ - θ₁) * p) * focReduced κ σ p θ₂ := by
    have : g = fun v => Real.exp ((θ₂ - θ₁) * p) * ((v - p) * tiltWeight σ θ₂ v) -
        (v - p) * tiltWeight σ θ₁ v := funext hg_eq
    rw [this, integral_sub (hint2.const_mul _) hint1, integral_const_mul]
    have hroot' : ∫ v, (v - p) * tiltWeight σ θ₁ v ∂κ = 0 := hroot
    simp [focReduced, hroot']
  have hg_lt : ∫ v, g v ∂κ < 0 := by rw [integral_neg] at hneg_int_pos; linarith
  rw [hcalc] at hg_lt
  exact (mul_neg_iff.mp hg_lt).resolve_right (fun h => absurd h.1 (not_lt_of_gt (Real.exp_pos _))) |>.2

theorem focReduced_unique_root (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ : ℝ} (hσ : 0 < σ) (p : ℝ) (hnd : κ {p}ᶜ ≠ 0)
    {θ₁ θ₂ : ℝ} (h1 : focReduced κ σ p θ₁ = 0) (h2 : focReduced κ σ p θ₂ = 0) :
    θ₁ = θ₂ := by
  rcases lt_trichotomy θ₁ θ₂ with hlt | heq | hgt
  · exact absurd h2 (ne_of_lt (focReduced_lt_zero_of_root_lt κ hσ p hnd hlt h1))
  · exact heq
  · exact absurd h1 (ne_of_lt (focReduced_lt_zero_of_root_lt κ hσ p hnd hgt h2))

theorem demand_linear_in_signal (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (p : ℝ) (hnd : κ {p}ᶜ ≠ 0)
    {s₁ x₁ s₂ x₂ : ℝ}
    (h1 : ∫ v, (v - p) * Real.exp (-(x₁ / τ) * (v - p)) * (gaussKer σ s₁ v / normConst κ σ s₁) ∂κ = 0)
    (h2 : ∫ v, (v - p) * Real.exp (-(x₂ / τ) * (v - p)) * (gaussKer σ s₂ v / normConst κ σ s₂) ∂κ = 0) :
    x₁ / τ - s₁ / σ ^ 2 = x₂ / τ - s₂ / σ ^ 2 := by
  rw [foc_iff_reduced κ hσ hτ] at h1 h2
  exact focReduced_unique_root κ hσ p hnd h1 h2

/-! ## The new step -/

/-- Equilibrium in which demand is known to be best only at prices in a set `G`.
`D p v` is total demand at price `p` when the value is `v`; it is arbitrary outside `G`.
The set `G` is only asked to meet every nonempty open interval of prices that lies in the
range of the price. -/
structure AEEquilibrium (V Z : Set ℝ) where
  σ : ℝ
  τ : ℝ
  hσ : 0 < σ
  hτ : 0 < τ
  P : ℝ × ℝ → ℝ
  hP_cont : ContinuousOn P (V ×ˢ Z)
  G : Set ℝ
  κ : ℝ → Measure ℝ
  hκ_prob : ∀ p ∈ G, IsProbabilityMeasure (κ p)
  hκ_nd : ∀ p ∈ G, κ p {p}ᶜ ≠ 0
  X : ℝ → ℝ → ℝ
  hX_foc : ∀ p ∈ G, ∀ s : ℝ,
    ∫ v, (v - p) * Real.exp (-(X s p / τ) * (v - p)) *
      (gaussKer σ s v / normConst (κ p) σ s) ∂(κ p) = 0
  D : ℝ → ℝ → ℝ
  hD : ∀ p ∈ G, ∀ v : ℝ, D p v = X v p
  hclear : ∀ v ∈ V, ∀ z ∈ Z, D (P (v, z)) v = z
  hG : ∀ c d : ℝ, c < d → Set.Ioo c d ⊆ P '' (V ×ˢ Z) → (Set.Ioo c d ∩ G).Nonempty

theorem demand_on_G {V Z : Set ℝ} (E : AEEquilibrium V Z) {p : ℝ} (hp : p ∈ E.G) (v : ℝ) :
    E.D p v = (E.τ / E.σ ^ 2) * v + E.X 0 p := by
  have : IsProbabilityMeasure (E.κ p) := E.hκ_prob p hp
  have h := demand_linear_in_signal (E.κ p) E.hσ E.hτ p (E.hκ_nd p hp)
    (E.hX_foc p hp v) (E.hX_foc p hp 0)
  rw [E.hD p hp v]
  have hτ : E.τ ≠ 0 := E.hτ.ne'
  have hσ : E.σ ≠ 0 := E.hσ.ne'
  field_simp at h ⊢
  linear_combination h

/-- The price depends on `a * v - z` only. -/
theorem price_depends_on_mix {V Z : Set ℝ} (hV : Convex ℝ V) (hZ : Convex ℝ Z)
    (hZo : IsOpen Z) (E : AEEquilibrium V Z)
    {v₁ z₁ v₂ z₂ : ℝ}
    (hv₁ : v₁ ∈ V) (hz₁ : z₁ ∈ Z) (hv₂ : v₂ ∈ V) (hz₂ : z₂ ∈ Z)
    (hL : (E.τ / E.σ ^ 2) * v₁ - z₁ = (E.τ / E.σ ^ 2) * v₂ - z₂) :
    E.P (v₁, z₁) = E.P (v₂, z₂) := by
  by_contra hne
  set a : ℝ := E.τ / E.σ ^ 2 with ha
  set l : ℝ := a * v₁ - z₁ with hl
  -- the segment between the two states
  set w : ℝ → ℝ := fun t => (1 - t) * v₁ + t * v₂ with hw
  set y : ℝ → ℝ := fun t => (1 - t) * z₁ + t * z₂ with hy
  have hwV : ∀ t ∈ Set.Icc (0:ℝ) 1, w t ∈ V := fun t ht =>
    hV hv₁ hv₂ (by linarith [ht.2]) ht.1 (by ring)
  have hyZ : ∀ t ∈ Set.Icc (0:ℝ) 1, y t ∈ Z := fun t ht =>
    hZ hz₁ hz₂ (by linarith [ht.2]) ht.1 (by ring)
  have hmix : ∀ t, a * w t - y t = l := by
    intro t
    simp only [hw, hy, hl]
    linear_combination (-t) * hL
  set f : ℝ → ℝ := fun t => E.P (w t, y t) with hf
  have hfc : ContinuousOn f (Set.Icc 0 1) := by
    refine E.hP_cont.comp (by fun_prop : Continuous fun t => (w t, y t)).continuousOn ?_
    exact fun t ht => ⟨hwV t ht, hyZ t ht⟩
  have hf0 : f 0 = E.P (v₁, z₁) := by simp [hf, hw, hy]
  have hf1 : f 1 = E.P (v₂, z₂) := by simp [hf, hw, hy]
  set c := min (f 0) (f 1) with hc
  set d := max (f 0) (f 1) with hd
  have hcd : c < d := by
    refine min_lt_max.2 ?_
    rw [hf0, hf1]; exact hne
  have hsur : Set.Ioo c d ⊆ f '' Set.Ioo 0 1 := by
    intro p hp
    have : p ∈ f '' Set.uIcc 0 1 := by
      apply intermediate_value_uIcc (by rwa [Set.uIcc_of_le zero_le_one])
      exact Set.Ioo_subset_Icc_self hp
    rw [Set.uIcc_of_le zero_le_one] at this
    obtain ⟨t, ht, rfl⟩ := this
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl
      exact absurd hp (by
        rintro ⟨h1, h2⟩
        rcases le_total (f 0) (f 1) with h | h
        · rw [hc, min_eq_left h] at h1; exact lt_irrefl _ h1
        · rw [hd, max_eq_left h] at h2; exact lt_irrefl _ h2)
    · rintro rfl
      exact absurd hp (by
        rintro ⟨h1, h2⟩
        rcases le_total (f 0) (f 1) with h | h
        · rw [hd, max_eq_right h] at h2; exact lt_irrefl _ h2
        · rw [hc, min_eq_right h] at h1; exact lt_irrefl _ h1)
  have hsub : Set.Ioo c d ⊆ E.P '' (V ×ˢ Z) := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := hsur hp
    have ht' := Set.Ioo_subset_Icc_self ht
    exact ⟨(w t, y t), ⟨hwV t ht', hyZ t ht'⟩, rfl⟩
  -- every state with a price in `G` clears with linear demand
  have hgood : ∀ v ∈ V, ∀ z ∈ Z, E.P (v, z) ∈ E.G →
      z = a * v + E.X 0 (E.P (v, z)) := by
    intro v hv z hz hG
    rw [ha, ← demand_on_G E hG v, E.hclear v hv z hz]
  have hΨ : ∀ p ∈ Set.Ioo c d ∩ E.G, E.X 0 p = -l := by
    rintro p ⟨hp, hpG⟩
    obtain ⟨t, ht, rfl⟩ := hsur hp
    have ht' := Set.Ioo_subset_Icc_self ht
    have h := hgood _ (hwV t ht') _ (hyZ t ht') hpG
    have h2 := hmix t
    change y t = a * w t + E.X 0 (f t) at h
    linarith
  obtain ⟨p, hp, hpG⟩ := E.hG c d hcd hsub
  obtain ⟨t, ht, htp⟩ := hsur hp
  have ht' := Set.Ioo_subset_Icc_self ht
  -- move the supply only
  set g : ℝ → ℝ := fun u => E.P (w t, u) with hg
  have hinj : Set.InjOn g Z := by
    intro u hu u' hu' h
    have h1 := E.hclear _ (hwV t ht') u hu
    have h2 := E.hclear _ (hwV t ht') u' hu'
    simp only [hg] at h
    rw [h] at h1
    exact h1.symm.trans h2
  have hgc : ContinuousOn g Z :=
    E.hP_cont.comp (by fun_prop : Continuous fun u : ℝ => (w t, u)).continuousOn
      (fun u hu => ⟨hwV t ht', hu⟩)
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hZo (y t) (hyZ t ht')
  set lo := y t - e / 2 with hlo
  set hi := y t + e / 2 with hhi
  have hIZ : Set.Icc lo hi ⊆ Z := by
    intro u hu
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> [linarith [hu.1]; linarith [hu.2]]
  have hyI : y t ∈ Set.Icc lo hi := ⟨by linarith, by linarith⟩
  have hloI : lo ∈ Set.Icc lo hi := ⟨le_rfl, by linarith⟩
  have hhiI : hi ∈ Set.Icc lo hi := ⟨by linarith, le_rfl⟩
  have hgt : g (y t) = p := htp
  have hne' : g hi ≠ p := by
    intro h
    have := hinj (hIZ hhiI) (hIZ hyI) (h.trans hgt.symm)
    linarith
  -- an interval of prices next to `p`, inside `(c, d)`
  obtain ⟨c', d', hcd', hI, hIg, hpI⟩ : ∃ c' d', c' < d' ∧ Set.Ioo c' d' ⊆ Set.Ioo c d ∧
      Set.Ioo c' d' ⊆ g '' Set.Icc lo hi ∧ p ∉ Set.Ioo c' d' := by
    have hiv : Set.uIcc p (g hi) ⊆ g '' Set.Icc lo hi := by
      rw [← hgt]
      refine (intermediate_value_uIcc (f := g) ?_).trans (Set.image_mono ?_)
      · exact hgc.mono ((Set.uIcc_subset_Icc hyI hhiI).trans hIZ)
      · exact Set.uIcc_subset_Icc hyI hhiI
    rcases lt_or_gt_of_ne hne' with h | h
    · refine ⟨max c (g hi), p, max_lt hp.1 h, ?_, ?_, fun hh => lt_irrefl _ hh.2⟩
      · exact Set.Ioo_subset_Ioo (le_max_left _ _) hp.2.le
      · intro q hq
        apply hiv
        rw [Set.uIcc_of_ge h.le]
        exact ⟨(le_max_right _ _).trans hq.1.le, hq.2.le⟩
    · refine ⟨p, min d (g hi), lt_min hp.2 h, ?_, ?_, fun hh => lt_irrefl _ hh.1⟩
      · exact Set.Ioo_subset_Ioo hp.1.le (min_le_left _ _)
      · intro q hq
        apply hiv
        rw [Set.uIcc_of_le h.le]
        exact ⟨hq.1.le, hq.2.le.trans (min_le_right _ _)⟩
  obtain ⟨q, hq, hqG⟩ := E.hG c' d' hcd' (hI.trans hsub)
  obtain ⟨u, hu, huq⟩ := hIg hq
  have hsupply := hgood _ (hwV t ht') u (hIZ hu) (by change g u ∈ E.G; rw [huq]; exact hqG)
  change u = a * w t + E.X 0 (g u) at hsupply
  rw [huq, hΨ q ⟨hI hq, hqG⟩] at hsupply
  have huy : u = y t := by linarith [hmix t]
  rw [huy, hgt] at huq
  exact hpI (huq ▸ hq)

/-- The condition on `G` follows if the price lies in `G` in almost every state. -/
theorem meets_of_ae {V Z : Set ℝ} (hV : IsOpen V) (hZ : IsOpen Z) (P : ℝ × ℝ → ℝ)
    (hP : ContinuousOn P (V ×ˢ Z)) (G : Set ℝ)
    (hae : ∀ᵐ x ∂(volume.restrict (V ×ˢ Z)), P x ∈ G) :
    ∀ c d : ℝ, c < d → Set.Ioo c d ⊆ P '' (V ×ˢ Z) → (Set.Ioo c d ∩ G).Nonempty := by
  intro c d hcd hsub
  set U := (V ×ˢ Z) ∩ P ⁻¹' Set.Ioo c d with hU
  have hUo : IsOpen U := hP.isOpen_inter_preimage (hV.prod hZ) isOpen_Ioo
  have hUne : U.Nonempty := by
    obtain ⟨p, hp⟩ := Set.nonempty_Ioo.2 hcd
    obtain ⟨x, hx, rfl⟩ := hsub hp
    exact ⟨x, hx, hp⟩
  have hpos : volume U ≠ 0 := (hUo.measure_pos volume hUne).ne'
  by_contra hempty
  apply hpos
  rw [ae_restrict_iff' (hV.prod hZ).measurableSet] at hae
  refine measure_mono_null ?_ (ae_iff.1 hae)
  intro x hx h
  exact hempty ⟨P x, hx.2, h hx.1⟩

end BreonDrishAE

#print axioms BreonDrishAE.price_depends_on_mix
#print axioms BreonDrishAE.meets_of_ae
