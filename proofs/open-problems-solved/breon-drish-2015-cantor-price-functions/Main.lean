import Mathlib

/-!
# Entry 165: Breon-Drish's conjecture, both directions

Breon-Drish, Online Appendix to Review of Economic Studies 82(3), Proposition 2.2 and footnote 5:
is every continuous equilibrium price of the generalized linear form `P = g (a v - z)`?

The two results (at the end of their parts of this file):

* `BreonDrish165.breonDrish_true_of_clearing_everywhere`: yes, if markets clear in every state.
* `BreonDrish165.breonDrish_false_of_clearing_ae`: no, if they clear only with probability one
  (normal model, all parameters 1; for every `δ > 0` a price within `δ` of the value).

The model is in the definitions `noise`, `sigPriceLaw`, `belief` (Bayes: `condDistrib`),
`expUtil`, `OptimalDemand` and `ClearsAt` under "The model". No hypothesis is taken from the article
beyond what the two theorem statements list.
-/


open MeasureTheory ProbabilityTheory Set Filter Topology Real

set_option maxHeartbeats 400000
namespace BreonDrish165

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


/-! ## The model -/

/-- The signal error `e ~ N(0, σ²)`. -/
noncomputable def noise (σ : ℝ) : Measure ℝ := gaussianReal 0 (Real.toNNReal (σ ^ 2))

instance (σ : ℝ) : IsProbabilityMeasure (noise σ) := by unfold noise; infer_instance

/-- Joint law of (signal, price): `(v, z) ~ μ`, `e ~ N(0, σ²)` independent, `s = v + e`. -/
noncomputable def sigPriceLaw (μ : Measure (ℝ × ℝ)) (P : ℝ × ℝ → ℝ) (σ : ℝ) : Measure (ℝ × ℝ) :=
  (μ.prod (noise σ)).map fun ω => (ω.1.1 + ω.2, P ω.1)

/-- Bayes: the conditional law of the value `v` given `(signal, price)`. -/
noncomputable def belief (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (P : ℝ × ℝ → ℝ) (σ : ℝ) :
    Kernel (ℝ × ℝ) ℝ :=
  condDistrib (fun ω : (ℝ × ℝ) × ℝ => ω.1.1) (fun ω => (ω.1.1 + ω.2, P ω.1)) (μ.prod (noise σ))

/-- CARA expected utility of holding `y` at price `p`, value distributed as `κ`. -/
noncomputable def expUtil (κ : Measure ℝ) (τ p y : ℝ) : ℝ :=
  ∫ v, -Real.exp (-(y / τ) * (v - p)) ∂κ

/-- `X s p` maximises expected utility for almost every `(s, p)` under the law of (signal, price). -/
def OptimalDemand (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (P : ℝ × ℝ → ℝ) (σ τ : ℝ)
    (X : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ sp ∂(sigPriceLaw μ P σ),
    IsMaxOn (fun y => expUtil (belief μ P σ sp) τ sp.2 y) Set.univ (X sp.1 sp.2)

/-- The market clears in the state `x = (v, z)`: total demand of the traders (exact law of large
numbers: trader `i`'s demand averaged over its own signal error) is defined and equals `z`. -/
def ClearsAt {I : Type*} [MeasurableSpace I] (lam : Measure I) (σ : I → ℝ)
    (X : I → ℝ → ℝ → ℝ) (P : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Prop :=
  Integrable (fun i => ∫ e, X i (x.1 + e) (P x) ∂(noise (σ i))) lam ∧
    ∫ i, ∫ e, X i (x.1 + e) (P x) ∂(noise (σ i)) ∂lam = x.2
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


/-! ## Claim (A): clearing in every state -/

@[fun_prop] lemma measurable_gk {α : Type*} [MeasurableSpace α] (σ : ℝ) {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => gaussKer σ (f x) (g x) := by
  unfold gaussKer
  exact Real.measurable_exp.comp (by fun_prop)

/-- Density of `N(0, σ²)` against the kernel used in the first order condition. -/
noncomputable def gaussC (σ : ℝ) : ℝ := (Real.sqrt (2 * π * (σ ^ 2)))⁻¹

lemma gaussC_pos {σ : ℝ} (hσ : 0 < σ) : 0 < gaussC σ := by
  unfold gaussC; have := pi_pos; positivity

lemma noise_eq {σ : ℝ} (hσ : 0 < σ) :
    noise σ = volume.withDensity fun e => ENNReal.ofReal (gaussC σ * gaussKer σ e 0) := by
  have h : Real.toNNReal (σ ^ 2) ≠ 0 :=
    (Real.toNNReal_pos.2 (pow_pos hσ 2)).ne'
  rw [noise, gaussianReal_of_var_ne_zero 0 h]
  congr 1; funext e
  simp [gaussianPDF, gaussianPDFReal, gaussC, gaussKer, Real.coe_toNNReal _ (sq_nonneg σ)]

lemma measurable_gaussKer3 (σ : ℝ) : Measurable fun q : ℝ × ℝ => gaussKer σ q.1 q.2 := by
  unfold gaussKer; fun_prop

/-- Substituting the signal `s = v + e` for the error `e`. -/
lemma lintegral_noise_shift {σ : ℝ} (hσ : 0 < σ) (v : ℝ) (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ e, f (v + e) ∂(noise σ) =
      ∫⁻ s, ENNReal.ofReal (gaussC σ * gaussKer σ s v) * f s := by
  have hk : Measurable fun e : ℝ => ENNReal.ofReal (gaussC σ * gaussKer σ e 0) := by
    fun_prop
  rw [noise_eq hσ, lintegral_withDensity_eq_lintegral_mul _ hk (by fun_prop),
    ← lintegral_add_left_eq_self (fun s => ENNReal.ofReal (gaussC σ * gaussKer σ s v) * f s) v]
  congr 1; funext e
  have : gaussKer σ (v + e) v = gaussKer σ e 0 := by
    unfold gaussKer; congr 1; ring
  simp [this]

section Belief
variable (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (P : ℝ × ℝ → ℝ)

/-- Law of the price. -/
noncomputable def priceLaw : Measure ℝ := μ.map P

/-- Conditional law of `v` given the price alone. -/
noncomputable def kappa : Kernel ℝ ℝ := condDistrib Prod.fst P μ

instance : IsMarkovKernel (kappa μ P) := by unfold kappa; infer_instance

noncomputable def tiltDens (σ : ℝ) (sp : ℝ × ℝ) (v : ℝ) : ℝ :=
  gaussKer σ sp.1 v / normConst (kappa μ P sp.2) σ sp.1

lemma measurable_normConst (σ : ℝ) :
    Measurable fun sp : ℝ × ℝ => normConst (kappa μ P sp.2) σ sp.1 := by
  have : StronglyMeasurable fun sp : ℝ × ℝ =>
      ∫ v, gaussKer σ sp.1 v ∂((kappa μ P).comap (Prod.snd : ℝ × ℝ → ℝ) (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)) sp) := by
    apply StronglyMeasurable.integral_kernel_prod_right
    exact (measurable_gk σ (by fun_prop) (by fun_prop) :
      Measurable fun q : (ℝ × ℝ) × ℝ => gaussKer σ q.1.1 q.2).stronglyMeasurable
  exact this.measurable

lemma measurable_tiltDens (σ : ℝ) :
    Measurable (Function.uncurry fun sp v => ENNReal.ofReal (tiltDens μ P σ sp v)) := by
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.div
  · exact measurable_gk σ (by fun_prop) (by fun_prop)
  · exact (measurable_normConst μ P σ).comp measurable_fst

/-- The candidate for the law of `v` given `(s, p)`: `κ_p` tilted by the signal likelihood. -/
noncomputable def tilted (σ : ℝ) : Kernel (ℝ × ℝ) ℝ :=
  ((kappa μ P).comap (Prod.snd : ℝ × ℝ → ℝ) (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))).withDensity
    fun sp v => ENNReal.ofReal (tiltDens μ P σ sp v)

lemma tilted_apply (σ : ℝ) (sp : ℝ × ℝ) :
    tilted μ P σ sp =
      (kappa μ P sp.2).withDensity fun v => ENNReal.ofReal (tiltDens μ P σ sp v) := by
  rw [tilted, Kernel.withDensity_apply _ (measurable_tiltDens μ P σ), Kernel.comap_apply]

lemma tilted_prob {σ : ℝ} (hσ : 0 < σ) (sp : ℝ × ℝ) : IsProbabilityMeasure (tilted μ P σ sp) := by
  constructor
  have hZ := normConst_pos (kappa μ P sp.2) hσ sp.1
  rw [tilted_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · unfold tiltDens
    rw [integral_div]
    change ENNReal.ofReal (normConst (kappa μ P sp.2) σ sp.1 / _) = 1
    rw [div_self hZ.ne', ENNReal.ofReal_one]
  · exact (integrable_gaussKer _ hσ sp.1).div_const _
  · exact ae_of_all _ fun v => div_nonneg (gaussKer_pos _ _ _).le hZ.le

/-- Density of the law of `(s, p)` against `ds × law(P)(dp)`. -/
noncomputable def sigDens (σ : ℝ) (sp : ℝ × ℝ) : ENNReal :=
  ENNReal.ofReal (gaussC σ * normConst (kappa μ P sp.2) σ sp.1)

lemma measurable_sigDens (σ : ℝ) : Measurable (sigDens μ P σ) :=
  ENNReal.measurable_ofReal.comp ((measurable_normConst μ P σ).const_mul _)

variable {P}

lemma lintegral_triple (hP : Measurable P) {σ : ℝ} (hσ : 0 < σ)
    (F : (ℝ × ℝ) × ℝ → ENNReal) (hF : Measurable F) :
    ∫⁻ ω, F ((ω.1.1 + ω.2, P ω.1), ω.1.1) ∂(μ.prod (noise σ)) =
      ∫⁻ p, ∫⁻ s, ∫⁻ v, ENNReal.ofReal (gaussC σ * gaussKer σ s v) * F ((s, p), v)
        ∂(kappa μ P p) ∂volume ∂(priceLaw μ P) := by
  have : IsProbabilityMeasure (priceLaw μ P) := (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 inferInstance
  have hmeas : Measurable fun ω : (ℝ × ℝ) × ℝ => F ((ω.1.1 + ω.2, P ω.1), ω.1.1) :=
    hF.comp (by fun_prop)
  have hG : Measurable fun q : ℝ × ℝ => ∫⁻ s, ENNReal.ofReal (gaussC σ * gaussKer σ s q.2) *
      F ((s, q.1), q.2) := by
    apply Measurable.lintegral_prod_right'
      (f := fun r : (ℝ × ℝ) × ℝ => ENNReal.ofReal (gaussC σ * gaussKer σ r.2 r.1.2) *
        F ((r.2, r.1.1), r.1.2))
    refine (ENNReal.measurable_ofReal.comp ?_).mul (hF.comp (by fun_prop))
    fun_prop
  rw [lintegral_prod _ hmeas.aemeasurable]
  have h1 : ∀ x : ℝ × ℝ, ∫⁻ e, F ((x.1 + e, P x), x.1) ∂(noise σ) =
      ∫⁻ s, ENNReal.ofReal (gaussC σ * gaussKer σ s x.1) * F ((s, P x), x.1) := by
    intro x
    exact lintegral_noise_shift hσ x.1 (fun s => F ((s, P x), x.1)) (hF.comp (by fun_prop))
  simp only [h1]
  have h2 : μ.map (fun x => (P x, x.1)) = priceLaw μ P ⊗ₘ kappa μ P := by
    rw [priceLaw, kappa]
    exact (compProd_map_condDistrib hP.aemeasurable measurable_fst.aemeasurable).symm
  rw [← lintegral_map (f := fun q : ℝ × ℝ => ∫⁻ s, ENNReal.ofReal (gaussC σ * gaussKer σ s q.2) *
      F ((s, q.1), q.2)) (g := fun x : ℝ × ℝ => (P x, x.1)) hG (by fun_prop), h2,
    Measure.lintegral_compProd hG]
  refine lintegral_congr fun p => ?_
  apply lintegral_lintegral_swap
  refine (Measurable.mul (ENNReal.measurable_ofReal.comp ?_) (hF.comp (by fun_prop))).aemeasurable
  fun_prop

/-- Law of `(s, p)` has density `sigDens` against `ds × law(P)`, and `v | (s, p)` is `tilted`. -/
lemma triple_eq (hP : Measurable P) {σ : ℝ} (hσ : 0 < σ) :
    sigPriceLaw μ P σ = (volume.prod (priceLaw μ P)).withDensity (sigDens μ P σ) ∧
    (μ.prod (noise σ)).map (fun ω => ((ω.1.1 + ω.2, P ω.1), ω.1.1)) =
      sigPriceLaw μ P σ ⊗ₘ tilted μ P σ := by
  have : IsProbabilityMeasure (priceLaw μ P) := (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 inferInstance
  have : IsMarkovKernel (tilted μ P σ) := ⟨tilted_prob μ P hσ⟩
  have key : ∀ F : (ℝ × ℝ) × ℝ → ENNReal, Measurable F →
      ∫⁻ ω, F ((ω.1.1 + ω.2, P ω.1), ω.1.1) ∂(μ.prod (noise σ)) =
      ∫⁻ sp, ∫⁻ v, F (sp, v) ∂(tilted μ P σ sp)
        ∂((volume.prod (priceLaw μ P)).withDensity (sigDens μ P σ)) := by
    intro F hF
    have hin : Measurable fun sp => ∫⁻ v, F (sp, v) ∂(tilted μ P σ sp) :=
      Measurable.lintegral_kernel_prod_right' hF
    rw [lintegral_triple μ hP hσ F hF,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_sigDens μ P σ) hin,
      lintegral_prod_symm _ ((measurable_sigDens μ P σ).mul hin).aemeasurable]
    refine lintegral_congr fun p => lintegral_congr fun s => ?_
    have hZ := normConst_pos (kappa μ P p) hσ s
    have hm : Measurable fun v => ENNReal.ofReal (tiltDens μ P σ (s, p) v) :=
      (measurable_tiltDens μ P σ).of_uncurry_left
    have hFv : Measurable fun v : ℝ => F ((s, p), v) :=
      hF.comp (measurable_const.prodMk measurable_id : Measurable fun v : ℝ => ((s, p), v))
    have hprod : Measurable fun v => ENNReal.ofReal (tiltDens μ P σ (s, p) v) * F ((s, p), v) :=
      hm.mul hFv
    simp only [Pi.mul_apply]
    rw [tilted_apply, lintegral_withDensity_eq_lintegral_mul _ hm hFv]
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ hprod]
    refine lintegral_congr fun v => ?_
    simp only [sigDens]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (gaussC_pos hσ).le hZ.le)]
    congr 2
    unfold tiltDens
    field_simp
  have hsp : sigPriceLaw μ P σ = (volume.prod (priceLaw μ P)).withDensity (sigDens μ P σ) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [sigPriceLaw, lintegral_map hf (by fun_prop), key (fun q => f q.1) (hf.comp measurable_fst)]
    refine lintegral_congr fun sp => ?_
    have := tilted_prob μ P hσ sp
    simp
  have : IsProbabilityMeasure (sigPriceLaw μ P σ) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine ⟨hsp, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF (by fun_prop), Measure.lintegral_compProd hF, hsp, key F hF]

lemma belief_ae (hP : Measurable P) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ sp ∂(sigPriceLaw μ P σ), belief μ P σ sp = tilted μ P σ sp := by
  have : IsMarkovKernel (tilted μ P σ) := ⟨tilted_prob μ P hσ⟩
  refine condDistrib_ae_eq_of_measure_eq_compProd
    (X := fun ω : (ℝ × ℝ) × ℝ => (ω.1.1 + ω.2, P ω.1)) (by fun_prop) (by fun_prop) ?_
  exact (triple_eq μ hP hσ).2

end Belief

/-- A maximiser of expected utility under the tilted belief solves the first order condition. -/
lemma foc_of_isMax (κ : Measure ℝ) [IsProbabilityMeasure κ] {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (s p x : ℝ)
    (hmax : IsMaxOn (fun y => expUtil
      (κ.withDensity fun v => ENNReal.ofReal (gaussKer σ s v / normConst κ σ s)) τ p y) Set.univ x) :
    ∫ v, (v - p) * Real.exp (-(x / τ) * (v - p)) * (gaussKer σ s v / normConst κ σ s) ∂κ = 0 := by
  set w : ℝ → ℝ := fun v => gaussKer σ s v / normConst κ σ s with hw
  have hZ := normConst_pos κ hσ s
  have hw0 : ∀ v, 0 ≤ w v := fun v => div_nonneg (gaussKer_pos _ _ _).le hZ.le
  have hwm : Measurable w := by unfold w; fun_prop
  have hint : ∀ c : ℝ, Integrable (fun v => Real.exp (c * (v - p)) * w v) κ := by
    intro c
    have := (integrable_exp_mul_gaussKer κ hσ s c).const_mul (Real.exp (-c * p) / normConst κ σ s)
    refine this.congr (ae_of_all _ fun v => ?_)
    have : Real.exp (c * (v - p)) = Real.exp (-c * p) * Real.exp (c * v) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hw, this]; ring
  have hF : (fun y => expUtil (κ.withDensity fun v => ENNReal.ofReal (w v)) τ p y) =
      fun y => ∫ v, -(Real.exp (-(y / τ) * (v - p)) * w v) ∂κ := by
    funext y
    unfold expUtil
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop : Measurable fun v => ENNReal.ofReal (w v))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext v
    simp only [ENNReal.toReal_ofReal (hw0 v), smul_eq_mul]; ring
  change IsMaxOn (fun y => expUtil (κ.withDensity fun v => ENNReal.ofReal (w v)) τ p y)
    Set.univ x at hmax
  rw [hF] at hmax
  set a := -((x - 1) / τ) with ha
  set b := -((x + 1) / τ) with hb
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := κ)
    (F := fun y v => -(Real.exp (-(y / τ) * (v - p)) * w v))
    (F' := fun y v => τ⁻¹ * ((v - p) * Real.exp (-(y / τ) * (v - p)) * w v))
    (x₀ := x) (s := Metric.ball x 1)
    (bound := fun v => τ⁻¹ * (Real.exp ((a + 1) * (v - p)) * w v +
      Real.exp ((a - 1) * (v - p)) * w v + Real.exp ((b + 1) * (v - p)) * w v +
      Real.exp ((b - 1) * (v - p)) * w v))
    (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (by fun_prop : Measurable _).aestronglyMeasurable)
    ((hint (-(x / τ))).neg.congr (ae_of_all _ fun v => by simp))
    (by fun_prop : Measurable _).aestronglyMeasurable
    (ae_of_all _ fun v y hy => ?_)
    (((((hint _).add (hint _)).add (hint _)).add (hint _)).const_mul _)
    (ae_of_all _ fun v y _ => ?_)).2
  · have h0 := (hmax.isLocalMax Filter.univ_mem).hasDerivAt_eq_zero hd
    rw [integral_const_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hτ.ne')
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hτ), abs_mul, abs_mul,
      abs_of_nonneg (hw0 v), abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hτ).le
    set t := v - p with ht
    have habs : |t| ≤ Real.exp t + Real.exp (-t) := by
      have h1 := Real.add_one_le_exp t
      have h2 := Real.add_one_le_exp (-t)
      have := Real.exp_pos t; have := Real.exp_pos (-t)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hconv : Real.exp (-(y / τ) * t) ≤ Real.exp (a * t) + Real.exp (b * t) := by
      have hb' : b * t ≤ -(y / τ) * t ∧ -(y / τ) * t ≤ a * t ∨
          a * t ≤ -(y / τ) * t ∧ -(y / τ) * t ≤ b * t := by
        have h1 : b ≤ -(y / τ) := by
          rw [hb, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right (by linarith) hτ.le
        have h2 : -(y / τ) ≤ a := by
          rw [ha, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right (by linarith) hτ.le
        rcases le_total 0 t with h | h
        · exact Or.inl ⟨mul_le_mul_of_nonneg_right h1 h, mul_le_mul_of_nonneg_right h2 h⟩
        · exact Or.inr ⟨mul_le_mul_of_nonpos_right h2 h, mul_le_mul_of_nonpos_right h1 h⟩
      have := Real.exp_pos (a * t); have := Real.exp_pos (b * t)
      rcases hb' with ⟨_, h⟩ | ⟨_, h⟩
      · have := Real.exp_le_exp.2 h; linarith
      · have := Real.exp_le_exp.2 h; linarith
    calc |t| * Real.exp (-(y / τ) * t) * w v
        ≤ (Real.exp t + Real.exp (-t)) * (Real.exp (a * t) + Real.exp (b * t)) * w v := by
          refine mul_le_mul_of_nonneg_right ?_ (hw0 v)
          exact mul_le_mul habs hconv (Real.exp_pos _).le (by positivity)
      _ = _ := by
          have e1 : ∀ c d : ℝ, Real.exp ((c + d) * t) = Real.exp (c * t) * Real.exp (d * t) := by
            intro c d; rw [← Real.exp_add]; congr 1; ring
          have e2 : ∀ c : ℝ, Real.exp ((c - 1) * t) = Real.exp (c * t) * Real.exp (-t) := by
            intro c; rw [← Real.exp_add]; congr 1; ring
          rw [e1, e1, e2, e2, one_mul]; ring
  · have h1 : HasDerivAt (fun y => -(y / τ) * (v - p)) (-(1 / τ) * (v - p)) y :=
      (((hasDerivAt_id y).div_const τ).neg).mul_const _
    have h2 := ((h1.exp).mul_const (w v)).neg
    refine h2.congr_deriv ?_
    ring

/-- The price is a function of the mix: the core step, for any demand system that is linear
(`z = a v - c p`) at the prices in a set `G` met by every price interval. -/
theorem price_mix_core {V Z : Set ℝ} (hV : Convex ℝ V) (hZ : Convex ℝ Z) (hZo : IsOpen Z)
    (P : ℝ × ℝ → ℝ) (hPc : ContinuousOn P (V ×ˢ Z)) (a : ℝ) (G : Set ℝ) (c₀ : ℝ → ℝ)
    (hinj : ∀ v ∈ V, Set.InjOn (fun z => P (v, z)) Z)
    (hgood : ∀ v ∈ V, ∀ z ∈ Z, P (v, z) ∈ G → z = a * v + c₀ (P (v, z)))
    (hG : ∀ c d : ℝ, c < d → Set.Ioo c d ⊆ P '' (V ×ˢ Z) → (Set.Ioo c d ∩ G).Nonempty)
    {v₁ z₁ v₂ z₂ : ℝ}
    (hv₁ : v₁ ∈ V) (hz₁ : z₁ ∈ Z) (hv₂ : v₂ ∈ V) (hz₂ : z₂ ∈ Z)
    (hL : a * v₁ - z₁ = a * v₂ - z₂) :
    P (v₁, z₁) = P (v₂, z₂) := by
  by_contra hne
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
  set f : ℝ → ℝ := fun t => P (w t, y t) with hf
  have hfc : ContinuousOn f (Set.Icc 0 1) := by
    refine hPc.comp (by fun_prop : Continuous fun t => (w t, y t)).continuousOn ?_
    exact fun t ht => ⟨hwV t ht, hyZ t ht⟩
  have hf0 : f 0 = P (v₁, z₁) := by simp [hf, hw, hy]
  have hf1 : f 1 = P (v₂, z₂) := by simp [hf, hw, hy]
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
  have hsub : Set.Ioo c d ⊆ P '' (V ×ˢ Z) := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := hsur hp
    have ht' := Set.Ioo_subset_Icc_self ht
    exact ⟨(w t, y t), ⟨hwV t ht', hyZ t ht'⟩, rfl⟩
  have hΨ : ∀ p ∈ Set.Ioo c d ∩ G, c₀ p = -l := by
    rintro p ⟨hp, hpG⟩
    obtain ⟨t, ht, rfl⟩ := hsur hp
    have ht' := Set.Ioo_subset_Icc_self ht
    have h := hgood _ (hwV t ht') _ (hyZ t ht') hpG
    have h2 := hmix t
    change y t = a * w t + c₀ (f t) at h
    linarith
  obtain ⟨p, hp, hpG⟩ := hG c d hcd hsub
  obtain ⟨t, ht, htp⟩ := hsur hp
  have ht' := Set.Ioo_subset_Icc_self ht
  -- move the supply only
  set g : ℝ → ℝ := fun u => P (w t, u) with hg
  have hinj : Set.InjOn g Z := hinj _ (hwV t ht')
  have hgc : ContinuousOn g Z :=
    hPc.comp (by fun_prop : Continuous fun u : ℝ => (w t, u)).continuousOn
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
  obtain ⟨q, hq, hqG⟩ := hG c' d' hcd' (hI.trans hsub)
  obtain ⟨u, hu, huq⟩ := hIg hq
  have hsupply := hgood _ (hwV t ht') u (hIZ hu) (by change g u ∈ G; rw [huq]; exact hqG)
  change u = a * w t + c₀ (g u) at hsupply
  rw [huq, hΨ q ⟨hI hq, hqG⟩] at hsupply
  have huy : u = y t := by linarith [hmix t]
  rw [huy, hgt] at huq
  exact hpI (huq ▸ hq)

/-- A continuous function on an interval that is locally one-to-one is strictly monotone. -/
lemma injOn_of_locally {D : Set ℝ} (hD : Convex ℝ D) (g : ℝ → ℝ) (hg : ContinuousOn g D)
    (hloc : ∀ l ∈ D, ∃ ε > 0, Set.InjOn g (Set.Ioo (l - ε) (l + ε)) ∧
      Set.Ioo (l - ε) (l + ε) ⊆ D) : Set.InjOn g D := by
  have key : ∀ x ∈ D, ∀ y ∈ D, x < y → g x ≠ g y := by
    intro x hx y hy hxy h
    have hsub : Set.Icc x y ⊆ D := hD.ordConnected.out hx hy
    have hc := hg.mono hsub
    have noext : ∀ m ∈ Set.Ioo x y, ¬ IsLocalMax g m ∧ ¬ IsLocalMin g m := by
      intro m hm
      obtain ⟨ε, hε, hinj, hεD⟩ := hloc m (hsub (Set.Ioo_subset_Icc_self hm))
      have hmono : StrictMonoOn g (Set.Ioo (m - ε) (m + ε)) ∨
          StrictAntiOn g (Set.Ioo (m - ε) (m + ε)) := by
        have := ContinuousOn.strictMonoOn_of_injOn_Ioo (f := g) (a := m - ε) (b := m + ε)
          (by linarith) (hg.mono hεD) hinj
        exact this
      have hmem : Set.Ioo (m - ε) (m + ε) ∈ 𝓝 m := Ioo_mem_nhds (by linarith) (by linarith)
      have hm0 : m ∈ Set.Ioo (m - ε) (m + ε) := ⟨by linarith, by linarith⟩
      have h1 : m - ε / 2 ∈ Set.Ioo (m - ε) (m + ε) := ⟨by linarith, by linarith⟩
      have h2 : m + ε / 2 ∈ Set.Ioo (m - ε) (m + ε) := ⟨by linarith, by linarith⟩
      constructor
      · intro hmax
        have hev : ∀ᶠ t in 𝓝 m, g t ≤ g m ∧ t ∈ Set.Ioo (m - ε) (m + ε) :=
          hmax.and (Filter.eventually_mem_set.2 hmem)
        obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hev
        have hl := hb (y := m - δ / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        have hr := hb (y := m + δ / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        rcases hmono with hM | hM
        · exact absurd (hM hm0 hr.2 (by linarith)) (not_lt.2 hr.1)
        · exact absurd (hM hl.2 hm0 (by linarith)) (not_lt.2 hl.1)
      · intro hmin
        have hev : ∀ᶠ t in 𝓝 m, g m ≤ g t ∧ t ∈ Set.Ioo (m - ε) (m + ε) :=
          hmin.and (Filter.eventually_mem_set.2 hmem)
        obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hev
        have hl := hb (y := m - δ / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        have hr := hb (y := m + δ / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        rcases hmono with hM | hM
        · exact absurd (hM hl.2 hm0 (by linarith)) (not_lt.2 hl.1)
        · exact absurd (hM hm0 hr.2 (by linarith)) (not_lt.2 hr.1)
    obtain ⟨m, hm, hext⟩ := exists_isLocalExtr_Ioo hxy hc h
    rcases hext with h' | h'
    · exact (noext m hm).2 h'
    · exact (noext m hm).1 h'
  intro x hx y hy h
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd h (key x hx y hy hlt)
  · exact heq
  · exact absurd h.symm (key y hy x hx hgt)

lemma strictMonoOn_or_antiOn {D : Set ℝ} (hD : Convex ℝ D) {g : ℝ → ℝ} (hg : ContinuousOn g D)
    (hinj : Set.InjOn g D) : StrictMonoOn g D ∨ StrictAntiOn g D := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  simp only [StrictMonoOn, StrictAntiOn, not_forall] at h1 h2
  obtain ⟨x, hx, y, hy, hxy, hm⟩ := h1
  obtain ⟨u, hu, w, hw, huw, ha⟩ := h2
  have hlo : min x u ∈ D := by rcases min_choice x u with e | e <;> rw [e] <;> assumption
  have hhi : max y w ∈ D := by rcases max_choice y w with e | e <;> rw [e] <;> assumption
  have hsub : Set.Icc (min x u) (max y w) ⊆ D := hD.ordConnected.out hlo hhi
  have hle : min x u ≤ max y w := (min_le_left _ _).trans (hxy.le.trans (le_max_left _ _))
  have mx : x ∈ Set.Icc (min x u) (max y w) := ⟨min_le_left _ _, hxy.le.trans (le_max_left _ _)⟩
  have my : y ∈ Set.Icc (min x u) (max y w) := ⟨(min_le_left _ _).trans hxy.le, le_max_left _ _⟩
  have mu : u ∈ Set.Icc (min x u) (max y w) := ⟨min_le_right _ _, huw.le.trans (le_max_right _ _)⟩
  have mw : w ∈ Set.Icc (min x u) (max y w) := ⟨(min_le_right _ _).trans huw.le, le_max_right _ _⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hle (hg.mono hsub) (hinj.mono hsub) with h | h
  · exact hm (h mx my hxy)
  · exact ha (h mu mw huw)

set_option maxHeartbeats 1000000 in
/-- **Claim (A) of entry 165 (Breon-Drish's conjecture, clearing in every state).**
`(v, z)` has law `μ` on the open box `V × Z`, equivalent to Lebesgue measure there. Traders
`i ~ lam` have risk tolerance `τ i`, signal `v + e_i` with `e_i ~ N(0, σ i²)`. The price `P` is
continuous, demands `X i s p` are optimal under Bayes' rule, and markets clear in every state.
Then `P (v, z) = g (a v - z)` with `g` continuous and strictly monotone, `a = ∫ τ/σ²`. -/
theorem breonDrish_true_of_clearing_everywhere
    {I : Type*} [MeasurableSpace I] (lam : Measure I) [SFinite lam]
    (τ σ : I → ℝ) (hτm : Measurable τ) (hσm : Measurable σ)
    (hτ : ∀ i, 0 < τ i) (hσ : ∀ i, 0 < σ i)
    (hint : Integrable (fun i => τ i / σ i ^ 2) lam)
    (V Z : Set ℝ) (hVo : IsOpen V) (hZo : IsOpen Z) (hVc : Convex ℝ V) (hZc : Convex ℝ Z)
    (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hμac : μ ≪ volume) (hμpos : volume.restrict (V ×ˢ Z) ≪ μ) (hμsupp : μ (V ×ˢ Z)ᶜ = 0)
    (P : ℝ × ℝ → ℝ) (hPm : Measurable P) (hPc : ContinuousOn P (V ×ˢ Z))
    (X : I → ℝ → ℝ → ℝ) (hXm : Measurable fun q : I × ℝ × ℝ => X q.1 q.2.1 q.2.2)
    (hopt : ∀ᵐ i ∂lam, OptimalDemand μ P (σ i) (τ i) (X i))
    (hclear : ∀ v ∈ V, ∀ z ∈ Z, ClearsAt lam σ X P (v, z)) :
    ∃ g : ℝ → ℝ,
      let a := ∫ i, τ i / σ i ^ 2 ∂lam
      let D := (fun x : ℝ × ℝ => a * x.1 - x.2) '' (V ×ˢ Z)
      ContinuousOn g D ∧ (StrictMonoOn g D ∨ StrictAntiOn g D) ∧
        ∀ v ∈ V, ∀ z ∈ Z, P (v, z) = g (a * v - z) := by
  set a := ∫ i, τ i / σ i ^ 2 ∂lam with ha
  have hPL : IsProbabilityMeasure (priceLaw μ P) := (Measure.isProbabilityMeasure_map_iff hPm.aemeasurable).2 inferInstance
  -- one-to-one in the supply
  have hinj : ∀ v ∈ V, Set.InjOn (fun z => P (v, z)) Z := by
    intro v hv z hz z' hz' h
    have h1 := (hclear v hv z hz).2
    have h2 := (hclear v hv z' hz').2
    simp only at h h1 h2
    rw [h] at h1
    exact h1.symm.trans h2
  -- the belief at price p is not the point mass at p
  have hdiag : ∀ᵐ p ∂(priceLaw μ P), kappa μ P p {p}ᶜ ≠ 0 := by
    have hset : MeasurableSet {q : ℝ × ℝ | q.2 = q.1} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have hnull : μ {x : ℝ × ℝ | x.1 = P x} = 0 := by
      have hm : MeasurableSet {x : ℝ × ℝ | x.1 = P x} := measurableSet_eq_fun measurable_fst hPm
      have h1 : volume ({x : ℝ × ℝ | x.1 = P x} ∩ (V ×ˢ Z)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_apply (hm.inter (hVo.prod hZo).measurableSet)]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun v => ?_)
        refine Set.Subsingleton.measure_zero ?_ _
        rintro z ⟨h, hv, hz⟩ z' ⟨h', _, hz'⟩
        exact hinj v hv hz hz' (h.symm.trans h')
      have h2 := hμac h1
      refine measure_mono_null (fun x hx => ?_) (measure_union_null h2 hμsupp)
      by_cases h : x ∈ V ×ˢ Z
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    have h3 : (priceLaw μ P ⊗ₘ kappa μ P) {q : ℝ × ℝ | q.2 = q.1} = 0 := by
      rw [priceLaw, kappa, compProd_map_condDistrib hPm.aemeasurable measurable_fst.aemeasurable,
        Measure.map_apply (by fun_prop) hset]
      exact hnull
    rw [Measure.compProd_apply hset, lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left hset)] at h3
    filter_upwards [h3] with p hp h
    have hs : kappa μ P p {p} = 0 := by
      have : Prod.mk p ⁻¹' {q : ℝ × ℝ | q.2 = q.1} = {p} := by ext; simp
      rwa [this] at hp
    have := measure_union_le (μ := kappa μ P p) {p} {p}ᶜ
    rw [Set.union_compl_self, measure_univ, hs, h, add_zero] at this
    exact absurd this (by simp)
  -- the first order condition, jointly in (trader, price, signal)
  set F : I × ℝ × ℝ → ℝ := fun q =>
    focReduced (kappa μ P q.2.1) (σ q.1) q.2.1 (X q.1 q.2.2 q.2.1 / τ q.1 - q.2.2 / σ q.1 ^ 2) with hF
  have hFm : Measurable F := by
    have : StronglyMeasurable fun q : I × ℝ × ℝ => ∫ v, (v - q.2.1) *
        tiltWeight (σ q.1) (X q.1 q.2.2 q.2.1 / τ q.1 - q.2.2 / σ q.1 ^ 2) v
        ∂((kappa μ P).comap (fun q : I × ℝ × ℝ => q.2.1) (by fun_prop) q) := by
      apply StronglyMeasurable.integral_kernel_prod_right
      have hX' : Measurable fun r : (I × ℝ × ℝ) × ℝ => X r.1.1 r.1.2.2 r.1.2.1 :=
        hXm.comp (f := fun r : (I × ℝ × ℝ) × ℝ => (r.1.1, r.1.2.2, r.1.2.1)) (by fun_prop)
      have hσ' : Measurable fun r : (I × ℝ × ℝ) × ℝ => σ r.1.1 := hσm.comp (by fun_prop)
      have hτ' : Measurable fun r : (I × ℝ × ℝ) × ℝ => τ r.1.1 := hτm.comp (by fun_prop)
      refine Measurable.stronglyMeasurable ?_
      unfold Function.uncurry tiltWeight
      fun_prop
    exact this.measurable
  have hfoc : ∀ᵐ i ∂lam, ∀ᵐ ps ∂((priceLaw μ P).prod volume), F (i, ps) = 0 := by
    filter_upwards [hopt] with i hi
    have h1 : ∀ᵐ sp ∂(sigPriceLaw μ P (σ i)), F (i, sp.2, sp.1) = 0 := by
      filter_upwards [hi, belief_ae μ hPm (hσ i)] with sp hmax hb
      rw [hb, tilted_apply] at hmax
      have := foc_of_isMax (kappa μ P sp.2) (hσ i) (hτ i) sp.1 sp.2 _ hmax
      exact (foc_iff_reduced (kappa μ P sp.2) (hσ i) (hτ i) sp.1 sp.2 _).1 this
    rw [(triple_eq μ hPm (hσ i)).1,
      ae_withDensity_iff (measurable_sigDens μ P (σ i))] at h1
    have h2 : ∀ᵐ sp ∂(volume.prod (priceLaw μ P)), F (i, sp.2, sp.1) = 0 := by
      filter_upwards [h1] with sp h
      refine h (ne_of_gt (ENNReal.ofReal_pos.2 ?_))
      exact mul_pos (gaussC_pos (hσ i)) (normConst_pos _ (hσ i) _)
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h2
  have hswap : ∀ᵐ p ∂(priceLaw μ P), ∀ᵐ i ∂lam, ∀ᵐ s ∂volume, F (i, p, s) = 0 := by
    have hset : MeasurableSet {q : I × ℝ × ℝ | F q = 0} := hFm (measurableSet_singleton 0)
    have h1 : ∀ᵐ q ∂(lam.prod ((priceLaw μ P).prod volume)), F q = 0 :=
      (Measure.ae_prod_iff_ae_ae hset).2 hfoc
    have h2 : ∀ᵐ r ∂((priceLaw μ P).prod (lam.prod volume)), F (r.2.1, r.1, r.2.2) = 0 := by
      have m1 := (measurePreserving_prodAssoc (priceLaw μ P) lam (volume : Measure ℝ))
      have m2 := (Measure.measurePreserving_swap (μ := priceLaw μ P) (ν := lam)).prod
        
        (MeasurePreserving.id (volume : Measure ℝ))
      have m3 := measurePreserving_prodAssoc lam (priceLaw μ P) (volume : Measure ℝ)
      have m4 := m3.comp (m2.comp (m1.symm _))
      exact m4.quasiMeasurePreserving.ae h1
    filter_upwards [Measure.ae_ae_of_ae_prod h2] with p hp
    exact Measure.ae_ae_of_ae_prod hp
  set G : Set ℝ := {p | kappa μ P p {p}ᶜ ≠ 0 ∧ ∀ᵐ i ∂lam, ∀ᵐ s ∂volume, F (i, p, s) = 0} with hGdef
  have hGae : ∀ᵐ x ∂(volume.restrict (V ×ˢ Z)), P x ∈ G := by
    have : ∀ᵐ x ∂μ, P x ∈ G := by
      refine ae_of_ae_map (p := fun p => p ∈ G) hPm.aemeasurable ?_
      filter_upwards [hdiag, hswap] with p h1 h2
      exact ⟨h1, h2⟩
    exact hμpos.ae_le this
  -- demand is linear at good prices
  set c₀ : ℝ → ℝ := fun p => ∫ i, τ i * (Classical.epsilon fun θ => ∀ᵐ s ∂volume,
    X i s p / τ i - s / σ i ^ 2 = θ) ∂lam with hc₀
  have hgood : ∀ v ∈ V, ∀ z ∈ Z, P (v, z) ∈ G → z = a * v + c₀ (P (v, z)) := by
    intro v hv z hz hpG
    obtain ⟨hnd, hf⟩ := hpG
    have hcl := hclear v hv z hz
    unfold ClearsAt at hcl
    set p := P (v, z) with hp
    change z = a * v + c₀ p
    have hk : IsProbabilityMeasure (kappa μ P p) := inferInstance
    set θ : I → ℝ := fun i => Classical.epsilon fun θ => ∀ᵐ s ∂volume,
      X i s p / τ i - s / σ i ^ 2 = θ with hθ
    have hlin : ∀ᵐ i ∂lam, (∫ e, X i (v + e) p ∂(noise (σ i))) =
        τ i * θ i + v * (τ i / σ i ^ 2) := by
      filter_upwards [hf] with i hi
      obtain ⟨s0, hs0⟩ := hi.exists
      have hθs : ∀ᵐ s ∂volume, X i s p / τ i - s / σ i ^ 2 = θ i := by
        refine Classical.epsilon_spec (p := fun θ => ∀ᵐ s ∂volume,
          X i s p / τ i - s / σ i ^ 2 = θ) ⟨X i s0 p / τ i - s0 / σ i ^ 2, ?_⟩
        filter_upwards [hi] with s hs
        exact focReduced_unique_root (kappa μ P p) (hσ i) p hnd hs hs0
      have hXe : ∀ᵐ e ∂(noise (σ i)), X i (v + e) p = τ i * θ i + τ i * (v + e) / σ i ^ 2 := by
        have hsh := (measurePreserving_add_left (volume : Measure ℝ) v).quasiMeasurePreserving.tendsto_ae.eventually hθs
        have hac : noise (σ i) ≪ volume := by
          rw [noise_eq (hσ i)]; exact withDensity_absolutelyContinuous _ _
        filter_upwards [hac.ae_le hsh] with e he
        have h1 := (hτ i).ne'
        have h2 := (hσ i).ne'
        rw [← he]; field_simp; ring
      rw [integral_congr_ae hXe]
      have hid : Integrable (fun e : ℝ => e) (noise (σ i)) :=
        (memLp_id_gaussianReal (μ := 0) (v := Real.toNNReal (σ i ^ 2)) 1).integrable le_rfl
      have hmean : ∫ e, e ∂(noise (σ i)) = 0 := integral_id_gaussianReal
      have hfun : (fun e => τ i * θ i + τ i * (v + e) / σ i ^ 2) =
          fun e => (τ i * θ i + v * (τ i / σ i ^ 2)) + (τ i / σ i ^ 2) * e := by
        funext e; ring
      rw [hfun, integral_add (integrable_const _) (hid.const_mul _), integral_const,
        integral_const_mul, hmean]
      simp
    have hθint : Integrable (fun i => τ i * θ i) lam := by
      refine ((hcl.1.congr hlin).sub (hint.const_mul v)).congr (ae_of_all _ fun i => ?_)
      simp
    have h := hcl.2
    rw [integral_congr_ae hlin, integral_add hθint (hint.const_mul v), integral_const_mul,
      ← ha] at h
    have : c₀ p = ∫ i, τ i * θ i ∂lam := rfl
    rw [this]
    linear_combination -h
  have hmix : ∀ v₁ ∈ V, ∀ z₁ ∈ Z, ∀ v₂ ∈ V, ∀ z₂ ∈ Z, a * v₁ - z₁ = a * v₂ - z₂ →
      P (v₁, z₁) = P (v₂, z₂) := fun v₁ h1 z₁ h2 v₂ h3 z₂ h4 h =>
    price_mix_core hVc hZc hZo P hPc a G c₀ hinj hgood
      (meets_of_ae hVo hZo P hPc G hGae) h1 h2 h3 h4 h
  -- the function g
  set g : ℝ → ℝ := fun l => P (Classical.epsilon fun x : ℝ × ℝ => x ∈ V ×ˢ Z ∧ a * x.1 - x.2 = l)
    with hgdef
  have hg : ∀ v ∈ V, ∀ z ∈ Z, P (v, z) = g (a * v - z) := by
    intro v hv z hz
    have h := Classical.epsilon_spec (p := fun x : ℝ × ℝ => x ∈ V ×ˢ Z ∧
      a * x.1 - x.2 = a * v - z) ⟨(v, z), ⟨hv, hz⟩, rfl⟩
    exact hmix v hv z hz _ h.1.1 _ h.1.2 h.2.symm
  set D := (fun x : ℝ × ℝ => a * x.1 - x.2) '' (V ×ˢ Z) with hD
  have hDc : Convex ℝ D := by
    have : IsLinearMap ℝ fun x : ℝ × ℝ => a * x.1 - x.2 :=
      ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
    exact (hVc.prod hZc).is_linear_image this
  have hloc : ∀ l ∈ D, ∃ v ∈ V, ∃ ε > 0, ∀ t ∈ Set.Ioo (l - ε) (l + ε),
      a * v - t ∈ Z := by
    rintro l ⟨⟨v, z⟩, ⟨hv, hz⟩, rfl⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hZo z hz
    refine ⟨v, hv, ε, hε, fun t ht => hb ?_⟩
    simp only at ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hgc : ContinuousOn g D := by
    intro l hl
    obtain ⟨v, hv, ε, hε, hZt⟩ := hloc l hl
    have hmem : Set.Ioo (l - ε) (l + ε) ∈ 𝓝 l := Ioo_mem_nhds (by linarith) (by linarith)
    have hc : ContinuousOn (fun t => P (v, a * v - t)) (Set.Ioo (l - ε) (l + ε)) :=
      hPc.comp (by fun_prop : Continuous fun t : ℝ => (v, a * v - t)).continuousOn
        (fun t ht => ⟨hv, hZt t ht⟩)
    have heq : g =ᶠ[𝓝 l] fun t => P (v, a * v - t) := by
      filter_upwards [hmem] with t ht
      rw [hg v hv _ (hZt t ht)]; congr 1; ring
    exact ((hc.continuousAt hmem).congr heq.symm).continuousWithinAt
  have hginj : Set.InjOn g D := by
    refine injOn_of_locally hDc g hgc fun l hl => ?_
    obtain ⟨v, hv, ε, hε, hZt⟩ := hloc l hl
    have hval : ∀ t ∈ Set.Ioo (l - ε) (l + ε), g t = P (v, a * v - t) := by
      intro t ht
      rw [hg v hv _ (hZt t ht)]; congr 1; ring
    refine ⟨ε, hε, fun t ht t' ht' h => ?_, fun t ht => ?_⟩
    · rw [hval t ht, hval t' ht'] at h
      have := hinj v hv (hZt t ht) (hZt t' ht') h
      linarith
    · exact ⟨(v, a * v - t), ⟨hv, hZt t ht⟩, by simp⟩
  refine ⟨g, hgc, ?_, hg⟩
  exact strictMonoOn_or_antiOn hDc hgc hginj

/-! ## Claim (B), part 1: a price code. A map `S` close to the identity (relative to the distance to
the ends of `[0,1]`) that sends Lebesgue-almost every point to a number whose binary digits have
ones with a prescribed frequency `th`. -/

/-- One step of the digit expansion of a uniform variable into independent coins. -/
noncomputable def step (t x : ℝ) : ℝ := if x ≤ 1 - t then x / (1 - t) else (x - 1 + t) / t

/-- `iter t x n` is what remains of `x` after `n` digits; digit `i` is one with probability `t i`. -/
noncomputable def iter (t : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => step (t n) (iter t x n)

noncomputable def bit (t : ℕ → ℝ) (x : ℝ) (i : ℕ) : ℝ := if iter t x i ≤ 1 - t i then 0 else 1

noncomputable def T (t : ℕ → ℝ) (x : ℝ) : ℝ := ∑' i, bit t x i / 2 ^ (i + 1)

def Good (t : ℕ → ℝ) : Prop := ∀ i, 1/4 ≤ t i ∧ t i ≤ 3/4

lemma step_mem {t x : ℝ} (ht : 0 < t) (ht1 : t < 1) (hx : x ∈ Icc (0:ℝ) 1) :
    step t x ∈ Icc (0:ℝ) 1 := by
  unfold step
  have h1 : (0:ℝ) < 1 - t := by linarith
  split_ifs with h
  · exact ⟨div_nonneg hx.1 h1.le, (div_le_one h1).2 h⟩
  · exact ⟨div_nonneg (by linarith) ht.le, (div_le_one ht).2 (by linarith [hx.2])⟩

lemma step_mem_Ioc {t x : ℝ} (ht : 0 < t) (ht1 : t < 1) (hx : x ∈ Ioc (0:ℝ) 1) :
    step t x ∈ Ioc (0:ℝ) 1 := by
  unfold step
  have h1 : (0:ℝ) < 1 - t := by linarith
  split_ifs with h
  · exact ⟨div_pos hx.1 h1, (div_le_one h1).2 h⟩
  · exact ⟨div_pos (by linarith) ht, (div_le_one ht).2 (by linarith [hx.2])⟩

lemma Good.pos {t : ℕ → ℝ} (h : Good t) (i : ℕ) : 0 < t i := by linarith [(h i).1]
lemma Good.lt_one {t : ℕ → ℝ} (h : Good t) (i : ℕ) : t i < 1 := by linarith [(h i).2]

lemma iter_mem {t : ℕ → ℝ} (ht : Good t) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    iter t x n ∈ Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih => exact step_mem (ht.pos n) (ht.lt_one n) ih

lemma bit_nonneg (t : ℕ → ℝ) (x : ℝ) (i : ℕ) : 0 ≤ bit t x i := by
  unfold bit; split_ifs <;> norm_num
lemma bit_le_one (t : ℕ → ℝ) (x : ℝ) (i : ℕ) : bit t x i ≤ 1 := by
  unfold bit; split_ifs <;> norm_num
lemma bit_01 (t : ℕ → ℝ) (x : ℝ) (i : ℕ) : bit t x i = 0 ∨ bit t x i = 1 := by
  unfold bit; split_ifs <;> simp

lemma hasSum_half : HasSum (fun i : ℕ => (1:ℝ) / 2 ^ (i + 1)) 1 := by
  have h := hasSum_geometric_two' (1:ℝ)
  refine h.congr_fun fun i => ?_
  rw [pow_succ]; ring

lemma summable_digits {b : ℕ → ℝ} (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1) :
    Summable fun i => b i / 2 ^ (i + 1) :=
  Summable.of_nonneg_of_le (fun i => div_nonneg (h0 i) (by positivity))
    (fun i => div_le_div_of_nonneg_right (h1 i) (by positivity)) hasSum_half.summable

/-- Tail of a digit expansion after `n` places. -/
lemma digits_split {b : ℕ → ℝ} (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1) (n : ℕ) :
    ∑' i, b i / 2 ^ (i + 1) = ∑ i ∈ Finset.range n, b i / 2 ^ (i + 1) +
      (∑' i, b (i + n) / 2 ^ (i + 1)) / 2 ^ n := by
  rw [← (summable_digits h0 h1).sum_add_tsum_nat_add n, ← tsum_div_const]
  congr 1
  refine tsum_congr fun i => ?_
  rw [div_div, ← pow_add]; congr 2; omega

lemma tsum_digits_mem {b : ℕ → ℝ} (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1) :
    ∑' i, b i / 2 ^ (i + 1) ∈ Icc (0:ℝ) 1 := by
  refine ⟨tsum_nonneg fun i => div_nonneg (h0 i) (by positivity), ?_⟩
  rw [← hasSum_half.tsum_eq]
  exact (summable_digits h0 h1).tsum_le_tsum
    (fun i => div_le_div_of_nonneg_right (h1 i) (by positivity)) hasSum_half.summable

lemma T_mem (t : ℕ → ℝ) (x : ℝ) : T t x ∈ Icc (0:ℝ) 1 :=
  tsum_digits_mem (bit_nonneg t x) (bit_le_one t x)

lemma iter_zero_arg {t : ℕ → ℝ} (ht : Good t) (n : ℕ) : iter t 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, ih, step, (ht.lt_one n).le]

lemma iter_one_arg {t : ℕ → ℝ} (ht : Good t) (n : ℕ) : iter t 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ht.pos n
    have h2 : ¬ (1 ≤ 1 - t n) := by linarith
    simp [iter, ih, step, h2, h.ne', not_le.2 h]

lemma T_zero {t : ℕ → ℝ} (ht : Good t) : T t 0 = 0 := by
  have : ∀ i, bit t 0 i = 0 := fun i => by
    simp [bit, iter_zero_arg ht, (ht.lt_one i).le]
  simp [T, this]

lemma T_one {t : ℕ → ℝ} (ht : Good t) : T t 1 = 1 := by
  have : ∀ i, bit t 1 i = 1 := fun i => by
    have h := ht.pos i
    simp [bit, iter_one_arg ht, h]
  unfold T
  simp only [this]
  exact hasSum_half.tsum_eq

/-- The finite approximations of `T` are continuous. -/
noncomputable def TN (t : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, bit t x i / 2 ^ (i + 1) + iter t x n / 2 ^ n

lemma iter_succ' (t : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    iter t x (n + 1) = iter (fun i => t (i + 1)) (step (t 0) x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, ih]; rfl

lemma bit_succ (t : ℕ → ℝ) (x : ℝ) (i : ℕ) :
    bit t x (i + 1) = bit (fun i => t (i + 1)) (step (t 0) x) i := by
  unfold bit; rw [iter_succ']

lemma TN_succ (t : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    TN t (n + 1) x = (bit t x 0 + TN (fun i => t (i + 1)) n (step (t 0) x)) / 2 := by
  unfold TN
  rw [Finset.sum_range_succ', iter_succ']
  simp only [bit_succ]
  have : ∀ i, bit (fun i => t (i + 1)) (step (t 0) x) i / 2 ^ (i + 1 + 1) =
      bit (fun i => t (i + 1)) (step (t 0) x) i / 2 ^ (i + 1) / 2 := fun i => by
    rw [div_div, ← pow_succ]
  simp only [this, ← Finset.sum_div]
  rw [pow_succ 2 n]; ring

lemma TN_zero_arg {t : ℕ → ℝ} (ht : Good t) (n : ℕ) : TN t n 0 = 0 := by
  have : ∀ i, bit t 0 i = 0 := fun i => by
    simp [bit, iter_zero_arg ht, (ht.lt_one i).le]
  simp [TN, this, iter_zero_arg ht]

lemma TN_one_arg {t : ℕ → ℝ} (ht : Good t) (n : ℕ) : TN t n 1 = 1 := by
  induction n generalizing t with
  | zero => simp [TN, iter]
  | succ n ih =>
    have h := ht.pos 0
    have h2 : ¬ (1 ≤ 1 - t 0) := by linarith
    have hs : step (t 0) 1 = 1 := by simp [step, h2, h.ne', not_le.2 h]
    have hb : bit t 1 0 = 1 := by simp [bit, iter, h]
    rw [TN_succ, hs, hb, ih (t := fun i => t (i+1)) (fun i => ht (i+1))]; norm_num

section TCont
variable {α : Type*} [TopologicalSpace α] (t : α → ℕ → ℝ) (ht : ∀ a, Good (t a))
  (htc : ∀ i, Continuous fun a => t a i)
include ht htc

lemma continuous_TN (n : ℕ) (x : α → ℝ) (hx : Continuous x) :
    Continuous fun a => TN (t a) n (x a) := by
  induction n generalizing t x with
  | zero => simpa [TN, iter] using hx
  | succ n ih =>
    set t' : α → ℕ → ℝ := fun a i => t a (i + 1) with ht'
    have hg : ∀ a, Good (t' a) := fun a i => ht a (i + 1)
    have hc : ∀ i, Continuous fun a => t' a i := fun i => htc (i + 1)
    have e : (fun a => TN (t a) (n + 1) (x a)) = fun a =>
        if x a ≤ 1 - t a 0 then TN (t' a) n (x a / (1 - t a 0)) / 2
        else (1 + TN (t' a) n ((x a - 1 + t a 0) / t a 0)) / 2 := by
      funext a
      rw [TN_succ]
      by_cases h : x a ≤ 1 - t a 0 <;> simp [bit, step, iter, h, ht']
    rw [e]
    have h0 := htc 0
    have n1 : ∀ a, (1 - t a 0) ≠ 0 := fun a => by have := (ht a).lt_one 0; exact (by linarith : (0:ℝ) < 1 - t a 0).ne'
    have n2 : ∀ a, t a 0 ≠ 0 := fun a => ((ht a).pos 0).ne'
    refine continuous_if_le hx (continuous_const.sub h0)
      ((ih t' hg hc _ (hx.div (continuous_const.sub h0) n1)).div_const 2).continuousOn
      ((continuous_const.add (ih t' hg hc _ (((hx.sub continuous_const).add h0).div h0 n2))).div_const
        2).continuousOn fun a ha => ?_
    have e1 : x a / (1 - t a 0) = 1 := by rw [ha, div_self (n1 a)]
    have e2 : (x a - 1 + t a 0) / t a 0 = 0 := by
      rw [ha]; ring_nf
    rw [e1, e2, TN_one_arg (hg a), TN_zero_arg (hg a)]; norm_num

lemma continuous_T (x : α → ℝ) (hx : Continuous x) (hx01 : ∀ a, x a ∈ Icc (0:ℝ) 1) :
    Continuous fun a => T (t a) (x a) := by
  have hb : ∀ n a, |T (t a) (x a) - TN (t a) n (x a)| ≤ (1/2) ^ n := by
    intro n a
    set b := bit (t a) (x a) with hb
    have h0 : ∀ i, 0 ≤ b i := bit_nonneg _ _
    have h1 : ∀ i, b i ≤ 1 := bit_le_one _ _
    have htail := tsum_digits_mem (b := fun i => b (i + n)) (fun i => h0 _) (fun i => h1 _)
    have hr := iter_mem (ht a) (hx01 a) n
    have e : T (t a) (x a) - TN (t a) n (x a) =
        ((∑' i, b (i + n) / 2 ^ (i + 1)) - iter (t a) (x a) n) / 2 ^ n := by
      unfold T TN
      rw [digits_split h0 h1 n]; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ n), div_pow, one_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]
    exact ⟨by linarith [htail.1, hr.2], by linarith [htail.2, hr.1]⟩
  refine TendstoUniformly.continuous (F := fun n a => TN (t a) n (x a)) (p := atTop) ?_
    (Eventually.of_forall fun n => continuous_TN t ht htc n x hx).frequently
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have : Tendsto (fun n => (1/2:ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [this.eventually (gt_mem_nhds hε)] with n hn a
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hb n a) hn

end TCont

/-! ### The digits of a uniform variable are independent coins -/

lemma measurable_step (t : ℝ) : Measurable (step t) := by
  unfold step
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

lemma measurable_iter (t : ℕ → ℝ) (n : ℕ) : Measurable fun x => iter t x n := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact (measurable_step _).comp ih

def E (t : ℕ → ℝ) (i : ℕ) : Set ℝ := {x | 1 - t i < iter t x i}

lemma measurableSet_E (t : ℕ → ℝ) (i : ℕ) : MeasurableSet (E t i) :=
  measurableSet_lt measurable_const (measurable_iter t i)

noncomputable def U : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

instance : IsProbabilityMeasure U := ⟨by simp [U]⟩

lemma U_low {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {S : Set ℝ} (hS : MeasurableSet S) :
    U (Iic a ∩ (fun x => x / a) ⁻¹' S) = ENNReal.ofReal a * U S := by
  have e : Iic a ∩ (fun x => x / a) ⁻¹' S ∩ Ioc 0 1 = (fun x => a⁻¹ * x) ⁻¹' (S ∩ Ioc 0 1) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_preimage, mem_Ioc, inv_mul_eq_div]
    rw [div_le_one ha, div_pos_iff_of_pos_right ha]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, _⟩; exact ⟨h2, h3, h1⟩
    · rintro ⟨h2, h3, h1⟩; exact ⟨⟨h1, h2⟩, h3, h1.trans ha1⟩
  rw [U, Measure.restrict_apply' measurableSet_Ioc, Measure.restrict_apply' measurableSet_Ioc, e,
    Real.volume_preimage_mul_left (inv_ne_zero ha.ne'), inv_inv, abs_of_pos ha]

lemma U_high {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {S : Set ℝ} (hS : MeasurableSet S) :
    U (Ioi (1 - a) ∩ (fun x => (x - 1 + a) / a) ⁻¹' S) = ENNReal.ofReal a * U S := by
  have e : Ioi (1 - a) ∩ (fun x => (x - 1 + a) / a) ⁻¹' S ∩ Ioc 0 1 =
      (fun x => x + (a - 1)) ⁻¹' ((fun x => a⁻¹ * x) ⁻¹' (S ∩ Ioc 0 1)) := by
    ext x
    have hx : x + (a - 1) = x - 1 + a := by ring
    simp only [mem_inter_iff, mem_Ioi, mem_preimage, mem_Ioc, inv_mul_eq_div, hx]
    rw [div_le_one ha, div_pos_iff_of_pos_right ha]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h4⟩; exact ⟨h2, by linarith, by linarith⟩
    · rintro ⟨h2, h3, h4⟩; exact ⟨⟨by linarith, h2⟩, by linarith, by linarith⟩
  rw [U, Measure.restrict_apply' measurableSet_Ioc, Measure.restrict_apply' measurableSet_Ioc, e,
    measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero ha.ne'), inv_inv,
    abs_of_pos ha]

lemma E_zero (t : ℕ → ℝ) : E t 0 = Ioi (1 - t 0) := rfl

lemma E_succ_low {t : ℕ → ℝ} (i : ℕ) : Iic (1 - t 0) ∩ E t (i + 1) =
    Iic (1 - t 0) ∩ (fun x => x / (1 - t 0)) ⁻¹' E (fun j => t (j + 1)) i := by
  ext x
  simp only [mem_inter_iff, mem_Iic, E, mem_setOf_eq, mem_preimage, iter_succ', and_congr_right_iff]
  intro h; rw [step, if_pos h]

lemma E_succ_high {t : ℕ → ℝ} (i : ℕ) : Ioi (1 - t 0) ∩ E t (i + 1) =
    Ioi (1 - t 0) ∩ (fun x => (x - 1 + t 0) / t 0) ⁻¹' E (fun j => t (j + 1)) i := by
  ext x
  simp only [mem_inter_iff, mem_Ioi, E, mem_setOf_eq, mem_preimage, iter_succ', and_congr_right_iff]
  intro h; rw [step, if_neg (not_le.2 h)]

/-- Splitting on the first digit. -/
lemma U_split {t : ℕ → ℝ} (ht : Good t) (S : Set ℝ) (A B : Set ℝ) (hA : MeasurableSet A)
    (hB : MeasurableSet B)
    (h1 : Iic (1 - t 0) ∩ S = Iic (1 - t 0) ∩ (fun x => x / (1 - t 0)) ⁻¹' A)
    (h2 : Ioi (1 - t 0) ∩ S = Ioi (1 - t 0) ∩ (fun x => (x - 1 + t 0) / t 0) ⁻¹' B) :
    U S = ENNReal.ofReal (1 - t 0) * U A + ENNReal.ofReal (t 0) * U B := by
  have a1 : 0 < 1 - t 0 := by have := ht.lt_one 0; linarith
  have a2 : 1 - t 0 ≤ 1 := by have := ht.pos 0; linarith
  rw [← measure_inter_add_diff (μ := U) S (measurableSet_Iic (a := 1 - t 0)), diff_eq, compl_Iic,
    inter_comm S, inter_comm S, h1, h2, U_low a1 a2 hA, U_high (ht.pos 0) (ht.lt_one 0).le hB]

lemma U_E {t : ℕ → ℝ} (ht : Good t) (i : ℕ) : U (E t i) = ENNReal.ofReal (t i) := by
  induction i generalizing t with
  | zero =>
    have a1 := ht.pos 0
    have a2 := ht.lt_one 0
    have e : Ioi (1 - t 0) ∩ Ioc (0:ℝ) 1 = Ioc (1 - t 0) 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩
    rw [E_zero, U, Measure.restrict_apply' measurableSet_Ioc, e, Real.volume_Ioc]
    congr 1; ring
  | succ i ih =>
    have hg : Good fun j => t (j + 1) := fun j => ht (j + 1)
    rw [U_split ht (E t (i+1)) _ _ (measurableSet_E _ i) (measurableSet_E _ i) (E_succ_low i)
      (E_succ_high i), ih hg, ← add_mul, ← ENNReal.ofReal_add (by have := ht.lt_one 0; linarith)
      (ht.pos 0).le]
    simp

lemma U_EE {t : ℕ → ℝ} (ht : Good t) {i j : ℕ} (hij : i < j) :
    U (E t i ∩ E t j) = ENNReal.ofReal (t i) * ENNReal.ofReal (t j) := by
  induction i generalizing t j with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hg : Good fun j => t (j + 1) := fun j => ht (j + 1)
    rw [U_split ht (E t 0 ∩ E t (k+1)) ∅ (E (fun j => t (j + 1)) k) MeasurableSet.empty
      (measurableSet_E _ k) ?_ ?_, U_E hg, measure_empty, mul_zero, zero_add]
    · rw [E_zero, ← inter_assoc, Iic_inter_Ioi, Ioc_self, empty_inter, preimage_empty, inter_empty]
    · rw [E_zero, ← inter_assoc, inter_self, E_succ_high]
  | succ i ih =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hg : Good fun j => t (j + 1) := fun j => ht (j + 1)
    have m := (measurableSet_E (fun j => t (j + 1)) i).inter (measurableSet_E (fun j => t (j + 1)) k)
    rw [U_split ht (E t (i+1) ∩ E t (k+1)) _ _ m m ?_ ?_, ih hg (by omega), ← add_mul,
      ← ENNReal.ofReal_add (by have := ht.lt_one 0; linarith) (ht.pos 0).le]
    · simp
    · ext x
      have h1 := Set.ext_iff.1 (E_succ_low (t := t) i) x
      have h2 := Set.ext_iff.1 (E_succ_low (t := t) k) x
      simp only [mem_inter_iff, mem_preimage] at h1 h2 ⊢
      tauto
    · ext x
      have h1 := Set.ext_iff.1 (E_succ_high (t := t) i) x
      have h2 := Set.ext_iff.1 (E_succ_high (t := t) k) x
      simp only [mem_inter_iff, mem_preimage] at h1 h2 ⊢
      tauto

lemma bit_eq_indicator (t : ℕ → ℝ) (i : ℕ) :
    (fun x => bit t x i) = (E t i).indicator fun _ => (1:ℝ) := by
  funext x
  unfold bit E
  by_cases h : iter t x i ≤ 1 - t i
  · rw [if_pos h, indicator_of_notMem (by simpa using h)]
  · rw [if_neg h, indicator_of_mem (by simpa using h)]

/-- Cesàro means do not see a finite prefix. -/
lemma cesaro_shift (a : ℕ → ℝ) (k : ℕ) {c : ℝ}
    (h : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, a (i + k)) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, a i) / n) atTop (𝓝 c) := by
  rw [← tendsto_add_atTop_iff_nat k]
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) / (n + k)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop (k:ℝ)
  have h2 : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range k, a i) / ((n:ℝ) + k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h3 := h2.add (h.mul h1)
  rw [zero_add, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n:ℝ) ≠ 0 := by positivity
  rw [add_comm n k, Finset.sum_range_add]
  simp only [add_comm _ k]
  push_cast
  field_simp
  ring

/-- Frequency of ones. -/
def Freq (b : ℕ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, b i) / n) atTop (𝓝 c)

lemma ae_freq {t : ℕ → ℝ} (ht : Good t) (k : ℕ) (th : ℝ) (hth : ∀ i, k ≤ i → t i = th) :
    ∀ᵐ x ∂U, Freq (bit t x) th := by
  set Y : ℕ → ℝ → ℝ := fun i x => bit t x (i + k) with hY
  have hYi : ∀ i, Y i = (E t (i + k)).indicator fun _ => (1:ℝ) := fun i => bit_eq_indicator t _
  have hUE : ∀ i, U (E t (i + k)) = ENNReal.ofReal th := fun i => by
    rw [U_E ht, hth _ (by omega)]
  have hm : ∀ i, Measurable (Y i) := fun i => by
    rw [hYi]; exact measurable_const.indicator (measurableSet_E _ _)
  have hint : Integrable (Y 0) U := by
    rw [hYi]; exact (integrable_const _).indicator (measurableSet_E _ _)
  have hpair : ∀ i j, i < j → IndepFun (Y i) (Y j) U := by
    intro i j hij
    have hs : IndepSet (E t (i + k)) (E t (j + k)) U := by
      rw [indepSet_iff_measure_inter_eq_mul (measurableSet_E _ _) (measurableSet_E _ _) U,
        U_EE ht (by omega), U_E ht, U_E ht]
    have key : ∀ i, MeasurableSpace.comap (Y i) inferInstance ≤
        MeasurableSpace.generateFrom {E t (i + k)} := by
      intro i
      refine Measurable.comap_le ?_
      rw [hYi]
      exact measurable_const.indicator
        (MeasurableSpace.measurableSet_generateFrom (mem_singleton _))
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hs (key i)) (key j)
  have hident : ∀ i, IdentDistrib (Y i) (Y 0) U U := by
    intro i
    refine ⟨(hm i).aemeasurable, (hm 0).aemeasurable, ?_⟩
    have : ∀ j, U.map (Y j) = ENNReal.ofReal th • Measure.dirac 1 +
        (1 - ENNReal.ofReal th) • Measure.dirac 0 := by
      intro j
      ext S hS
      rw [Measure.map_apply (hm j) hS, hYi]
      have hc : U (E t (j + k))ᶜ = 1 - ENNReal.ofReal th := by
        rw [prob_compl_eq_one_sub (measurableSet_E _ _), hUE]
      classical
      rw [indicator_const_preimage_eq_union]
      simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ hS, smul_eq_mul, indicator_apply, Pi.one_apply]
      by_cases h1 : (1:ℝ) ∈ S <;> by_cases h0 : (0:ℝ) ∈ S <;>
        simp [h1, h0, hUE, hc]
      have := (ENNReal.ofReal th)
      rw [← hUE j, add_tsub_cancel_of_le prob_le_one]
    rw [this, this]
  have h := strong_law_ae_real (μ := U) Y hint (fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hpair i j h
    · exact (hpair j i h).symm) hident
  have hmean : ∫ x, Y 0 x ∂U = th := by
    rw [hYi, integral_indicator_const _ (measurableSet_E _ _), measureReal_def, hUE,
      ENNReal.toReal_ofReal]
    · simp
    · rw [← hth (0 + k) (by omega)]; exact (ht.pos _).le
  filter_upwards [h] with x hx
  rw [hmean] at hx
  exact cesaro_shift _ k hx

/-! ### Reading the digits back from the number -/

noncomputable def digit (y : ℝ) (i : ℕ) : ℝ := ((⌊2 ^ (i + 1) * y⌋ % 2 : ℤ) : ℝ)

lemma measurable_digit (i : ℕ) : Measurable fun y => digit y i := by
  unfold digit
  exact (measurable_of_countable fun n : ℤ => ((n % 2 : ℤ) : ℝ)).comp
    (Int.measurable_floor.comp (by fun_prop))

lemma digit_of_tsum {b : ℕ → ℝ} (h01 : ∀ i, b i = 0 ∨ b i = 1) (hz : ∀ n, ∃ i, n ≤ i ∧ b i = 0)
    (i : ℕ) : digit (∑' j, b j / 2 ^ (j + 1)) i = b i := by
  have h0 : ∀ i, 0 ≤ b i := fun i => by rcases h01 i with h | h <;> simp [h]
  have h1 : ∀ i, b i ≤ 1 := fun i => by rcases h01 i with h | h <;> simp [h]
  have hint : ∀ n, ∃ m : ℤ, ∑ j ∈ Finset.range n, b j / 2 ^ (j + 1) = m / 2 ^ n := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨c, hc⟩ : ∃ c : ℤ, b n = c := by
        rcases h01 n with h | h
        · exact ⟨0, by simp [h]⟩
        · exact ⟨1, by simp [h]⟩
      refine ⟨2 * m + c, ?_⟩
      rw [Finset.sum_range_succ, hm, hc, pow_succ]; push_cast; field_simp
      try ring
  obtain ⟨m, hm⟩ := hint i
  set tl := ∑' j, b (j + (i + 1)) / 2 ^ (j + 1) with htl
  have htm := tsum_digits_mem (b := fun j => b (j + (i + 1))) (fun j => h0 _) (fun j => h1 _)
  have htl1 : tl < 1 := by
    obtain ⟨n, hn, hbn⟩ := hz (i + 1)
    rw [htl, ← hasSum_half.tsum_eq]
    refine Summable.tsum_lt_tsum (i := n - (i+1))
      (fun j => div_le_div_of_nonneg_right (h1 _) (by positivity)) ?_
      (summable_digits (fun j => h0 _) (fun j => h1 _)) hasSum_half.summable
    have : n - (i + 1) + (i + 1) = n := by omega
    rw [this, hbn, zero_div]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℤ, b i = c ∧ (c = 0 ∨ c = 1) := by
    rcases h01 i with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  have e : 2 ^ (i + 1) * ∑' j, b j / 2 ^ (j + 1) = ((2 * m + c : ℤ) : ℝ) + tl := by
    rw [digits_split h0 h1 (i + 1), Finset.sum_range_succ, hm, hc.1, ← htl, pow_succ]
    push_cast; field_simp
  have hf : ⌊2 ^ (i + 1) * ∑' j, b j / 2 ^ (j + 1)⌋ = 2 * m + c := by
    rw [e, Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨htm.1, htl1⟩, add_zero]
  unfold digit
  rw [hf, hc.1]
  congr 1
  rcases hc.2 with h | h <;> omega

/-- A.e. the digits of `T t x` have ones with frequency `th`. -/
lemma ae_freq_T {t : ℕ → ℝ} (ht : Good t) (k : ℕ) (th : ℝ) (hth : ∀ i, k ≤ i → t i = th)
    (hth1 : th < 1) : ∀ᵐ x ∂U, Freq (digit (T t x)) th := by
  filter_upwards [ae_freq ht k th hth] with x hx
  have hz : ∀ n, ∃ i, n ≤ i ∧ bit t x i = 0 := by
    intro n
    by_contra h
    push_neg at h
    have h1 : ∀ i, bit t x (i + n) = 1 := fun i =>
      (bit_01 t x _).resolve_left (h _ (by omega))
    have : Freq (bit t x) 1 := by
      refine cesaro_shift _ n (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop 0] with m hm
      have : (m:ℝ) ≠ 0 := by positivity
      simp [h1, this]
    exact hth1.ne (tendsto_nhds_unique hx this)
  have : digit (T t x) = bit t x := funext fun i => digit_of_tsum (bit_01 t x) hz i
  rw [this]; exact hx

/-! ### Copies of `T` on the dyadic blocks near both ends -/

noncomputable def clamp (y : ℝ) : ℝ := max 0 (min y 1)

lemma clamp_mem (y : ℝ) : clamp y ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

lemma clamp_of_nonpos {y : ℝ} (h : y ≤ 0) : clamp y = 0 :=
  max_eq_left ((min_le_left _ _).trans h)
lemma clamp_of_one_le {y : ℝ} (h : 1 ≤ y) : clamp y = 1 := by
  unfold clamp; rw [min_eq_right h, max_eq_right zero_le_one]
lemma clamp_of_mem {y : ℝ} (h : y ∈ Icc (0:ℝ) 1) : clamp y = y := by
  unfold clamp; rw [min_eq_left h.2, max_eq_right h.1]

noncomputable def bump (t : ℕ → ℝ) (y : ℝ) : ℝ := T t (clamp y) - clamp y

lemma abs_bump_le_one (t : ℕ → ℝ) (y : ℝ) : |bump t y| ≤ 1 := by
  have h1 := T_mem t (clamp y)
  have h2 := clamp_mem y
  unfold bump; rw [abs_le]; exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

noncomputable def Sterm (t : ℕ → ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  (bump t (2 ^ (j + 2) * x - 1) - bump t (2 ^ (j + 2) * (1 - x) - 1)) / 2 ^ (j + 2)

noncomputable def S (t : ℕ → ℝ) (x : ℝ) : ℝ := x + ∑' j, Sterm t x j

lemma S_symm (t : ℕ → ℝ) (x : ℝ) : S t (1 - x) = 1 - S t x := by
  have : ∀ j, Sterm t (1 - x) j = - Sterm t x j := fun j => by
    unfold Sterm; rw [sub_sub_cancel]; ring
  unfold S; simp only [this, tsum_neg]; ring

lemma bump_zero {t : ℕ → ℝ} (ht : Good t) {y : ℝ} (h : y ≤ 0) : bump t y = 0 := by
  simp [bump, clamp_of_nonpos h, T_zero ht]
lemma bump_one {t : ℕ → ℝ} (ht : Good t) {y : ℝ} (h : 1 ≤ y) : bump t y = 0 := by
  simp [bump, clamp_of_one_le h, T_one ht]

/-- On the dyadic block `(2^-(j+2), 2^-(j+1)]` the map is a rescaled copy of `T`. -/
lemma S_block {t : ℕ → ℝ} (ht : Good t) {x : ℝ} (j : ℕ) (h1 : 1 < 2 ^ (j + 2) * x)
    (h2 : 2 ^ (j + 2) * x ≤ 2) :
    S t x = (1 + T t (2 ^ (j + 2) * x - 1)) / 2 ^ (j + 2) := by
  have hx : 0 < x := by
    by_contra h
    push_neg at h
    have : 2 ^ (j + 2) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hhalf : x ≤ 1/2 := by
    have : (4:ℝ) ≤ 2 ^ (j + 2) := by
      have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2 ≤ j + 2)
      norm_num at this ⊢; linarith
    nlinarith
  have hother : ∀ i, i ≠ j → Sterm t x i = 0 := by
    intro i hi
    have m : bump t (2 ^ (i + 2) * (1 - x) - 1) = 0 := by
      refine bump_one ht ?_
      have : (4:ℝ) ≤ 2 ^ (i + 2) := by
        have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2 ≤ i + 2)
        norm_num at this ⊢; linarith
      nlinarith
    have d : bump t (2 ^ (i + 2) * x - 1) = 0 := by
      rcases lt_or_gt_of_ne hi with h | h
      · refine bump_zero ht ?_
        have : (2:ℝ) ^ (i + 2) * 2 ≤ 2 ^ (j + 2) := by
          rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith [mul_le_mul_of_nonneg_right this hx.le]
      · refine bump_one ht ?_
        have : (2:ℝ) ^ (j + 2) * 2 ≤ 2 ^ (i + 2) := by
          rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith [mul_le_mul_of_nonneg_right this hx.le]
    simp [Sterm, m, d]
  have mj : bump t (2 ^ (j + 2) * (1 - x) - 1) = 0 := by
    refine bump_one ht ?_
    have : (4:ℝ) ≤ 2 ^ (j + 2) := by
      have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2 ≤ j + 2)
      norm_num at this ⊢; linarith
    nlinarith
  have hy : 2 ^ (j + 2) * x - 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  unfold S
  rw [tsum_eq_single j hother, Sterm, mj, sub_zero, bump, clamp_of_mem hy]
  field_simp
  ring

lemma exists_block {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 1/2) :
    ∃ j : ℕ, 1 < 2 ^ (j + 2) * x ∧ 2 ^ (j + 2) * x ≤ 2 := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := x⁻¹) (y := 2)
    (by rw [one_le_inv₀ hx]; linarith) (by norm_num)
  have hn : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    norm_num at hn2
    have : 2 ≤ x⁻¹ := by rw [le_inv_comm₀ two_pos hx]; linarith
    linarith
  refine ⟨n - 1, ?_⟩
  have e : n - 1 + 2 = n + 1 := by omega
  rw [e]
  have a := mul_le_mul_of_nonneg_right hn1 hx.le
  have b := mul_lt_mul_of_pos_right hn2 hx
  rw [inv_mul_cancel₀ hx.ne'] at a b
  rw [pow_succ] at b ⊢
  constructor <;> linarith

lemma S_zero {t : ℕ → ℝ} (ht : Good t) : S t 0 = 0 := by
  have : ∀ j, Sterm t 0 j = 0 := fun j => by
    have h1 : bump t (2 ^ (j + 2) * 0 - 1) = 0 := bump_zero ht (by norm_num)
    have h2 : bump t (2 ^ (j + 2) * (1 - 0) - 1) = 0 := by
      refine bump_one ht ?_
      have : (2:ℝ) ≤ 2 ^ (j + 2) := by
        have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ j + 2)
        simpa using this
      linarith
    unfold Sterm; rw [h1, h2]; simp
  simp [S, this]

/-- If the first `k` digits are fair coins then `T` moves no point by more than `2^-k`. -/
lemma abs_T_sub_le {t : ℕ → ℝ} (ht : Good t) (k : ℕ) (hk : ∀ i < k, t i = 1/2) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : |T t x - x| ≤ (1/2) ^ k := by
  induction k generalizing t x with
  | zero =>
    have := T_mem t x
    rw [pow_zero, abs_le]; exact ⟨by linarith [this.1, hx.2], by linarith [this.2, hx.1]⟩
  | succ k ih =>
    have h0 := hk 0 (by omega)
    have hg : Good fun j => t (j + 1) := fun j => ht (j + 1)
    have hs := step_mem (ht.pos 0) (ht.lt_one 0) hx
    have hrec : T t x = (bit t x 0 + T (fun j => t (j + 1)) (step (t 0) x)) / 2 := by
      have e := digits_split (bit_nonneg t x) (bit_le_one t x) 1
      unfold T
      rw [e]
      simp only [Finset.sum_range_one, zero_add, pow_one, bit_succ]
      ring
    have hx2 : x = (bit t x 0 + step (t 0) x) / 2 := by
      unfold bit step
      simp only [iter, h0]
      split_ifs <;> ring
    have := ih hg (fun i hi => hk (i + 1) (by omega)) hs
    have e : T t x - x = (T (fun j => t (j + 1)) (step (t 0) x) - step (t 0) x) / 2 := by
      rw [hrec]; conv_lhs => arg 2; rw [hx2]
      ring
    rw [e, abs_div, abs_two, pow_succ]
    linarith

lemma abs_S_sub_le {t : ℕ → ℝ} (ht : Good t) (k : ℕ) (hk : ∀ i < k, t i = 1/2) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : |S t x - x| ≤ (1/2) ^ k * min x (1 - x) := by
  have half : ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → |S t x - x| ≤ (1/2) ^ k * x := by
    intro x h0 h2
    rcases h0.eq_or_lt with h | h
    · subst h; simp [S_zero ht]
    obtain ⟨j, a, b⟩ := exists_block h h2
    have hy : 2 ^ (j + 2) * x - 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hT := abs_T_sub_le ht k hk hy
    have hp : (0:ℝ) < 2 ^ (j + 2) := by positivity
    have e : S t x - x = (T t (2 ^ (j + 2) * x - 1) - (2 ^ (j + 2) * x - 1)) / 2 ^ (j + 2) := by
      rw [S_block ht j a b]; field_simp; ring
    rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine hT.trans ?_
    have : (0:ℝ) ≤ (1/2) ^ k := by positivity
    nlinarith
  rcases le_total x (1/2) with h | h
  · rw [min_eq_left (by linarith)]; exact half x hx.1 h
  · rw [min_eq_right (by linarith)]
    have := half (1 - x) (by linarith [hx.2]) (by linarith)
    rw [S_symm] at this
    rwa [show S t x - x = -(1 - S t x - (1 - x)) by ring, abs_neg]

lemma continuous_S {α : Type*} [TopologicalSpace α] (t : α → ℕ → ℝ) (ht : ∀ a, Good (t a))
    (htc : ∀ i, Continuous fun a => t a i) (x : α → ℝ) (hx : Continuous x) :
    Continuous fun a => S (t a) (x a) := by
  have hb : ∀ y : α → ℝ, Continuous y → Continuous fun a => bump (t a) (y a) := by
    intro y hy
    exact (continuous_T t ht htc (fun a => clamp (y a)) (continuous_clamp.comp hy)
      (fun a => clamp_mem _)).sub (continuous_clamp.comp hy)
  refine hx.add (continuous_tsum (u := fun j => 2 * (1 / 2 ^ (j + 1))) (fun j => ?_)
    (hasSum_half.summable.mul_left 2) fun j a => ?_)
  · unfold Sterm
    exact ((hb _ (by fun_prop)).sub (hb _ (by fun_prop))).div_const _
  · unfold Sterm
    have h1 := abs_bump_le_one (t a) (2 ^ (j + 2) * x a - 1)
    have h2 := abs_bump_le_one (t a) (2 ^ (j + 2) * (1 - x a) - 1)
    have hp : (0:ℝ) < 2 ^ (j + 1) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ (j + 2))]
    have e : 2 * (1 / (2:ℝ) ^ (j + 1)) = 4 / 2 ^ (j + 2) := by rw [pow_succ 2 (j+1)]; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := abs_sub (bump (t a) (2 ^ (j + 2) * x a - 1)) (bump (t a) (2 ^ (j + 2) * (1 - x a) - 1))
    linarith

/-- Reading `th` off a number in `(0,1)`. -/
noncomputable def freqOf (y : ℝ) : ℝ :=
  limsup (fun n : ℕ => (∑ i ∈ Finset.range n, digit (if y ≤ 1/2 then y else 1 - y) i) / n) atTop

lemma measurable_freqOf : Measurable freqOf := by
  unfold freqOf
  refine Measurable.limsup fun n => ?_
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
  exact (measurable_digit i).comp (Measurable.ite measurableSet_Iic measurable_id (by fun_prop))

lemma freq_prefix (j : ℕ) {w c : ℝ} (h : Freq (digit w) c) (hw : w ∈ Icc (0:ℝ) 1) :
    Freq (digit ((1 + w) / 2 ^ j)) c := by
  refine cesaro_shift _ j (h.congr fun n => ?_)
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (2:ℝ) ^ (i + j + 1) * ((1 + w) / 2 ^ j) = 2 ^ (i + 1) * w + ((2 ^ (i+1) : ℤ) : ℝ) := by
    rw [show i + j + 1 = (i + 1) + j by omega, pow_add]; push_cast; field_simp; ring
  unfold digit
  rw [e, Int.floor_add_intCast]
  congr 1
  rw [pow_succ]
  omega

/-- For a.e. `x`, `S t x` lies in `(0,1)` and the frequency `th` can be read off it. -/
lemma ae_freqOf_S {t : ℕ → ℝ} (ht : Good t) (k : ℕ) (th : ℝ) (hth : ∀ i, k ≤ i → t i = th)
    (hth1 : th < 1) (hk : ∀ i < 1, t i = 1/2) : ∀ᵐ x ∂U, freqOf (S t x) = th := by
  have hT := ae_freq_T ht k th hth hth1
  rw [U, ae_restrict_iff' measurableSet_Ioc, ae_iff] at hT
  set N := {a : ℝ | ¬(a ∈ Ioc (0:ℝ) 1 → Freq (digit (T t a)) th)} with hN
  set M : Set ℝ := ⋃ j : ℕ, (fun x => 2 ^ (j + 2) * x + (-1)) ⁻¹' N with hM
  have hM0 : volume M = 0 := by
    refine measure_iUnion_null fun j => ?_
    have : (fun x : ℝ => 2 ^ (j + 2) * x + (-1)) ⁻¹' N =
        (fun x => 2 ^ (j+2) * x) ⁻¹' ((fun y => y + (-1)) ⁻¹' N) := rfl
    rw [this, Real.volume_preimage_mul_left (by positivity), measure_preimage_add_right, hT, mul_zero]
  have hM1 : volume ((fun x : ℝ => 1 - x) ⁻¹' M) = 0 :=
    (Measure.measurePreserving_sub_left volume (1:ℝ)).quasiMeasurePreserving.preimage_null hM0
  have half : ∀ x : ℝ, 0 < x → x ≤ 1/2 → x ∉ M → ∃ y, S t x = y ∧ 0 < y ∧ y ≤ 1/2 ∧
      Freq (digit y) th := by
    intro x h0 h2 hxM
    obtain ⟨j, a, b⟩ := exists_block h0 h2
    have hz : 2 ^ (j + 2) * x - 1 ∈ Ioc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hfr : Freq (digit (T t (2 ^ (j + 2) * x - 1))) th := by
      by_contra h
      exact hxM (mem_iUnion.2 ⟨j, fun h' => h (h' hz)⟩)
    have hw := T_mem t (2 ^ (j + 2) * x - 1)
    have hp : (0:ℝ) < 2 ^ (j + 2) := by positivity
    have h4 : (4:ℝ) ≤ 2 ^ (j + 2) := by
      have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2 ≤ j + 2)
      norm_num at this ⊢; linarith
    refine ⟨_, S_block ht j a b, div_pos (by linarith [hw.1]) hp, ?_, freq_prefix _ hfr hw⟩
    rw [div_le_iff₀ hp]; linarith [hw.2]
  rw [U, ae_restrict_iff' measurableSet_Ioc]
  have h1 : ∀ᵐ x : ℝ, x ∉ M := measure_eq_zero_iff_ae_notMem.1 hM0
  have h2 : ∀ᵐ x : ℝ, x ∉ (fun x : ℝ => 1 - x) ⁻¹' M := measure_eq_zero_iff_ae_notMem.1 hM1
  have h3 : ∀ᵐ x : ℝ, x ≠ 1 := measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := 1))
  have h4 : ∀ᵐ x : ℝ, x ≠ 1/2 := measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := 1/2))
  filter_upwards [h1, h2, h3, h4] with x a b c d hx
  have c' : x < 1 := lt_of_le_of_ne hx.2 c
  have read : ∀ y, (if S t x ≤ 1/2 then S t x else 1 - S t x) = y → Freq (digit y) th →
      freqOf (S t x) = th := by
    intro y hy hf
    unfold freqOf
    rw [hy]
    exact Tendsto.limsup_eq hf
  rcases le_or_gt x (1/2) with h | h
  · obtain ⟨y, e, _, y2, hf⟩ := half x hx.1 h a
    exact read y (by rw [e, if_pos y2]) hf
  · have hlt : 1 - x < 1/2 := by linarith
    obtain ⟨y, e, y0, y2, hf⟩ := half (1 - x) (by linarith) hlt.le b
    rw [S_symm] at e
    refine read y ?_ hf
    have hS : S t x = 1 - y := by linarith
    have : y ≠ 1/2 := by
      intro hy
      obtain ⟨j, a1, b1⟩ := exists_block (by linarith : 0 < 1 - x) hlt.le
      have hp : (4:ℝ) ≤ 2 ^ (j + 2) := by
        have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2 ≤ j + 2)
        norm_num at this ⊢; linarith
      have hbl := S_block ht j a1 b1
      rw [S_symm, e, hy, eq_div_iff (by positivity)] at hbl
      have hw := T_mem t (2 ^ (j + 2) * (1 - x) - 1)
      have hp4 : (2:ℝ) ^ (j+2) = 4 := by linarith [hw.2]
      have hw1 : T t (2 ^ (j + 2) * (1 - x) - 1) = 1 := by rw [hp4] at hbl ⊢; linarith
      have hz : 2 ^ (j + 2) * (1 - x) - 1 = 1 := by
        have hfr : Freq (digit (T t (2 ^ (j + 2) * (1 - x) - 1))) th := by
          by_contra hh
          exact b (mem_iUnion.2 ⟨j, fun h' => hh (h' ⟨by linarith, by linarith⟩)⟩)
        exfalso
        rw [hw1] at hfr
        have d1 : ∀ i, digit 1 i = 0 := fun i => by
          have : ⌊(2:ℝ) ^ (i+1) * 1⌋ = 2 ^ (i+1) := by
            rw [mul_one]; exact_mod_cast Int.floor_intCast (R := ℝ) (2 ^ (i+1))
          unfold digit; rw [this]; simp [pow_succ]
        have h0 : Freq (digit 1) 0 := by
          refine tendsto_const_nhds.congr fun n => ?_
          simp [d1]
        have : th = 0 := tendsto_nhds_unique hfr h0
        have := ht.pos k
        rw [hth k le_rfl] at this
        linarith
      rw [hp4] at hz
      linarith
    have y2' : y < 1/2 := lt_of_le_of_ne y2 this
    rw [hS, if_neg (by linarith)]; ring

/-! ## Claim (B), part 2: the fold on one cell -/

attribute [irreducible] S T

/-- A sign change of a function strictly increasing on a bracket: the root depends continuously. -/
lemma root_continuous {X : Type*} [TopologicalSpace X] (F : X → ℝ → ℝ)
    (hF : Continuous fun z : X × ℝ => F z.1 z.2) (lo hi : X → ℝ) (hlo : Continuous lo)
    (hhi : Continuous hi) (hle : ∀ x, lo x ≤ hi x)
    (hmono : ∀ x, StrictMonoOn (F x) (Icc (lo x) (hi x)))
    (h0 : ∀ x, F x (lo x) ≤ 0) (h1 : ∀ x, 0 ≤ F x (hi x)) :
    ∃ r : X → ℝ, Continuous r ∧ ∀ x, r x ∈ Icc (lo x) (hi x) ∧ F x (r x) = 0 := by
  have hex : ∀ x, ∃ r, r ∈ Icc (lo x) (hi x) ∧ F x r = 0 := by
    intro x
    have hc : Continuous (F x) := hF.comp (by fun_prop : Continuous fun a : ℝ => (x, a))
    exact intermediate_value_Icc (hle x) hc.continuousOn ⟨h0 x, h1 x⟩
  choose r hr hr0 using hex
  refine ⟨r, ?_, fun x => ⟨hr x, hr0 x⟩⟩
  rw [continuous_iff_continuousAt]
  intro x0
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge b (lo x0) with h | h
    · filter_upwards [hlo.continuousAt.eventually (lt_mem_nhds h)] with x hx
      exact hx.trans_le (hr x).1
    · set s : X → ℝ := fun x => max (lo x) (min b (hi x)) with hs
      have hsc : Continuous s := by unfold s; fun_prop
      have hsm : ∀ x, s x ∈ Icc (lo x) (hi x) := fun x =>
        ⟨le_max_left _ _, max_le (hle x) (min_le_right _ _)⟩
      have hs0 : s x0 = b := by
        unfold s; rw [min_eq_left (hb.le.trans (hr x0).2), max_eq_right h]
      have hneg : F x0 (s x0) < 0 := by
        rw [← hr0 x0]; exact hmono x0 (hsm x0) (hr x0) (hs0 ▸ hb)
      have hcont : Continuous fun x => F x (s x) := hF.comp (by fun_prop : Continuous fun x => (x, s x))
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hneg)] with x hx
      have h2 : s x < r x := by
        rw [← hr0 x] at hx
        exact (hmono x).lt_iff_lt (hsm x) (hr x) |>.1 hx
      refine lt_of_le_of_lt ?_ h2
      rcases le_total b (hi x) with h' | h'
      · unfold s; rw [min_eq_left h']; exact le_max_right _ _
      · exfalso
        have : s x = hi x := by unfold s; rw [min_eq_right h', max_eq_right (hle x)]
        linarith [(hr x).2]
  · rcases lt_or_ge (hi x0) b with h | h
    · filter_upwards [hhi.continuousAt.eventually (gt_mem_nhds h)] with x hx
      exact (hr x).2.trans_lt hx
    · set s : X → ℝ := fun x => min (hi x) (max b (lo x)) with hs
      have hsc : Continuous s := by unfold s; fun_prop
      have hsm : ∀ x, s x ∈ Icc (lo x) (hi x) := fun x =>
        ⟨le_min (hle x) (le_max_right _ _), min_le_left _ _⟩
      have hs0 : s x0 = b := by
        unfold s; rw [max_eq_left ((hr x0).1.trans hb.le), min_eq_right h]
      have hpos : 0 < F x0 (s x0) := by
        rw [← hr0 x0]; exact hmono x0 (hr x0) (hsm x0) (hs0 ▸ hb)
      have hcont : Continuous fun x => F x (s x) := hF.comp (by fun_prop : Continuous fun x => (x, s x))
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hpos)] with x hx
      have h2 : r x < s x := by
        rw [← hr0 x] at hx
        exact (hmono x).lt_iff_lt (hr x) (hsm x) |>.1 hx
      refine lt_of_lt_of_le h2 ?_
      rcases le_total (lo x) b with h' | h'
      · unfold s; rw [max_eq_left h']; exact min_le_right _ _
      · exfalso
        have : s x = lo x := by unfold s; rw [max_eq_right h', min_eq_right (hle x)]
        linarith [(hr x).1]

/-- One rescaled cell: `Q l` is the quantile function of the value (given mix `l`), with slope in
`[m l, M l]`; `n l` is the number of fair binary digits of the price code. -/
structure Cell where
  Q : ℝ → ℝ → ℝ
  m : ℝ → ℝ
  M : ℝ → ℝ
  n : ℝ → ℝ
  th : ℝ → ℝ
  Qc : Continuous fun z : ℝ × ℝ => Q z.1 z.2
  mc : Continuous m
  Mc : Continuous M
  nc : Continuous n
  thc : Continuous th
  Q0 : ∀ l, Q l 0 = 0
  Q1 : ∀ l, Q l 1 = 1
  m0 : ∀ l, 0 < m l
  m1 : ∀ l, m l ≤ 1
  M1 : ∀ l, 1 ≤ M l
  Qd : ∀ l u, ∃ d, HasDerivAt (Q l) d u ∧ m l ≤ d ∧ d ≤ M l
  th_mem : ∀ l, th l ∈ Ioo (1/4 : ℝ) (3/4)
  n1 : ∀ l, 1 ≤ n l
  small : ∀ l, (1/2 : ℝ) ^ ⌊n l⌋₊ ≤ (m l) ^ 3 / (8400 * (M l) ^ 2)

namespace Cell
variable (c : Cell)

lemma Q_cont (l : ℝ) : Continuous (c.Q l) := c.Qc.comp (by fun_prop : Continuous fun u : ℝ => (l, u))

lemma Q_slope (l : ℝ) {x y : ℝ} (h : x ≤ y) :
    c.m l * (y - x) ≤ c.Q l y - c.Q l x ∧ c.Q l y - c.Q l x ≤ c.M l * (y - x) := by
  choose d hd h1 h2 using c.Qd l
  have hdiff : Differentiable ℝ (c.Q l) := fun u => (hd u).differentiableAt
  constructor
  · exact mul_sub_le_image_sub_of_le_deriv hdiff (fun u => by rw [(hd u).deriv]; exact h1 u) h
  · exact image_sub_le_mul_sub_of_deriv_le hdiff (fun u => by rw [(hd u).deriv]; exact h2 u) h

lemma Q_mono (l : ℝ) : StrictMono (c.Q l) := fun x y h => by
  have := (c.Q_slope l h.le).1
  have := mul_pos (c.m0 l) (sub_pos.2 h)
  linarith

noncomputable def k (l : ℝ) : ℝ := Real.sqrt (c.m l / c.M l)
lemma M0 (l : ℝ) : 0 < c.M l := lt_of_lt_of_le one_pos (c.M1 l)
lemma k_pos (l : ℝ) : 0 < c.k l := Real.sqrt_pos.2 (div_pos (c.m0 l) (c.M0 l))
lemma k_le (l : ℝ) : c.k l ≤ 1 := by
  unfold k
  rw [Real.sqrt_le_one, div_le_one (c.M0 l)]
  exact (c.m1 l).trans (c.M1 l)
lemma k_sq (l : ℝ) : c.k l ^ 2 * c.M l = c.m l := by
  unfold k
  rw [Real.sq_sqrt (div_nonneg (c.m0 l).le (c.M0 l).le), div_mul_cancel₀ _ (c.M0 l).ne']
lemma k_cont : Continuous c.k := (c.mc.div c.Mc fun l => (c.M0 l).ne').sqrt

noncomputable def w1 (l q : ℝ) := (1 - q) * (1 - c.k l * q / 2)
noncomputable def w2 (l q : ℝ) := c.k l * q * (1 - q)
noncomputable def w3 (l q : ℝ) := q * (1 - c.k l * (1 - q) / 2)
noncomputable def al (l : ℝ) := 1/2 - c.k l / 12
noncomputable def be (l : ℝ) := 1/2 + c.k l / 12
noncomputable def A0 (l q : ℝ) := q - q ^ 2 / 2 - c.k l * (q ^ 2 / 4 - q ^ 3 / 6)
noncomputable def B (l q : ℝ) := c.be l - c.k l * (q ^ 2 / 2 - q ^ 3 / 3)
noncomputable def p0 (l q : ℝ) := c.w1 l q * c.Q l (c.A0 l q) + c.w2 l q * c.Q l (c.B l q) +
  c.w3 l q * c.Q l (c.B l q + q - c.A0 l q)

lemma w_sum (l q : ℝ) : c.w1 l q + c.w2 l q + c.w3 l q = 1 := by unfold w1 w2 w3; ring

section Bounds
variable (l : ℝ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
include hq

lemma w_bounds : (1 - q) / 2 ≤ c.w1 l q ∧ 0 ≤ c.w2 l q ∧ c.w2 l q ≤ c.k l / 4 ∧
    q / 2 ≤ c.w3 l q := by
  have h0 := (c.k_pos l).le
  have h1 := c.k_le l
  have q0 := hq.1
  have q1 : (0:ℝ) ≤ 1 - q := by linarith [hq.2]
  have a : c.k l * q ≤ 1 := by nlinarith
  have b : c.k l * (1 - q) ≤ 1 := by nlinarith
  refine ⟨?_, by unfold w2; positivity, ?_, ?_⟩
  · unfold w1; nlinarith
  · unfold w2
    have : q * (1 - q) ≤ 1/4 := by nlinarith [sq_nonneg (q - 1/2)]
    nlinarith
  · unfold w3; nlinarith

lemma AB_mem : 0 ≤ c.A0 l q ∧ c.A0 l q ≤ c.al l ∧ c.al l ≤ c.B l q ∧ c.B l q ≤ c.be l ∧
    c.be l ≤ c.B l q + q - c.A0 l q ∧ c.B l q + q - c.A0 l q ≤ 1 ∧
    c.B l q + q - 2 * c.A0 l q = c.be l - q * (1 - q) := by
  have h0 := (c.k_pos l).le
  have h1 := c.k_le l
  have q0 := hq.1
  have q1 : (0:ℝ) ≤ 1 - q := by linarith [hq.2]
  have s1 : 0 ≤ q ^ 2 / 2 - q ^ 3 / 3 := by nlinarith [mul_nonneg (sq_nonneg q) q1]
  have s2 : 0 ≤ q ^ 2 / 4 - q ^ 3 / 6 := by nlinarith [mul_nonneg (sq_nonneg q) q1]
  have s3 : q ^ 2 / 2 - q ^ 3 / 3 ≤ 1/6 := by
    nlinarith [mul_nonneg (sq_nonneg (1 - q)) (by linarith : (0:ℝ) ≤ 1 + 2 * q)]
  have s4 : q ^ 2 / 4 - q ^ 3 / 6 ≤ 1/12 := by linarith
  have a1 : c.k l * (q ^ 2 / 4 - q ^ 3 / 6) ≤ q ^ 2 / 4 - q ^ 3 / 6 := mul_le_of_le_one_left s2 h1
  have a2 : c.k l * (q ^ 2 / 4 - q ^ 3 / 6) ≤ c.k l / 12 := by nlinarith
  have a3 : c.k l * (q ^ 2 / 2 - q ^ 3 / 3) ≤ c.k l / 6 := by nlinarith
  have a4 := mul_nonneg h0 s1
  have a5 := mul_nonneg h0 s2
  have hA0 : 0 ≤ c.A0 l q := by
    unfold A0; nlinarith [mul_nonneg (sq_nonneg q) q1, mul_nonneg q0 q1]
  have hC : c.B l q + q - c.A0 l q = c.be l + q ^ 2 / 2 - c.k l * (q ^ 2 / 4 - q ^ 3 / 6) := by
    unfold B A0; ring
  have hsq : q ^ 2 ≤ 1 := by nlinarith
  refine ⟨hA0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- A0 is increasing to al
    have key : c.al l - c.A0 l q =
        (1 - q) ^ 2 / 2 - c.k l * ((1 - q) ^ 2 * (1 + 2 * q) / 12) := by unfold al A0; ring
    have : c.k l * ((1 - q) ^ 2 * (1 + 2 * q) / 12) ≤ (1 - q) ^ 2 * (1 + 2 * q) / 12 :=
      mul_le_of_le_one_left (by positivity) h1
    have : (1 - q) ^ 2 * (1 + 2 * q) / 12 ≤ (1 - q) ^ 2 / 2 := by
      nlinarith [mul_nonneg (sq_nonneg (1 - q)) q1]
    linarith
  · unfold al B be; linarith
  · unfold B; linarith
  · rw [hC]; nlinarith
  · rw [hC]; unfold be
    have e : 1 - (1/2 + c.k l / 12 + q ^ 2 / 2 - c.k l * (q ^ 2 / 4 - q ^ 3 / 6)) =
        (1 - q) * ((1 + q) / 2 - c.k l * ((1 - q) * (1 + 2 * q) / 12)) := by ring
    have h2 : c.k l * ((1 - q) * (1 + 2 * q) / 12) ≤ (1 - q) * (1 + 2 * q) / 12 :=
      mul_le_of_le_one_left (div_nonneg (mul_nonneg q1 (by linarith)) (by norm_num)) h1
    have h3 : (1 - q) * (1 + 2 * q) / 12 ≤ (1 + q) / 2 := by nlinarith [sq_nonneg q]
    have := mul_nonneg q1 (show 0 ≤ (1 + q) / 2 - c.k l * ((1 - q) * (1 + 2 * q) / 12) by linarith)
    linarith
  · unfold B A0; ring

lemma al_be : 1/4 ≤ c.al l ∧ c.al l < c.be l ∧ c.be l ≤ 3/4 := by
  have h0 := c.k_pos l
  have h1 := c.k_le l
  unfold al be; exact ⟨by linarith, by linarith, by linarith⟩

/-- Values of the fold at the base point. -/
lemma x_bounds : c.Q l (c.A0 l q) ≤ c.Q l (c.B l q) ∧
    c.Q l (c.B l q) ≤ c.Q l (c.B l q + q - c.A0 l q) ∧
    c.m l / 4 ≤ c.Q l (c.B l q + q - c.A0 l q) - c.Q l (c.A0 l q) ∧
    0 ≤ c.Q l (c.A0 l q) ∧ c.Q l (c.B l q + q - c.A0 l q) ≤ 1 := by
  obtain ⟨a, b, b', d, e, f, g⟩ := c.AB_mem l hq
  have hmono := (c.Q_mono l).monotone
  refine ⟨hmono (b.trans b'), hmono (d.trans e), ?_, ?_, ?_⟩
  · have h14 : 1/4 ≤ c.B l q + q - c.A0 l q - c.A0 l q := by
      have : q * (1 - q) ≤ 1/4 := by nlinarith [sq_nonneg (q - 1/2)]
      have : 1/2 ≤ c.be l := by unfold be; linarith [c.k_pos l]
      linarith
    have := (c.Q_slope l (x := c.A0 l q) (y := c.B l q + q - c.A0 l q) (by linarith)).1
    have := mul_le_mul_of_nonneg_left h14 (c.m0 l).le
    linarith
  · rw [← c.Q0 l]; exact hmono a
  · rw [← c.Q1 l]; exact hmono f

lemma p0_mem : c.p0 l q ∈ Icc (0:ℝ) 1 := by
  obtain ⟨a, b, -, d, e⟩ := c.x_bounds l hq
  obtain ⟨u, v, -, w⟩ := c.w_bounds l hq
  have s := c.w_sum l q
  have u' : 0 ≤ c.w1 l q := le_trans (by linarith [hq.2]) u
  have w' : 0 ≤ c.w3 l q := le_trans (by linarith [hq.1]) w
  unfold p0
  constructor
  · have := mul_nonneg u' d
    have := mul_nonneg v (d.trans a)
    have := mul_nonneg w' (d.trans (a.trans b))
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (a.trans (b.trans e)) u'
    have h2 := mul_le_mul_of_nonneg_left (b.trans e) v
    have h3 := mul_le_mul_of_nonneg_left e w'
    linarith

end Bounds

noncomputable def p0' (l q : ℝ) (d1 d2 d3 : ℝ) : ℝ :=
  (-1 - c.k l / 2 + c.k l * q) * (c.Q l (c.A0 l q) - c.Q l (c.B l q)) +
  (1 - c.k l / 2 + c.k l * q) * (c.Q l (c.B l q + q - c.A0 l q) - c.Q l (c.B l q)) +
  d1 * c.w1 l q ^ 2 - d2 * c.w2 l q ^ 2 + d3 * c.w3 l q ^ 2

lemma hasDeriv_A0 (l q : ℝ) : HasDerivAt (c.A0 l) (c.w1 l q) q := by
  have h := ((hasDerivAt_id q).sub ((hasDerivAt_pow 2 q).div_const 2)).sub
    ((((hasDerivAt_pow 2 q).div_const 4).sub ((hasDerivAt_pow 3 q).div_const 6)).const_mul (c.k l))
  refine h.congr_deriv ?_
  unfold w1; push_cast; ring

lemma hasDeriv_B (l q : ℝ) : HasDerivAt (c.B l) (-c.w2 l q) q := by
  have h := ((((hasDerivAt_pow 2 q).div_const 2).sub ((hasDerivAt_pow 3 q).div_const 3)).const_mul
    (c.k l)).const_sub (c.be l)
  refine h.congr_deriv ?_
  unfold w2; push_cast; ring

lemma hasDeriv_C0 (l q : ℝ) : HasDerivAt (fun q => c.B l q + q - c.A0 l q) (c.w3 l q) q := by
  refine (((c.hasDeriv_B l q).add (hasDerivAt_id q)).sub (c.hasDeriv_A0 l q)).congr_deriv ?_
  linarith [c.w_sum l q]

lemma p0_deriv (l q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    ∃ d, HasDerivAt (c.p0 l) d q ∧ c.m l / 5 ≤ d ∧ d ≤ 3 + c.M l := by
  obtain ⟨d1, h1, a1, b1⟩ := c.Qd l (c.A0 l q)
  obtain ⟨d2, h2, a2, b2⟩ := c.Qd l (c.B l q)
  obtain ⟨d3, h3, a3, b3⟩ := c.Qd l (c.B l q + q - c.A0 l q)
  have hw1 : HasDerivAt (c.w1 l) (-1 - c.k l / 2 + c.k l * q) q := by
    have h := ((hasDerivAt_id q).const_sub 1).mul
      ((((hasDerivAt_id q).const_mul (c.k l)).div_const 2).const_sub 1)
    refine h.congr_deriv ?_
    simp; ring
  have hw3 : HasDerivAt (c.w3 l) (1 - c.k l / 2 + c.k l * q) q := by
    have h := (hasDerivAt_id q).mul
      (((((hasDerivAt_id q).const_sub 1).const_mul (c.k l)).div_const 2).const_sub 1)
    refine h.congr_deriv ?_
    simp; ring
  have hw2 : HasDerivAt (c.w2 l) (-(-1 - c.k l / 2 + c.k l * q) - (1 - c.k l / 2 + c.k l * q)) q := by
    have : c.w2 l = fun q => 1 - c.w1 l q - c.w3 l q := by
      funext q; linarith [c.w_sum l q]
    rw [this]
    exact ((hw1.const_sub 1).sub hw3)
  have hA : HasDerivAt (fun x => c.Q l (c.A0 l x)) (d1 * c.w1 l q) q :=
    HasDerivAt.comp (h₂ := c.Q l) q h1 (c.hasDeriv_A0 l q)
  have hB : HasDerivAt (fun x => c.Q l (c.B l x)) (d2 * -c.w2 l q) q :=
    HasDerivAt.comp (h₂ := c.Q l) q h2 (c.hasDeriv_B l q)
  have hC : HasDerivAt (fun x => c.Q l (c.B l x + x - c.A0 l x)) (d3 * c.w3 l q) q :=
    HasDerivAt.comp (h₂ := c.Q l) q h3 (c.hasDeriv_C0 l q)
  have h := ((hw1.mul hA).add (hw2.mul hB)).add (hw3.mul hC)
  refine ⟨c.p0' l q d1 d2 d3, ?_, ?_⟩
  · have e : c.p0' l q d1 d2 d3 =
        (-1 - c.k l / 2 + c.k l * q) * c.Q l (c.A0 l q) + c.w1 l q * (d1 * c.w1 l q) +
        ((-(-1 - c.k l / 2 + c.k l * q) - (1 - c.k l / 2 + c.k l * q)) * c.Q l (c.B l q) +
          c.w2 l q * (d2 * -c.w2 l q)) +
        ((1 - c.k l / 2 + c.k l * q) * c.Q l (c.B l q + q - c.A0 l q) +
          c.w3 l q * (d3 * c.w3 l q)) := by unfold p0'; ring
    rw [e]
    exact h
  obtain ⟨x12, x23, -, x1, x3⟩ := c.x_bounds l hq
  obtain ⟨u, v, v', w⟩ := c.w_bounds l hq
  have k0 := (c.k_pos l).le
  have k1 := c.k_le l
  have kq : c.k l * q ≤ c.k l := mul_le_of_le_one_right k0 hq.2
  have kq0 : 0 ≤ c.k l * q := mul_nonneg k0 hq.1
  have s := c.w_sum l q
  have hm0 := c.m0 l
  have hM := c.M1 l
  have w10 : 0 ≤ c.w1 l q := le_trans (by linarith [hq.2]) u
  have w30 : 0 ≤ c.w3 l q := le_trans (by linarith [hq.1]) w
  have t1 : 0 ≤ (-1 - c.k l / 2 + c.k l * q) * (c.Q l (c.A0 l q) - c.Q l (c.B l q)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have t1' : (-1 - c.k l / 2 + c.k l * q) * (c.Q l (c.A0 l q) - c.Q l (c.B l q)) ≤ 3/2 := by
    have := mul_le_mul (show -(-1 - c.k l / 2 + c.k l * q) ≤ 3/2 by linarith)
      (show -(c.Q l (c.A0 l q) - c.Q l (c.B l q)) ≤ 1 by linarith) (by linarith) (by norm_num)
    rw [neg_mul_neg] at this; linarith
  have t2 : 0 ≤ (1 - c.k l / 2 + c.k l * q) * (c.Q l (c.B l q + q - c.A0 l q) - c.Q l (c.B l q)) :=
    mul_nonneg (by linarith) (by linarith)
  have t2' : (1 - c.k l / 2 + c.k l * q) * (c.Q l (c.B l q + q - c.A0 l q) - c.Q l (c.B l q))
      ≤ 3/2 := by
    have := mul_le_mul (show (1 - c.k l / 2 + c.k l * q) ≤ 3/2 by linarith)
      (show c.Q l (c.B l q + q - c.A0 l q) - c.Q l (c.B l q) ≤ 1 by linarith) (by linarith)
      (by norm_num)
    linarith
  have hw2sq : c.w2 l q ^ 2 * c.M l ≤ c.m l / 16 := by
    have h := pow_le_pow_left₀ v v' 2
    have := mul_le_mul_of_nonneg_right h (c.M0 l).le
    have e : (c.k l / 4) ^ 2 * c.M l = c.m l / 16 := by rw [← c.k_sq l]; ring
    linarith
  have hsum : 9/32 ≤ c.w1 l q ^ 2 + c.w3 l q ^ 2 := by
    have : 3/4 ≤ c.w1 l q + c.w3 l q := by linarith
    nlinarith [sq_nonneg (c.w1 l q - c.w3 l q)]
  have y1 := mul_le_mul_of_nonneg_right a1 (sq_nonneg (c.w1 l q))
  have y3 := mul_le_mul_of_nonneg_right a3 (sq_nonneg (c.w3 l q))
  have y2 := mul_le_mul_of_nonneg_right b2 (sq_nonneg (c.w2 l q))
  have z1 := mul_le_mul_of_nonneg_right b1 (sq_nonneg (c.w1 l q))
  have z3 := mul_le_mul_of_nonneg_right b3 (sq_nonneg (c.w3 l q))
  have z2 := mul_nonneg (le_trans hm0.le a2) (sq_nonneg (c.w2 l q))
  have msum := mul_le_mul_of_nonneg_left hsum hm0.le
  have w13 : c.w1 l q ^ 2 + c.w3 l q ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg w10 w30]
  have Msum := mul_le_mul_of_nonneg_left w13 (c.M0 l).le
  unfold p0'
  constructor
  · linarith
  · linarith

lemma p0_zero (l : ℝ) : c.p0 l 0 = 0 := by
  have h1 : c.A0 l 0 = 0 := by simp [A0]
  simp [p0, w1, w2, w3, h1, c.Q0]

lemma al_end (l : ℝ) : c.A0 l 1 = c.al l ∧ c.B l 1 = c.al l := by
  unfold A0 B al be; constructor <;> ring

lemma p0_one (l : ℝ) : c.p0 l 1 = 1 := by
  have h1 : c.B l 1 + 1 - c.A0 l 1 = 1 := by
    rw [(c.al_end l).1, (c.al_end l).2]; ring
  unfold p0
  rw [h1]
  simp [w1, w2, w3, c.Q1]

lemma p0_slope (l : ℝ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h : x ≤ y) :
    c.m l / 5 * (y - x) ≤ c.p0 l y - c.p0 l x ∧ c.p0 l y - c.p0 l x ≤ (3 + c.M l) * (y - x) := by
  choose! d hd h1 h2 using c.p0_deriv l
  have hcont : ContinuousOn (c.p0 l) (Icc 0 1) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (c.p0 l) (interior (Icc 0 1)) := fun u hu =>
    (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
  constructor
  · exact (convex_Icc 0 1).mul_sub_le_image_sub_of_le_deriv hcont hdiff
      (fun u hu => by rw [(hd u (interior_subset hu)).deriv]; exact h1 u (interior_subset hu)) x hx y hy h
  · exact (convex_Icc 0 1).image_sub_le_mul_sub_of_deriv_le hcont hdiff
      (fun u hu => by rw [(hd u (interior_subset hu)).deriv]; exact h2 u (interior_subset hu)) x hx y hy h

lemma p0_cont : Continuous fun z : ℝ × ℝ => c.p0 z.1 z.2 := by
  have hk : Continuous fun z : ℝ × ℝ => c.k z.1 := c.k_cont.comp continuous_fst
  have hA : Continuous fun z : ℝ × ℝ => c.A0 z.1 z.2 := by unfold A0; fun_prop
  have hB : Continuous fun z : ℝ × ℝ => c.B z.1 z.2 := by unfold B be; fun_prop
  have hQ : ∀ f : ℝ × ℝ → ℝ, Continuous f → Continuous fun z => c.Q z.1 (f z) := fun f hf =>
    c.Qc.comp (continuous_fst.prodMk hf)
  unfold p0 w1 w2 w3
  exact (((by fun_prop : Continuous fun z : ℝ × ℝ => (1 - z.2) * (1 - c.k z.1 * z.2 / 2)).mul
    (hQ _ hA)).add ((by fun_prop : Continuous fun z : ℝ × ℝ => c.k z.1 * z.2 * (1 - z.2)).mul
    (hQ _ hB))).add ((by fun_prop : Continuous fun z : ℝ × ℝ =>
      z.2 * (1 - c.k z.1 * (1 - z.2) / 2)).mul (hQ _ ((hB.add continuous_snd).sub hA)))

attribute [local irreducible] Cell.p0 in
lemma p0_cont_comp {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => c.p0 (f x) (g x) :=
  c.p0_cont.comp (hf.prodMk hg)

attribute [local irreducible] Cell.p0

/-! ### The price law: the digit code, with a time change that restores the mean -/

noncomputable def seq (l : ℝ) (i : ℕ) : ℝ := 1/2 + (c.th l - 1/2) * clamp (i - c.n l)

lemma seq_good (l : ℝ) : Good (c.seq l) := by
  intro i
  have h := c.th_mem l
  have hc := clamp_mem ((i:ℝ) - c.n l)
  unfold seq
  constructor <;> nlinarith [h.1, h.2, hc.1, hc.2]

lemma seq_cont (i : ℕ) : Continuous fun l => c.seq l i := by
  unfold seq
  exact continuous_const.add ((c.thc.sub continuous_const).mul
    (continuous_clamp.comp (continuous_const.sub c.nc)))

lemma seq_fair (l : ℝ) (i : ℕ) (hi : i < ⌊c.n l⌋₊) : c.seq l i = 1/2 := by
  have h1 : (i:ℝ) + 1 ≤ ⌊c.n l⌋₊ := by exact_mod_cast hi
  have h2 := Nat.floor_le (le_trans zero_le_one (c.n1 l))
  rw [seq, clamp_of_nonpos (by linarith)]; ring

lemma seq_tail (l : ℝ) (i : ℕ) (hi : ⌊c.n l⌋₊ + 2 ≤ i) : c.seq l i = c.th l := by
  have h1 : (⌊c.n l⌋₊ : ℝ) + 2 ≤ i := by exact_mod_cast hi
  have h2 := Nat.lt_floor_add_one (c.n l)
  rw [seq, clamp_of_one_le (by linarith)]; ring

noncomputable def eta (l : ℝ) : ℝ := (1/2) ^ ⌊c.n l⌋₊

lemma eta_le (l : ℝ) : c.eta l ≤ c.m l ^ 3 / (8400 * c.M l ^ 2) ∧ c.eta l ≤ c.m l / 8400 := by
  refine ⟨c.small l, (c.small l).trans ?_⟩
  have hm := c.m0 l
  have hM := c.M1 l
  rw [div_le_div_iff₀ (by have := c.M0 l; positivity) (by norm_num)]
  have h1 : c.m l ^ 2 ≤ 1 := pow_le_one₀ hm.le (c.m1 l)
  have h2 : 1 ≤ c.M l ^ 2 := one_le_pow₀ hM
  have h3 : c.m l ^ 2 ≤ c.M l ^ 2 := h1.trans h2
  have := mul_le_mul_of_nonneg_left h3 hm.le
  nlinarith

lemma abs_S_p0 (l : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |S (c.seq l) (c.p0 l x) - c.p0 l x| ≤ c.eta l * min (c.p0 l x) (1 - c.p0 l x) :=
  abs_S_sub_le (c.seq_good l) _ (c.seq_fair l) (c.p0_mem l hx)

noncomputable def Sp (l x : ℝ) : ℝ := S (c.seq l) (c.p0 l (clamp x))

lemma Sp_cont : Continuous fun z : ℝ × ℝ => c.Sp z.1 z.2 := by
  unfold Sp
  exact continuous_S (fun z : ℝ × ℝ => c.seq z.1) (fun z => c.seq_good _)
    (fun i => (c.seq_cont i).comp continuous_fst) _
    (c.p0_cont_comp continuous_fst (continuous_clamp.comp continuous_snd))

lemma Sp_cont_x (l : ℝ) : Continuous (c.Sp l) :=
  c.Sp_cont.comp (by fun_prop : Continuous fun x : ℝ => (l, x))

lemma p0_cont_x (l : ℝ) : Continuous (c.p0 l) :=
  c.p0_cont_comp continuous_const continuous_id

noncomputable def mean0 (l : ℝ) : ℝ := ∫ x in (0:ℝ)..1, c.p0 l x
noncomputable def c0 (l : ℝ) : ℝ := ∫ x in (0:ℝ)..1, c.Sp l x
noncomputable def c1 (l : ℝ) : ℝ := ∫ x in (0:ℝ)..1, c.Sp l x * (2 * x - 1)
noncomputable def tt (l : ℝ) : ℝ := (c.mean0 l - c.c0 l) / c.c1 l

lemma Sp_close (l : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |c.Sp l x - c.p0 l x| ≤ c.eta l / 2 := by
  unfold Sp
  rw [clamp_of_mem hx]
  refine (c.abs_S_p0 l hx).trans ?_
  have : min (c.p0 l x) (1 - c.p0 l x) ≤ 1/2 := by
    rcases le_total (c.p0 l x) (1/2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have he : (0:ℝ) ≤ c.eta l := by unfold eta; positivity
  have := mul_le_mul_of_nonneg_left this he
  linarith

lemma p0_first_moment (l : ℝ) : c.m l / 30 ≤ ∫ x in (0:ℝ)..1, c.p0 l x * (2 * x - 1) := by
  have hc := c.p0_cont_x l
  have i1 : IntervalIntegrable (fun x => c.p0 l x * (2 * x - 1)) volume 0 1 :=
    (hc.mul (by fun_prop)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => c.p0 l (1 - x) * (2 * (1 - x) - 1)) volume 0 1 :=
    ((hc.comp (by fun_prop : Continuous fun x : ℝ => 1 - x)).mul (by fun_prop)).intervalIntegrable _ _
  have hr : ∫ x in (0:ℝ)..1, c.p0 l (1 - x) * (2 * (1 - x) - 1) =
      ∫ x in (0:ℝ)..1, c.p0 l x * (2 * x - 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => c.p0 l x * (2 * x - 1))]; norm_num
  have hlow : ∫ x in (0:ℝ)..1, c.m l / 5 * (2 * x - 1) ^ 2 ≤
      ∫ x in (0:ℝ)..1, (c.p0 l x * (2 * x - 1) + c.p0 l (1 - x) * (2 * (1 - x) - 1)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun x : ℝ => c.m l / 5 * (2 * x - 1) ^ 2).intervalIntegrable _ _)
      (i1.add i2) fun x hx => ?_
    have hx' : 1 - x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rcases le_total x (1/2) with h | h
    · have := (c.p0_slope l hx hx' (by linarith)).1
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ 1 - 2 * x by linarith)
      nlinarith
    · have := (c.p0_slope l hx' hx (by linarith)).1
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ 2 * x - 1 by linarith)
      nlinarith
  have hv : ∫ x in (0:ℝ)..1, (2 * x - 1) ^ 2 = (1/3 : ℝ) := by
    have e : (fun x : ℝ => (2 * x - 1) ^ 2) = fun x => 4 * x ^ 2 - 4 * x + 1 := by funext x; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_id, intervalIntegral.integral_const]
    · norm_num
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const_mul, hv, intervalIntegral.integral_add i1 i2, hr] at hlow
  linarith

lemma c1_low (l : ℝ) : c.m l / 40 ≤ c.c1 l := by
  have hS := c.Sp_cont_x l
  have hp := c.p0_cont_x l
  have i1 : IntervalIntegrable (fun x => c.p0 l x * (2 * x - 1)) volume 0 1 :=
    (hp.mul (by fun_prop)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => c.Sp l x * (2 * x - 1)) volume 0 1 :=
    (hS.mul (by fun_prop)).intervalIntegrable _ _
  have h : ∫ x in (0:ℝ)..1, (c.p0 l x * (2 * x - 1) - c.eta l / 2) ≤ c.c1 l := by
    refine intervalIntegral.integral_mono_on zero_le_one (i1.sub intervalIntegrable_const) i2
      fun x hx => ?_
    have h1 := c.Sp_close l hx
    have h2 : |2 * x - 1| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h3 : |(c.Sp l x - c.p0 l x) * (2 * x - 1)| ≤ c.eta l / 2 := by
      rw [abs_mul]
      have := mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
      linarith
    have := (abs_le.1 h3).1
    nlinarith
  rw [intervalIntegral.integral_sub i1 intervalIntegrable_const,
    intervalIntegral.integral_const] at h
  simp only [sub_zero, one_smul] at h
  have := c.p0_first_moment l
  have := (c.eta_le l).2
  have := c.m0 l
  linarith

lemma c1_pos (l : ℝ) : 0 < c.c1 l := lt_of_lt_of_le (by have := c.m0 l; positivity) (c.c1_low l)

lemma tt_bound (l : ℝ) : |c.tt l| ≤ 20 * c.eta l / c.m l ∧ |c.tt l| ≤ 1/2 := by
  have hm := c.m0 l
  have he : (0:ℝ) ≤ c.eta l := by unfold eta; positivity
  have h1 : |c.mean0 l - c.c0 l| ≤ c.eta l / 2 := by
    unfold mean0 c0
    rw [← intervalIntegral.integral_sub ((c.p0_cont_x l).intervalIntegrable _ _)
      ((c.Sp_cont_x l).intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := c.eta l / 2)
      (f := fun x => c.p0 l x - c.Sp l x) (a := 0) (b := 1) (fun x hx => by
        rw [uIoc_of_le zero_le_one] at hx
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact c.Sp_close l (Ioc_subset_Icc_self hx))
    simpa using this
  have h2 : |c.tt l| ≤ 20 * c.eta l / c.m l := by
    unfold tt
    rw [abs_div, abs_of_pos (c.c1_pos l), div_le_div_iff₀ (c.c1_pos l) hm]
    have a := mul_le_mul_of_nonneg_right h1 hm.le
    have b := mul_le_mul_of_nonneg_left (c.c1_low l) (show 0 ≤ 20 * c.eta l by positivity)
    linarith
  refine ⟨h2, h2.trans ?_⟩
  rw [div_le_iff₀ hm]
  have := (c.eta_le l).2
  linarith

lemma tt_cont : Continuous c.tt := by
  have h : ∀ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) →
      Continuous fun l => ∫ x in (0:ℝ)..1, f l x := fun f hf =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1
  refine ((h _ ?_).sub (h _ ?_)).div (h _ ?_) fun l => (c.c1_pos l).ne'
  · exact c.p0_cont_comp continuous_fst continuous_snd
  · exact c.Sp_cont
  · exact c.Sp_cont.mul (by fun_prop)

noncomputable def tau (l q : ℝ) : ℝ :=
  2 * q / ((1 - c.tt l) + Real.sqrt ((1 - c.tt l) ^ 2 + 4 * c.tt l * q))

lemma tau_spec (l : ℝ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    c.tau l q ∈ Icc (0:ℝ) 1 ∧ c.tau l q + c.tt l * (c.tau l q ^ 2 - c.tau l q) = q := by
  have ht := abs_le.1 (c.tt_bound l).2
  unfold tau
  set t := c.tt l with htt
  have hrad : 0 ≤ (1 - t) ^ 2 + 4 * t * q := by
    rcases le_total 0 t with h | h
    · have := mul_nonneg h hq.1; nlinarith
    · have := mul_le_mul_of_nonpos_left hq.2 h; nlinarith [sq_nonneg (1 + t)]
  set s := Real.sqrt ((1 - t) ^ 2 + 4 * t * q) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (1 - t) ^ 2 + 4 * t * q := Real.sq_sqrt hrad
  have hd : 0 < (1 - t) + s := by linarith [ht.2]
  refine ⟨⟨div_nonneg (by linarith [hq.1]) hd.le, ?_⟩, ?_⟩
  · rw [div_le_one hd]
    by_contra h
    push_neg at h
    have h1 : s < 2 * q - 1 + t := by linarith
    have h2 := pow_lt_pow_left₀ h1 hs0 two_ne_zero
    have := mul_nonneg hq.1 (sub_nonneg.2 hq.2)
    nlinarith
  · have hd' := hd.ne'
    field_simp
    linear_combination (-q) * hs2

lemma tau_cont : Continuous fun z : ℝ × ℝ => c.tau z.1 z.2 := by
  have ht : Continuous fun z : ℝ × ℝ => c.tt z.1 := c.tt_cont.comp continuous_fst
  unfold tau
  have h1 : Continuous fun z : ℝ × ℝ => (1 - c.tt z.1) ^ 2 + 4 * c.tt z.1 * z.2 :=
    ((continuous_const.sub ht).pow 2).add ((continuous_const.mul ht).mul continuous_snd)
  refine (continuous_const.mul continuous_snd).div
    ((continuous_const.sub ht).add (Real.continuous_sqrt.comp h1)) fun z => ?_
  have h2 := abs_le.1 (c.tt_bound z.1).2
  have h3 := Real.sqrt_nonneg ((1 - c.tt z.1) ^ 2 + 4 * c.tt z.1 * z.2)
  have : 0 < (1 - c.tt z.1) + Real.sqrt ((1 - c.tt z.1) ^ 2 + 4 * c.tt z.1 * z.2) := by
    linarith [h2.2]
  exact this.ne'

/-- The price law on the rescaled cell, as a function of `q` uniform on `[0,1]`. -/
noncomputable def pr (l q : ℝ) : ℝ := S (c.seq l) (c.p0 l (c.tau l (clamp q)))

lemma pr_eq (l : ℝ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : c.pr l q = c.Sp l (c.tau l q) := by
  unfold pr Sp
  rw [clamp_of_mem hq, clamp_of_mem (c.tau_spec l hq).1]

lemma pr_cont : Continuous fun z : ℝ × ℝ => c.pr z.1 z.2 := by
  unfold pr
  exact continuous_S (fun z : ℝ × ℝ => c.seq z.1) (fun z => c.seq_good _)
    (fun i => (c.seq_cont i).comp continuous_fst) _
    (c.p0_cont_comp continuous_fst (c.tau_cont.comp
      (continuous_fst.prodMk (continuous_clamp.comp continuous_snd))))

lemma g_mono (l : ℝ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h : x ≤ y) :
    (y - x) / 2 ≤ (y + c.tt l * (y ^ 2 - y)) - (x + c.tt l * (x ^ 2 - x)) ∧
    (y + c.tt l * (y ^ 2 - y)) - (x + c.tt l * (x ^ 2 - x)) ≤ 3 / 2 * (y - x) := by
  have ht := abs_le.1 (c.tt_bound l).2
  have e : (y + c.tt l * (y ^ 2 - y)) - (x + c.tt l * (x ^ 2 - x)) =
      (y - x) * (1 + c.tt l * (x + y - 1)) := by ring
  have h2 : |c.tt l * (x + y - 1)| ≤ 1/2 := by
    rw [abs_mul]
    have a : |x + y - 1| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    have := mul_le_mul (c.tt_bound l).2 a (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)
    linarith
  have h3 := abs_le.1 h2
  have d : 0 ≤ y - x := by linarith
  have b1 := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1 + c.tt l * (x + y - 1) by linarith [h3.1]) d
  have b2 := mul_le_mul_of_nonneg_left (show 1 + c.tt l * (x + y - 1) ≤ 3/2 by linarith [h3.2]) d
  rw [e]; constructor <;> linarith

lemma tau_g (l : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    c.tau l (x + c.tt l * (x ^ 2 - x)) = x := by
  set q := x + c.tt l * (x ^ 2 - x) with hq
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have a := (c.g_mono l h0 hx hx.1).1
  have b := (c.g_mono l hx h1 hx.2).1
  norm_num at a b
  have hqm : q ∈ Icc (0:ℝ) 1 := by
    constructor
    · rw [hq]; linarith [hx.1]
    · rw [hq]; linarith [hx.2]
  obtain ⟨m, e⟩ := c.tau_spec l hqm
  rcases le_total (c.tau l q) x with h | h
  · have := (c.g_mono l m hx h).1; rw [e, ← hq] at this; linarith
  · have := (c.g_mono l hx m h).1; rw [e, ← hq] at this; linarith

lemma pr_mean (l : ℝ) : ∫ q in (0:ℝ)..1, c.pr l q = c.mean0 l := by
  set g : ℝ → ℝ := fun x => x + c.tt l * (x ^ 2 - x) with hg
  have hgd : ∀ x, HasDerivAt g (1 + c.tt l * (2 * x - 1)) x := by
    intro x
    refine ((hasDerivAt_id x).add (((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).const_mul
      (c.tt l))).congr_deriv ?_
    push_cast; ring
  have hpc : Continuous (c.pr l) := c.pr_cont.comp (by fun_prop : Continuous fun q : ℝ => (l, q))
  have h := intervalIntegral.integral_comp_mul_deriv (f := g)
    (f' := fun x => 1 + c.tt l * (2 * x - 1)) (g := c.pr l) (a := 0) (b := 1)
    (fun x _ => hgd x) (by fun_prop) hpc
  have g0 : g 0 = 0 := by simp [g]
  have g1 : g 1 = 1 := by simp [g]
  rw [g0, g1] at h
  rw [← h]
  have e : ∫ x in (0:ℝ)..1, (c.pr l ∘ g) x * (1 + c.tt l * (2 * x - 1)) =
      ∫ x in (0:ℝ)..1, (c.Sp l x + c.tt l * (c.Sp l x * (2 * x - 1))) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have hgx : g x ∈ Icc (0:ℝ) 1 := by
      have a := (c.g_mono l ⟨le_rfl, zero_le_one⟩ hx hx.1).1
      have b := (c.g_mono l hx ⟨zero_le_one, le_rfl⟩ hx.2).1
      norm_num at a b
      exact ⟨by simp only [g]; linarith [hx.1], by simp only [g]; linarith [hx.2]⟩
    simp only [Function.comp]
    rw [c.pr_eq l hgx, c.tau_g l hx]; ring
  have hS := c.Sp_cont_x l
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
  · change c.c0 l + c.tt l * c.c1 l = c.mean0 l
    unfold tt
    rw [div_mul_cancel₀ _ (c.c1_pos l).ne']; ring
  · exact hS.intervalIntegrable _ _
  · exact (continuous_const.mul (hS.mul (by fun_prop))).intervalIntegrable _ _

lemma pr_close (l : ℝ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    |c.pr l q - c.p0 l q| ≤ c.m l ^ 2 / (50 * c.M l) * min q (1 - q) := by
  obtain ⟨hx, hg⟩ := c.tau_spec l hq
  set x := c.tau l q with hxx
  have hm := c.m0 l
  have hM := c.M1 l
  have he : (0:ℝ) ≤ c.eta l := by unfold eta; positivity
  have ht := c.tt_bound l
  set r := min q (1 - q) with hr
  have r0 : 0 ≤ r := le_min hq.1 (by linarith [hq.2])
  have hxr : min x (1 - x) ≤ 2 * r := by
    have h1 : x ≤ 2 * q := by
      have := (c.g_mono l ⟨le_rfl, zero_le_one⟩ hx hx.1).1
      norm_num at this; rw [hg] at this; linarith
    have h2 : 1 - x ≤ 2 * (1 - q) := by
      have := (c.g_mono l hx ⟨zero_le_one, le_rfl⟩ hx.2).1
      norm_num at this; rw [hg] at this; linarith
    rcases le_total q (1 - q) with h | h
    · rw [hr, min_eq_left h]; exact (min_le_left _ _).trans h1
    · rw [hr, min_eq_right h]; exact (min_le_right _ _).trans h2
  have hxx1 : x * (1 - x) ≤ min x (1 - x) := by
    have := hx.1; have := hx.2
    refine le_min (by nlinarith) (by nlinarith)
  have hqx : |x - q| ≤ |c.tt l| * (2 * r) := by
    have e : x - q = c.tt l * (x * (1 - x)) := by linear_combination hg
    rw [e, abs_mul, abs_of_nonneg (mul_nonneg hx.1 (by linarith [hx.2]))]
    exact mul_le_mul_of_nonneg_left (hxx1.trans hxr) (abs_nonneg _)
  have hpm : min (c.p0 l x) (1 - c.p0 l x) ≤ (3 + c.M l) * (2 * r) := by
    have a := (c.p0_slope l ⟨le_rfl, zero_le_one⟩ hx hx.1).2
    have b := (c.p0_slope l hx ⟨zero_le_one, le_rfl⟩ hx.2).2
    rw [c.p0_zero] at a; rw [c.p0_one] at b
    have h3 : (0:ℝ) ≤ 3 + c.M l := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hxr h3)
    rcases le_total x (1 - x) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
  have hpp : |c.p0 l x - c.p0 l q| ≤ (3 + c.M l) * |x - q| := by
    rcases le_total q x with h | h
    · have a := c.p0_slope l hq hx h
      have : 0 ≤ c.p0 l x - c.p0 l q :=
        le_trans (mul_nonneg (by positivity) (by linarith)) a.1
      rw [abs_of_nonneg this, abs_of_nonneg (by linarith : 0 ≤ x - q)]; exact a.2
    · have a := c.p0_slope l hx hq h
      have : 0 ≤ c.p0 l q - c.p0 l x :=
        le_trans (mul_nonneg (by positivity) (by linarith)) a.1
      rw [abs_sub_comm, abs_of_nonneg this, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ q - x)]
      exact a.2
  have h1 : |c.pr l q - c.p0 l x| ≤ c.eta l * ((3 + c.M l) * (2 * r)) := by
    rw [c.pr_eq l hq, ← hxx]
    unfold Sp
    rw [clamp_of_mem hx]
    exact (c.abs_S_p0 l hx).trans (mul_le_mul_of_nonneg_left hpm he)
  have h3 : (0:ℝ) ≤ 3 + c.M l := by linarith
  have h2 : |c.p0 l x - c.p0 l q| ≤ (3 + c.M l) * (20 * c.eta l / c.m l * (2 * r)) :=
    hpp.trans (mul_le_mul_of_nonneg_left
      (hqx.trans (mul_le_mul_of_nonneg_right ht.1 (by linarith))) h3)
  have htot := (abs_sub_le (c.pr l q) (c.p0 l x) (c.p0 l q)).trans (add_le_add h1 h2)
  refine htot.trans ?_
  have key : c.eta l * ((3 + c.M l) * 2) + (3 + c.M l) * (20 * c.eta l / c.m l * 2) ≤
      c.m l ^ 2 / (50 * c.M l) := by
    have e1 : c.eta l * ((3 + c.M l) * 2) + (3 + c.M l) * (20 * c.eta l / c.m l * 2) =
        2 * (3 + c.M l) * c.eta l * (c.m l + 20) / c.m l := by
      field_simp
      try ring
    have s := (c.eta_le l).1
    rw [le_div_iff₀ (by have := c.M0 l; positivity)] at s
    rw [e1, div_le_div_iff₀ hm (by have := c.M0 l; positivity)]
    have a : 2 * (3 + c.M l) * c.eta l * (c.m l + 20) ≤ 2 * (4 * c.M l) * c.eta l * 21 := by
      have := c.m1 l
      have := c.M0 l
      gcongr <;> linarith
    have a' := mul_le_mul_of_nonneg_right a (show 0 ≤ 50 * c.M l by linarith)
    nlinarith
  have := mul_le_mul_of_nonneg_right key r0
  nlinarith

lemma pr_mem (l : ℝ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : c.pr l q ∈ Icc (0:ℝ) 1 := by
  rw [c.pr_eq l hq]
  have hx := (c.tau_spec l hq).1
  set x := c.tau l q
  unfold Sp
  rw [clamp_of_mem hx]
  have h := c.abs_S_p0 l hx
  have hp := c.p0_mem l hx
  have h1 : c.eta l * min (c.p0 l x) (1 - c.p0 l x) ≤ min (c.p0 l x) (1 - c.p0 l x) := by
    refine mul_le_of_le_one_left (le_min hp.1 (by linarith [hp.2])) ?_
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have h2 := abs_le.1 (h.trans h1)
  have := min_le_left (c.p0 l x) (1 - c.p0 l x)
  have := min_le_right (c.p0 l x) (1 - c.p0 l x)
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-! ### The three branches -/

noncomputable def QI (l x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, c.Q l u
noncomputable def H (l q : ℝ) : ℝ := ∫ s in (0:ℝ)..q, c.pr l s
noncomputable def H0 (l q : ℝ) : ℝ := ∫ s in (0:ℝ)..q, c.p0 l s
noncomputable def G (l q a : ℝ) : ℝ := c.QI l a - c.QI l (c.B l q) + c.QI l (c.B l q + q - a)

lemma QI_deriv (l x : ℝ) : HasDerivAt (c.QI l) (c.Q l x) x := by
  unfold QI
  exact (c.Q_cont l).integral_hasStrictDerivAt 0 x |>.hasDerivAt

lemma QI_comp (l : ℝ) {f : ℝ → ℝ} {f' q : ℝ} (h : HasDerivAt f f' q) :
    HasDerivAt (fun x => c.QI l (f x)) (c.Q l (f q) * f') q :=
  HasDerivAt.comp (h₂ := c.QI l) q (c.QI_deriv l (f q)) h

lemma pr_cont_x (l : ℝ) : Continuous (c.pr l) :=
  (c.pr_cont.comp (by fun_prop : Continuous fun q : ℝ => (l, q)) :)

lemma H_deriv (l q : ℝ) : HasDerivAt (c.H l) (c.pr l q) q := by
  unfold H
  exact (c.pr_cont_x l).integral_hasStrictDerivAt 0 q |>.hasDerivAt

lemma G_deriv_a (l q a : ℝ) :
    HasDerivAt (c.G l q) (c.Q l a - c.Q l (c.B l q + q - a)) a := by
  have h := (c.QI_deriv l (c.B l q + q - a)).comp a ((hasDerivAt_id a).const_sub (c.B l q + q))
  refine (((c.QI_deriv l a).sub_const _).add h).congr_deriv ?_
  ring

lemma G_deriv_q (l a q : ℝ) : HasDerivAt (fun q => c.G l q a)
    (c.w2 l q * c.Q l (c.B l q) + (1 - c.w2 l q) * c.Q l (c.B l q + q - a)) q := by
  have h1 := (c.QI_deriv l (c.B l q)).comp q (c.hasDeriv_B l q)
  have h2 := (c.QI_deriv l (c.B l q + q - a)).comp q
    (((c.hasDeriv_B l q).add (hasDerivAt_id q)).sub_const a)
  refine ((h1.const_sub _).add h2).congr_deriv ?_
  ring

/-- At the base point the fold integral is that of the base price. -/
lemma G_base (l q : ℝ) : c.G l q (c.A0 l q) = c.H0 l q := by
  have hd : ∀ q, HasDerivAt (fun q => c.G l q (c.A0 l q)) (c.p0 l q) q := by
    intro q
    have h1 := c.QI_comp l (c.hasDeriv_A0 l q)
    have h2 := c.QI_comp l (c.hasDeriv_B l q)
    have h3 := c.QI_comp l (c.hasDeriv_C0 l q)
    have h := (h1.sub h2).add h3
    have e : c.p0 l q = c.Q l (c.A0 l q) * c.w1 l q - c.Q l (c.B l q) * -c.w2 l q +
        c.Q l (c.B l q + q - c.A0 l q) * c.w3 l q := by unfold p0; ring
    rw [e]
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := q) (fun x _ => hd x)
    ((c.p0_cont_x l).intervalIntegrable _ _)
  have h0 : c.G l 0 (c.A0 l 0) = 0 := by
    have a : c.A0 l 0 = 0 := by simp [A0]
    simp [G, a, QI]
  rw [h0, sub_zero] at h
  exact h.symm

lemma H_close (l : ℝ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    |c.H l q - c.H0 l q| ≤ c.m l ^ 2 / (100 * c.M l) * min q (1 - q) ^ 2 := by
  set K := c.m l ^ 2 / (50 * c.M l) with hK
  have hK0 : 0 ≤ K := by have := c.M0 l; positivity
  have e2 : c.m l ^ 2 / (100 * c.M l) = K / 2 := by rw [hK, div_div]; congr 1; ring
  have hf : Continuous fun s => c.pr l s - c.p0 l s := (c.pr_cont_x l).sub (c.p0_cont_x l)
  have hb : ∀ s ∈ Icc (0:ℝ) 1, |c.pr l s - c.p0 l s| ≤ K * s ∧
      |c.pr l s - c.p0 l s| ≤ K * (1 - s) := fun s hs =>
    ⟨(c.pr_close l hs).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hK0),
     (c.pr_close l hs).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hK0)⟩
  have hsub : c.H l q - c.H0 l q = ∫ s in (0:ℝ)..q, (c.pr l s - c.p0 l s) := by
    unfold H H0
    rw [intervalIntegral.integral_sub ((c.pr_cont_x l).intervalIntegrable _ _)
      ((c.p0_cont_x l).intervalIntegrable _ _)]
  have htot : ∫ s in (0:ℝ)..1, (c.pr l s - c.p0 l s) = 0 := by
    rw [intervalIntegral.integral_sub ((c.pr_cont_x l).intervalIntegrable _ _)
      ((c.p0_cont_x l).intervalIntegrable _ _), c.pr_mean]
    unfold mean0; ring
  have left : |∫ s in (0:ℝ)..q, (c.pr l s - c.p0 l s)| ≤ K / 2 * q ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (f := fun s => c.pr l s - c.p0 l s)
      (g := fun s => K * s) (a := 0) (b := q) (μ := volume) hq.1
      (ae_of_all _ fun s hs => (hb s ⟨hs.1.le, hs.2.trans hq.2⟩).1)
      ((by fun_prop : Continuous fun s : ℝ => K * s).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, integral_id, Real.norm_eq_abs] at h
    linarith
  have right : |∫ s in q..1, (c.pr l s - c.p0 l s)| ≤ K / 2 * (1 - q) ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (f := fun s => c.pr l s - c.p0 l s)
      (g := fun s => K * (1 - s)) (a := q) (b := 1) (μ := volume) hq.2
      (ae_of_all _ fun s hs => (hb s ⟨hq.1.trans hs.1.le, hs.2⟩).2)
      ((by fun_prop : Continuous fun s : ℝ => K * (1 - s)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs,
      intervalIntegral.integral_comp_sub_left (fun s => s), integral_id] at h
    have : K * (((1 - q) ^ 2 - (1 - 1) ^ 2) / 2) = K / 2 * (1 - q) ^ 2 := by ring
    linarith
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ := volume) 0 q)
    (hf.intervalIntegrable q 1)
  rw [htot] at hadd
  rw [hsub, e2]
  rcases le_total q (1 - q) with h | h
  · rw [min_eq_left h]; exact left
  · rw [min_eq_right h]
    have : ∫ s in (0:ℝ)..q, (c.pr l s - c.p0 l s) = -∫ s in q..1, (c.pr l s - c.p0 l s) := by
      linarith
    rw [this, abs_neg]; exact right

lemma QI_cont : Continuous fun z : ℝ × ℝ => c.QI z.1 z.2 := by
  have : Continuous (Function.uncurry fun (z : ℝ × ℝ) (u : ℝ) => c.Q z.1 u) :=
    c.Qc.comp (by fun_prop : Continuous fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2))
  unfold QI
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous this continuous_snd

lemma H_cont : Continuous fun z : ℝ × ℝ => c.H z.1 z.2 := by
  have : Continuous (Function.uncurry fun (z : ℝ × ℝ) (s : ℝ) => c.pr z.1 s) :=
    (c.pr_cont.comp (by fun_prop : Continuous fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2)) :)
  unfold H
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous this continuous_snd

attribute [local irreducible] Cell.QI Cell.H Cell.pr

noncomputable def d (l q : ℝ) : ℝ := c.m l * min q (1 - q) ^ 2 / (12 * c.M l)

lemma d_facts (l : ℝ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    0 ≤ c.d l q ∧ c.d l q ≤ 1/48 ∧ c.M l * c.d l q ≤ c.m l * min q (1 - q) / 24 := by
  have hm := c.m0 l
  have hM := c.M0 l
  have r0 : 0 ≤ min q (1 - q) := le_min hq.1 (by linarith [hq.2])
  have r1 : min q (1 - q) ≤ 1/2 := by
    rcases le_total q (1/2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  set r := min q (1 - q)
  have hr2 : r ^ 2 ≤ r / 2 := by nlinarith
  refine ⟨by unfold d; positivity, ?_, ?_⟩
  · unfold d
    rw [div_le_iff₀ (by positivity)]
    have h1 : r ^ 2 ≤ 1/4 := by nlinarith
    have h2 : c.m l ≤ c.M l := (c.m1 l).trans (c.M1 l)
    have := mul_le_mul h2 h1 (sq_nonneg _) hM.le
    linarith
  · have e : c.M l * c.d l q = c.m l * r ^ 2 / 12 := by unfold d; field_simp; rfl
    rw [e]
    have := mul_le_mul_of_nonneg_left hr2 hm.le
    linarith

/-- Width of the fold near the base point. -/
lemma G_slope (l : ℝ) {q a : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Icc (c.A0 l q - c.d l q) (c.A0 l q + c.d l q)) :
    c.Q l a - c.Q l (c.B l q + q - a) ≤ -(c.m l / 8) := by
  obtain ⟨-, -, -, -, -, -, g⟩ := c.AB_mem l hq
  obtain ⟨-, d1, -⟩ := c.d_facts l hq
  have h14 : 1/4 ≤ c.be l - q * (1 - q) := by
    have : q * (1 - q) ≤ 1/4 := by nlinarith [sq_nonneg (q - 1/2)]
    have : 1/2 ≤ c.be l := by unfold be; linarith [c.k_pos l]
    linarith
  have hw : 1/8 ≤ c.B l q + q - a - a := by linarith [ha.2]
  have := (c.Q_slope l (x := a) (y := c.B l q + q - a) (by linarith)).1
  have := mul_le_mul_of_nonneg_left hw (c.m0 l).le
  linarith

lemma G_anti (l : ℝ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    StrictAntiOn (c.G l q) (Icc (c.A0 l q - c.d l q) (c.A0 l q + c.d l q)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun a _ => (c.G_deriv_a l q a).continuousAt.continuousWithinAt) fun a ha => ?_
  rw [(c.G_deriv_a l q a).deriv]
  have := c.G_slope l hq (interior_subset ha)
  have := c.m0 l
  linarith

lemma G_ends (l : ℝ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    c.H l q ≤ c.G l q (c.A0 l q - c.d l q) ∧ c.G l q (c.A0 l q + c.d l q) ≤ c.H l q := by
  obtain ⟨d0, -, -⟩ := c.d_facts l hq
  have hH := abs_le.1 (c.H_close l hq)
  have hmv : ∀ x y, c.A0 l q - c.d l q ≤ x → x ≤ y → y ≤ c.A0 l q + c.d l q →
      c.G l q y - c.G l q x ≤ -(c.m l / 8) * (y - x) := by
    intro x y hx hxy hy
    exact (convex_Icc (c.A0 l q - c.d l q) (c.A0 l q + c.d l q)).image_sub_le_mul_sub_of_deriv_le
      (fun a _ => (c.G_deriv_a l q a).continuousAt.continuousWithinAt)
      (fun a _ => (c.G_deriv_a l q a).differentiableAt.differentiableWithinAt)
      (fun a ha => by
        rw [(c.G_deriv_a l q a).deriv]; exact c.G_slope l hq (interior_subset ha))
      x ⟨hx, hxy.trans hy⟩ y ⟨hx.trans hxy, hy⟩ hxy
  have key : c.m l ^ 2 / (100 * c.M l) * min q (1 - q) ^ 2 ≤ c.m l / 8 * c.d l q := by
    have hm := c.m0 l
    have hM := c.M0 l
    have e : c.m l / 8 * c.d l q = c.m l ^ 2 / (96 * c.M l) * min q (1 - q) ^ 2 := by
      unfold d; field_simp; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have b := c.G_base l q
  constructor
  · have := hmv (c.A0 l q - c.d l q) (c.A0 l q) le_rfl (by linarith) (by linarith)
    have e : c.A0 l q - (c.A0 l q - c.d l q) = c.d l q := by ring
    rw [e, b] at this
    linarith [hH.2]
  · have := hmv (c.A0 l q) (c.A0 l q + c.d l q) (by linarith) (by linarith) le_rfl
    have e : c.A0 l q + c.d l q - c.A0 l q = c.d l q := by ring
    rw [e, b] at this
    linarith [hH.1]

/-- The first branch `u = A(q)`, continuous in `(l, q)`. -/
lemma exists_A : ∃ A : ℝ → ℝ → ℝ, (Continuous fun z : ℝ × ℝ => A z.1 z.2) ∧
    ∀ l, ∀ q ∈ Icc (0:ℝ) 1, A l q ∈ Icc (c.A0 l q - c.d l q) (c.A0 l q + c.d l q) ∧
      c.G l q (A l q) = c.H l q := by
  set qc : ℝ × ℝ → ℝ := fun z => clamp z.2 with hqc
  have hqcm : ∀ z : ℝ × ℝ, qc z ∈ Icc (0:ℝ) 1 := fun z => clamp_mem _
  have cq : Continuous qc := continuous_clamp.comp continuous_snd
  have hk : Continuous fun z : ℝ × ℝ => c.k z.1 := c.k_cont.comp continuous_fst
  have cA0 : Continuous fun z : ℝ × ℝ => c.A0 z.1 (qc z) := by unfold A0; fun_prop
  have cB : Continuous fun z : ℝ × ℝ => c.B z.1 (qc z) := by unfold B be; fun_prop
  have cd : Continuous fun z : ℝ × ℝ => c.d z.1 (qc z) := by
    unfold d
    have m : Continuous fun z : ℝ × ℝ => c.m z.1 := c.mc.comp continuous_fst
    have M : Continuous fun z : ℝ × ℝ => c.M z.1 := c.Mc.comp continuous_fst
    have r : Continuous fun z : ℝ × ℝ => min (qc z) (1 - qc z) := cq.min (continuous_const.sub cq)
    refine (m.mul (r.pow 2)).div (continuous_const.mul M) fun z => ?_
    exact (mul_pos (by norm_num : (0:ℝ) < 12) (c.M0 z.1)).ne'
  have cQI : Continuous fun z : ℝ × ℝ => c.QI z.1 z.2 := c.QI_cont
  have cH : Continuous fun z : ℝ × ℝ => c.H z.1 (qc z) :=
    c.H_cont.comp (continuous_fst.prodMk cq)
  have hQI : ∀ (f g : (ℝ × ℝ) × ℝ → ℝ), Continuous f → Continuous g →
      Continuous fun w => c.QI (f w) (g w) := fun f g hf hg => cQI.comp (hf.prodMk hg)
  obtain ⟨r, hr, h⟩ := root_continuous (X := ℝ × ℝ) (fun z a => c.H z.1 (qc z) - c.G z.1 (qc z) a)
    (by
      have f1 : Continuous fun w : (ℝ × ℝ) × ℝ => w.1.1 := by fun_prop
      have b : Continuous fun w : (ℝ × ℝ) × ℝ => c.B w.1.1 (qc w.1) := cB.comp continuous_fst
      have q : Continuous fun w : (ℝ × ℝ) × ℝ => qc w.1 := cq.comp continuous_fst
      unfold G
      exact (cH.comp continuous_fst).sub (((hQI _ _ f1 continuous_snd).sub (hQI _ _ f1 b)).add
        (hQI _ _ f1 ((b.add q).sub continuous_snd))))
    (fun z => c.A0 z.1 (qc z) - c.d z.1 (qc z)) (fun z => c.A0 z.1 (qc z) + c.d z.1 (qc z))
    (cA0.sub cd) (cA0.add cd)
    (fun z => by have := (c.d_facts z.1 (hqcm z)).1; linarith)
    (fun z => fun a ha b hb hab => by
      have := c.G_anti z.1 (hqcm z) ha hb hab
      linarith)
    (fun z => by have := (c.G_ends z.1 (hqcm z)).1; linarith)
    (fun z => by have := (c.G_ends z.1 (hqcm z)).2; linarith)
  refine ⟨fun l q => r (l, q), hr, fun l q hq => ?_⟩
  have e : qc (l, q) = q := clamp_of_mem hq
  have h' := h (l, q)
  simp only [e] at h'
  exact ⟨h'.1, by linarith [h'.2]⟩

noncomputable def A : ℝ → ℝ → ℝ := Classical.choose c.exists_A
lemma A_cont : Continuous fun z : ℝ × ℝ => c.A z.1 z.2 := (Classical.choose_spec c.exists_A).1
lemma A_spec (l : ℝ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    c.A l q ∈ Icc (c.A0 l q - c.d l q) (c.A0 l q + c.d l q) ∧ c.G l q (c.A l q) = c.H l q :=
  (Classical.choose_spec c.exists_A).2 l q hq

noncomputable def C (l q : ℝ) : ℝ := c.B l q + q - c.A l q

/-- Both rising branches rise: `0 < A'(q) < 1 - w2`. -/
lemma A_deriv (l : ℝ) {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    ∃ a', HasDerivAt (c.A l) a' q ∧ 0 < a' ∧ a' < 1 - c.w2 l q := by
  have hqI : q ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hq
  set a := c.A l q with ha
  set D := c.Q l (c.B l q + q - a) - c.Q l a with hD
  set num := c.w2 l q * c.Q l (c.B l q) + (1 - c.w2 l q) * c.Q l (c.B l q + q - a) - c.pr l q
    with hnum
  obtain ⟨hA, -⟩ := c.A_spec l hqI
  have hm := c.m0 l
  have hD0 : 0 < D := by
    have := c.G_slope l hqI hA
    linarith
  have hAc : Continuous (c.A l) := c.A_cont.comp (by fun_prop : Continuous fun q : ℝ => (l, q))
  have hBc : Continuous (c.B l) := continuous_iff_continuousAt.2 fun q =>
    (c.hasDeriv_B l q).continuousAt
  -- bounds on the numerator
  have hbounds : 0 < num ∧ num < (1 - c.w2 l q) * D := by
    obtain ⟨u1, v0, v4, u3⟩ := c.w_bounds l hqI
    obtain ⟨d0, -, dM⟩ := c.d_facts l hqI
    obtain ⟨-, -, x13, -, -⟩ := c.x_bounds l hqI
    set r := min q (1 - q) with hr
    have r0 : 0 < r := lt_min hq.1 (by linarith [hq.2])
    have k1 := c.k_le l
    have w21 : 0 ≤ 1 - c.w2 l q := by linarith
    have w22 : 1 - c.w2 l q ≤ 1 := by linarith
    have w1r : r / 2 ≤ c.w1 l q := le_trans (by linarith [min_le_right q (1 - q)]) u1
    have w3r : r / 2 ≤ c.w3 l q := le_trans (by linarith [min_le_left q (1 - q)]) u3
    have hp : |c.pr l q - c.p0 l q| ≤ c.m l * r / 50 := by
      refine (c.pr_close l hqI).trans ?_
      rw [← hr]
      have h1 : c.m l ^ 2 / (50 * c.M l) ≤ c.m l / 50 := by
        have := c.M0 l
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h2 : c.m l ≤ c.M l := (c.m1 l).trans (c.M1 l)
        have := mul_le_mul_of_nonneg_left h2 hm.le
        nlinarith
      have := mul_le_mul_of_nonneg_right h1 r0.le
      linarith
    have hAA : |a - c.A0 l q| ≤ c.d l q := abs_le.2 ⟨by linarith [hA.1], by linarith [hA.2]⟩
    have hlip : ∀ x y : ℝ, |c.Q l x - c.Q l y| ≤ c.M l * |x - y| := by
      intro x y
      rcases le_total x y with h | h
      · have s := c.Q_slope l h
        have : 0 ≤ c.Q l y - c.Q l x := le_trans (mul_nonneg hm.le (by linarith)) s.1
        rw [abs_sub_comm, abs_of_nonneg this, abs_sub_comm x, abs_of_nonneg (by linarith : 0 ≤ y - x)]
        exact s.2
      · have s := c.Q_slope l h
        have : 0 ≤ c.Q l x - c.Q l y := le_trans (mul_nonneg hm.le (by linarith)) s.1
        rw [abs_of_nonneg this, abs_of_nonneg (by linarith : 0 ≤ x - y)]; exact s.2
    have hQ1 : |c.Q l a - c.Q l (c.A0 l q)| ≤ c.m l * r / 24 :=
      (hlip _ _).trans ((mul_le_mul_of_nonneg_left hAA (c.M0 l).le).trans dM)
    have hQ3 : |c.Q l (c.B l q + q - a) - c.Q l (c.B l q + q - c.A0 l q)| ≤ c.m l * r / 24 := by
      refine (hlip _ _).trans ?_
      have e : c.B l q + q - a - (c.B l q + q - c.A0 l q) = -(a - c.A0 l q) := by ring
      rw [e, abs_neg]
      exact (mul_le_mul_of_nonneg_left hAA (c.M0 l).le).trans dM
    have s := c.w_sum l q
    set y1 := c.Q l (c.A0 l q) with hy1
    set y2 := c.Q l (c.B l q) with hy2
    set y3 := c.Q l (c.B l q + q - c.A0 l q) with hy3
    have hp0 : c.p0 l q = c.w1 l q * y1 + c.w2 l q * y2 + c.w3 l q * y3 := by
      unfold p0; rfl
    have mr : 0 < c.m l * r := mul_pos hm r0
    have big1 : c.m l * r / 8 ≤ c.w1 l q * (y3 - y1) := by
      have := mul_le_mul w1r x13 (by positivity) (le_trans (by linarith) w1r)
      linarith
    have big3 : c.m l * r / 8 ≤ c.w3 l q * (y3 - y1) := by
      have := mul_le_mul w3r x13 (by positivity) (le_trans (by linarith) w3r)
      linarith
    have e1 : num = c.w1 l q * (y3 - y1) +
        (1 - c.w2 l q) * (c.Q l (c.B l q + q - a) - y3) - (c.pr l q - c.p0 l q) := by
      rw [hnum, hp0]
      have : c.w3 l q = 1 - c.w1 l q - c.w2 l q := by linarith
      rw [this]; ring
    have e2 : (1 - c.w2 l q) * D - num = c.w3 l q * (y3 - y1) -
        (1 - c.w2 l q) * (c.Q l a - y1) + (c.pr l q - c.p0 l q) := by
      rw [hD, hnum, hp0]
      have : c.w3 l q = 1 - c.w1 l q - c.w2 l q := by linarith
      rw [this]; ring
    have t : ∀ z : ℝ, |z| ≤ c.m l * r / 24 → |(1 - c.w2 l q) * z| ≤ c.m l * r / 24 := by
      intro z hz
      rw [abs_mul, abs_of_nonneg w21]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) w22) hz
    have t1 := abs_le.1 (t _ hQ3)
    have t2 := abs_le.1 (t _ hQ1)
    have t3 := abs_le.1 hp
    constructor
    · rw [e1]; linarith [t1.1, t3.2]
    · have : 0 < (1 - c.w2 l q) * D - num := by rw [e2]; linarith [t2.2, t3.1]
      linarith
  refine ⟨num / D, ?_, div_pos hbounds.1 hD0, (div_lt_iff₀ hD0).2 hbounds.2⟩
  -- implicit differentiation
  set N : ℝ → ℝ := fun q' => c.H l q' - c.G l q' a with hN
  have hNd : HasDerivAt N (-num) q :=
    ((c.H_deriv l q).sub (c.G_deriv_q l a q)).congr_deriv (by rw [hnum]; ring)
  have hNq : N q = 0 := by
    have := (c.A_spec l hqI).2
    simp only [hN, ha, this, sub_self]
  have hmvt : ∀ q', ∃ ξ, ξ ∈ uIcc a (c.A l q') ∧
      c.G l q' (c.A l q') - c.G l q' a =
        (c.Q l ξ - c.Q l (c.B l q' + q' - ξ)) * (c.A l q' - a) := by
    intro q'
    rcases lt_trichotomy a (c.A l q') with h | h | h
    · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (c.G l q') _ h
        (fun x _ => (c.G_deriv_a l q' x).continuousAt.continuousWithinAt)
        (fun x _ => c.G_deriv_a l q' x)
      refine ⟨ξ, by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self hξ, ?_⟩
      rw [e, div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')]
    · exact ⟨a, left_mem_uIcc, by rw [← h]; simp⟩
    · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (c.G l q') _ h
        (fun x _ => (c.G_deriv_a l q' x).continuousAt.continuousWithinAt)
        (fun x _ => c.G_deriv_a l q' x)
      refine ⟨ξ, by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self hξ, ?_⟩
      rw [e]
      have : a - c.A l q' ≠ 0 := sub_ne_zero.2 h.ne'
      field_simp
      ring
  choose ξ hξ hξe using hmvt
  have hξt : Tendsto ξ (𝓝 q) (𝓝 a) := by
    have h1 : Tendsto (fun q' => |c.A l q' - a|) (𝓝 q) (𝓝 0) := by
      have := ((hAc.tendsto q).sub_const a).abs
      rwa [← ha, sub_self, abs_zero] at this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q' => ?_) h1
    exact abs_sub_left_of_mem_uIcc (hξ q')
  set den : ℝ → ℝ := fun q' => c.Q l (c.B l q' + q' - ξ q') - c.Q l (ξ q') with hden
  have hdt : Tendsto den (𝓝 q) (𝓝 D) := by
    have h1 : Tendsto (fun q' => c.B l q' + q' - ξ q') (𝓝 q) (𝓝 (c.B l q + q - a)) :=
      ((hBc.tendsto q).add tendsto_id).sub hξt
    exact (((c.Q_cont l).tendsto _).comp h1).sub (((c.Q_cont l).tendsto _).comp hξt)
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope := hNd.tendsto_slope
  have hfin := (hslope.neg).div (hdt.mono_left nhdsWithin_le_nhds) hD0.ne'
  rw [neg_neg] at hfin
  have hIoo : ∀ᶠ q' in 𝓝[≠] q, q' ∈ Ioo (0:ℝ) 1 :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hq)
  have hden0 : ∀ᶠ q' in 𝓝[≠] q, den q' ≠ 0 :=
    (hdt.mono_left nhdsWithin_le_nhds).eventually_ne hD0.ne'
  refine hfin.congr' ?_
  filter_upwards [hIoo, hden0, self_mem_nhdsWithin] with q' h1 h2 h3
  have hne : q' - q ≠ 0 := sub_ne_zero.2 h3
  have e : N q' = -(den q' * (c.A l q' - a)) := by
    have h4 := (c.A_spec l (Ioo_subset_Icc_self h1)).2
    have h5 := hξe q'
    rw [h4] at h5
    rw [hN, hden]; simp only; linear_combination h5
  simp only [Pi.div_apply, Pi.neg_apply, slope_def_field, hNq, sub_zero, ← ha]
  rw [e]
  field_simp

lemma A_zero (l : ℝ) : c.A l 0 = 0 := by
  have h := (c.A_spec l (q := 0) ⟨le_rfl, zero_le_one⟩).1
  have a : c.A0 l 0 = 0 := by simp [A0]
  have b : c.d l 0 = 0 := by simp [d]
  rw [a, b] at h
  exact le_antisymm (by linarith [h.2]) (by linarith [h.1])

lemma A_one (l : ℝ) : c.A l 1 = c.al l := by
  have h := (c.A_spec l (q := 1) ⟨zero_le_one, le_rfl⟩).1
  have b : c.d l 1 = 0 := by simp [d]
  rw [(c.al_end l).1, b] at h
  exact le_antisymm (by linarith [h.2]) (by linarith [h.1])

lemma A_mono (l : ℝ) : StrictMonoOn (c.A l) (Icc 0 1) := by
  have hAc : Continuous (c.A l) := c.A_cont.comp (by fun_prop : Continuous fun q : ℝ => (l, q))
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hAc.continuousOn fun q hq => ?_
  rw [interior_Icc] at hq
  obtain ⟨a', h, h0, -⟩ := c.A_deriv l hq
  rw [h.deriv]; exact h0

lemma C_mono (l : ℝ) : StrictMonoOn (c.C l) (Icc 0 1) := by
  have hAc : Continuous (c.A l) := c.A_cont.comp (by fun_prop : Continuous fun q : ℝ => (l, q))
  have hBc : Continuous (c.B l) := continuous_iff_continuousAt.2 fun q =>
    (c.hasDeriv_B l q).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((hBc.add continuous_id).sub hAc).continuousOn fun q hq => ?_
  rw [interior_Icc] at hq
  obtain ⟨a', h, -, h1⟩ := c.A_deriv l hq
  have : HasDerivAt (c.C l) (-c.w2 l q + 1 - a') q :=
    ((c.hasDeriv_B l q).add (hasDerivAt_id q)).sub h
  rw [this.deriv]; linarith

lemma B_anti (l : ℝ) : StrictAntiOn (c.B l) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun q _ => (c.hasDeriv_B l q).continuousAt.continuousWithinAt) fun q hq => ?_
  rw [interior_Icc] at hq
  rw [(c.hasDeriv_B l q).deriv]
  have : 0 < c.w2 l q := by
    unfold w2
    exact mul_pos (mul_pos (c.k_pos l) hq.1) (by linarith [hq.2])
  linarith

lemma ends (l : ℝ) : c.B l 0 = c.be l ∧ c.B l 1 = c.al l ∧ c.C l 0 = c.be l ∧ c.C l 1 = 1 := by
  have b0 : c.B l 0 = c.be l := by simp [B]
  have b1 := (c.al_end l).2
  refine ⟨b0, b1, by simp [C, b0, c.A_zero], ?_⟩
  unfold C; rw [b1, c.A_one]; ring

end Cell

/-- Inverse of a family of increasing functions on `[0,1]`, continuous in parameter and value. -/
lemma exists_inverse (f : ℝ → ℝ → ℝ) (hf : Continuous fun z : ℝ × ℝ => f z.1 z.2)
    (hm : ∀ l, StrictMonoOn (f l) (Icc 0 1)) :
    ∃ g : ℝ → ℝ → ℝ, (Continuous fun z : ℝ × ℝ => g z.1 z.2) ∧
      ∀ l u, u ∈ Icc (f l 0) (f l 1) → g l u ∈ Icc (0:ℝ) 1 ∧ f l (g l u) = u := by
  have h01 : ∀ l, f l 0 ≤ f l 1 := fun l =>
    (hm l).monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  set cl : ℝ × ℝ → ℝ := fun z => max (f z.1 0) (min z.2 (f z.1 1)) with hcl
  have hclm : ∀ z : ℝ × ℝ, cl z ∈ Icc (f z.1 0) (f z.1 1) := fun z =>
    ⟨le_max_left _ _, max_le (h01 _) (min_le_right _ _)⟩
  have c0 : Continuous fun z : ℝ × ℝ => f z.1 0 := hf.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1, (0:ℝ)))
  have c1 : Continuous fun z : ℝ × ℝ => f z.1 1 := hf.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1, (1:ℝ)))
  have ccl : Continuous cl := c0.max (continuous_snd.min c1)
  obtain ⟨r, hr, h⟩ := root_continuous (X := ℝ × ℝ) (fun z q => f z.1 q - cl z)
    ((hf.comp (by fun_prop : Continuous fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2))).sub
      (ccl.comp continuous_fst)) (fun _ => 0) (fun _ => 1) continuous_const continuous_const
    (fun _ => zero_le_one) (fun z a ha b hb hab => by
      have := hm z.1 ha hb hab
      linarith) (fun z => by have := (hclm z).1; linarith) (fun z => by have := (hclm z).2; linarith)
  refine ⟨fun l u => r (l, u), hr, fun l u hu => ?_⟩
  have e : cl (l, u) = u := by
    simp only [hcl]; rw [min_eq_left hu.2, max_eq_right hu.1]
  have h' := h (l, u)
  rw [e] at h'
  exact ⟨h'.1, by linarith [h'.2]⟩

namespace Cell
variable (c : Cell)

/-- The fold map `u ↦ q`. -/
lemma exists_q : ∃ qf : ℝ → ℝ → ℝ, (Continuous fun z : ℝ × ℝ => qf z.1 z.2) ∧
    ∀ l, (qf l 0 = 0 ∧ qf l 1 = 1) ∧ ∀ u ∈ Icc (0:ℝ) 1, qf l u ∈ Icc (0:ℝ) 1 ∧
      ∀ t ∈ Icc (0:ℝ) 1, (qf l u ≤ t ↔ u ≤ c.A l t ∨ (c.B l t ≤ u ∧ u ≤ c.C l t)) := by
  have hk : Continuous fun z : ℝ × ℝ => c.k z.1 := c.k_cont.comp continuous_fst
  have cB : Continuous fun z : ℝ × ℝ => c.B z.1 z.2 := by unfold B be; fun_prop
  have cC : Continuous fun z : ℝ × ℝ => c.C z.1 z.2 := (cB.add continuous_snd).sub c.A_cont
  obtain ⟨IA, cIA, hIA⟩ := exists_inverse c.A c.A_cont c.A_mono
  obtain ⟨IB, cIB, hIB⟩ := exists_inverse (fun l q => -c.B l q) cB.neg (fun l => (c.B_anti l).neg)
  obtain ⟨IC, cIC, hIC⟩ := exists_inverse c.C cC c.C_mono
  set qf : ℝ → ℝ → ℝ := fun l u => if u ≤ c.al l then IA l u
    else if u ≤ c.be l then IB l (-u) else IC l u with hqf
  have h0I : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have albe : ∀ l, 1/4 ≤ c.al l ∧ c.al l < c.be l ∧ c.be l ≤ 3/4 := fun l => c.al_be l h0I
  have sA : ∀ l u, u ∈ Icc 0 (c.al l) → IA l u ∈ Icc (0:ℝ) 1 ∧ c.A l (IA l u) = u := fun l u hu =>
    hIA l u (by rwa [c.A_zero, c.A_one])
  have sB : ∀ l u, u ∈ Icc (c.al l) (c.be l) → IB l (-u) ∈ Icc (0:ℝ) 1 ∧ c.B l (IB l (-u)) = u := by
    intro l u hu
    have := hIB l (-u) (by
      rw [(c.ends l).1, (c.ends l).2.1]
      exact ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩)
    exact ⟨this.1, neg_injective this.2⟩
  have sC : ∀ l u, u ∈ Icc (c.be l) 1 → IC l u ∈ Icc (0:ℝ) 1 ∧ c.C l (IC l u) = u := fun l u hu =>
    hIC l u (by rwa [(c.ends l).2.2.1, (c.ends l).2.2.2])
  have invA : ∀ l, ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, c.A l t = c.A l x → t = x :=
    fun l t ht x hx h => (c.A_mono l).injOn ht hx h
  have e1 : ∀ l, IA l (c.al l) = 1 := fun l => by
    have h := sA l (c.al l) ⟨by linarith [(albe l).1], le_rfl⟩
    exact invA l _ h.1 _ h1I (by rw [h.2, c.A_one])
  have e2 : ∀ l, IB l (-c.al l) = 1 := fun l => by
    have h := sB l (c.al l) ⟨le_rfl, (albe l).2.1.le⟩
    exact (c.B_anti l).injOn h.1 h1I (by rw [h.2, (c.ends l).2.1])
  have e3 : ∀ l, IB l (-c.be l) = 0 := fun l => by
    have h := sB l (c.be l) ⟨(albe l).2.1.le, le_rfl⟩
    exact (c.B_anti l).injOn h.1 h0I (by rw [h.2, (c.ends l).1])
  have e4 : ∀ l, IC l (c.be l) = 0 := fun l => by
    have h := sC l (c.be l) ⟨le_rfl, by linarith [(albe l).2.2]⟩
    exact (c.C_mono l).injOn h.1 h0I (by rw [h.2, (c.ends l).2.2.1])
  have cal : Continuous fun z : ℝ × ℝ => c.al z.1 := by unfold al; fun_prop
  have cbe : Continuous fun z : ℝ × ℝ => c.be z.1 := by unfold be; fun_prop
  have cIBn : Continuous fun z : ℝ × ℝ => IB z.1 (-z.2) :=
    cIB.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1, -z.2))
  have cin : Continuous fun z : ℝ × ℝ => if z.2 ≤ c.be z.1 then IB z.1 (-z.2) else IC z.1 z.2 := by
    refine continuous_if_le continuous_snd cbe cIBn.continuousOn cIC.continuousOn fun z hz => ?_
    rw [hz, e3, e4]
  have cqf : Continuous fun z : ℝ × ℝ => qf z.1 z.2 := by
    refine continuous_if_le continuous_snd cal cIA.continuousOn cin.continuousOn fun z hz => ?_
    rw [hz, if_pos (albe z.1).2.1.le, e1, e2]
  refine ⟨qf, cqf, fun l => ⟨⟨?_, ?_⟩, fun u hu => ?_⟩⟩
  · have h := sA l 0 ⟨le_rfl, by linarith [(albe l).1]⟩
    simp only [hqf]
    rw [if_pos (by linarith [(albe l).1] : (0:ℝ) ≤ c.al l)]
    exact invA l _ h.1 _ h0I (by rw [h.2, c.A_zero])
  · have h := sC l 1 ⟨by linarith [(albe l).2.2], le_rfl⟩
    have a : ¬ (1:ℝ) ≤ c.al l := by have := (albe l).2.1; have := (albe l).2.2; linarith
    have b : ¬ (1:ℝ) ≤ c.be l := by have := (albe l).2.2; linarith
    simp only [hqf]
    rw [if_neg a, if_neg b]
    exact (c.C_mono l).injOn h.1 h1I (by rw [h.2, (c.ends l).2.2.2])
  have rng : ∀ t ∈ Icc (0:ℝ) 1, c.A l t ≤ c.al l ∧ c.al l ≤ c.B l t ∧ c.be l ≤ c.C l t := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · rw [← c.A_one]; exact (c.A_mono l).monotoneOn ht h1I ht.2
    · rw [← (c.ends l).2.1]; exact (c.B_anti l).antitoneOn ht h1I ht.2
    · rw [← (c.ends l).2.2.1]; exact (c.C_mono l).monotoneOn h0I ht ht.1
  by_cases ha : u ≤ c.al l
  · have h := sA l u ⟨hu.1, ha⟩
    have eq : qf l u = IA l u := by simp only [hqf]; rw [if_pos ha]
    rw [eq]
    refine ⟨h.1, fun t ht => ?_⟩
    have key : IA l u ≤ t ↔ u ≤ c.A l t := by
      have := (c.A_mono l).le_iff_le h.1 ht
      rw [h.2] at this; exact this.symm
    rw [key]
    refine ⟨Or.inl, fun hh => hh.elim id fun hh => ?_⟩
    have hb : c.B l t = c.al l := le_antisymm (hh.1.trans ha) (rng t ht).2.1
    have : t = 1 := (c.B_anti l).injOn ht h1I (by rw [hb, (c.ends l).2.1])
    rw [this, c.A_one]; exact ha
  push_neg at ha
  by_cases hb : u ≤ c.be l
  · have h := sB l u ⟨ha.le, hb⟩
    have eq : qf l u = IB l (-u) := by simp only [hqf]; rw [if_neg (not_le.2 ha), if_pos hb]
    rw [eq]
    refine ⟨h.1, fun t ht => ?_⟩
    have key : IB l (-u) ≤ t ↔ c.B l t ≤ u := by
      have := (c.B_anti l).le_iff_ge ht h.1
      rw [h.2] at this; exact this.symm
    rw [key]
    constructor
    · intro hh; exact Or.inr ⟨hh, hb.trans (rng t ht).2.2⟩
    · rintro (hh | hh)
      · exact absurd (hh.trans (rng t ht).1) (not_le.2 ha)
      · exact hh.1
  push_neg at hb
  have h := sC l u ⟨hb.le, hu.2⟩
  have eq : qf l u = IC l u := by simp only [hqf]; rw [if_neg (not_le.2 ha), if_neg (not_le.2 hb)]
  rw [eq]
  refine ⟨h.1, fun t ht => ?_⟩
  have key : IC l u ≤ t ↔ u ≤ c.C l t := by
    have := (c.C_mono l).le_iff_le h.1 ht
    rw [h.2] at this; exact this.symm
  rw [key]
  have hBu : c.B l t ≤ u := by
    refine le_trans ?_ hb.le
    rw [← (c.ends l).1]; exact (c.B_anti l).antitoneOn h0I ht ht.1
  constructor
  · intro hh; exact Or.inr ⟨hBu, hh⟩
  · rintro (hh | hh)
    · exact absurd (hh.trans (rng t ht).1) (not_le.2 ha)
    · exact hh.2

noncomputable def qf : ℝ → ℝ → ℝ := Classical.choose c.exists_q
lemma qf_cont : Continuous fun z : ℝ × ℝ => c.qf z.1 z.2 := (Classical.choose_spec c.exists_q).1
lemma qf_spec (l : ℝ) : (c.qf l 0 = 0 ∧ c.qf l 1 = 1) ∧ ∀ u ∈ Icc (0:ℝ) 1, c.qf l u ∈ Icc (0:ℝ) 1 ∧
    ∀ t ∈ Icc (0:ℝ) 1, (c.qf l u ≤ t ↔ u ≤ c.A l t ∨ (c.B l t ≤ u ∧ u ≤ c.C l t)) :=
  (Classical.choose_spec c.exists_q).2 l

/-- Under `u` uniform, `q` is uniform and the mean of `Q l u` given `q` is the price `pr l q`. -/
theorem fold_identity (l : ℝ) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ u in Ioc (0:ℝ) 1, g (c.qf l u) = ∫ q in Ioc (0:ℝ) 1, g q) ∧
    (∫ u in Ioc (0:ℝ) 1, g (c.qf l u) * c.Q l u = ∫ q in Ioc (0:ℝ) 1, g q * c.pr l q) := by
  set lam : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1) with hlam
  have hqc : Continuous (c.qf l) := c.qf_cont.comp (by fun_prop : Continuous fun u : ℝ => (l, u))
  have hqm := hqc.measurable
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have albe := c.al_be l h01
  -- the set where q ≤ t
  have hset : ∀ t ∈ Icc (0:ℝ) 1, (c.qf l ⁻¹' Iic t ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume]
      (Ioc 0 (c.A l t) ∪ Ioc (c.B l t) (c.C l t) : Set ℝ) ∧
      0 ≤ c.A l t ∧ c.A l t ≤ c.B l t ∧ c.B l t ≤ c.C l t ∧ c.C l t ≤ 1 := by
    intro t ht
    have a0 : 0 ≤ c.A l t := by
      rw [← c.A_zero l]; exact (c.A_mono l).monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1
    have a1 : c.A l t ≤ c.al l := by
      rw [← c.A_one]; exact (c.A_mono l).monotoneOn ht h01 ht.2
    have b1 : c.al l ≤ c.B l t := by
      rw [← (c.ends l).2.1]; exact (c.B_anti l).antitoneOn ht h01 ht.2
    have b2 : c.B l t ≤ c.be l := by
      rw [← (c.ends l).1]; exact (c.B_anti l).antitoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1
    have c2 : c.be l ≤ c.C l t := by
      rw [← (c.ends l).2.2.1]; exact (c.C_mono l).monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1
    have c3 : c.C l t ≤ 1 := by
      rw [← (c.ends l).2.2.2]; exact (c.C_mono l).monotoneOn ht h01 ht.2
    refine ⟨?_, a0, a1.trans b1, b2.trans c2, c3⟩
    have hne : ∀ᵐ u : ℝ, u ≠ c.B l t :=
      measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := c.B l t))
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (Real.volume_singleton (a := c.B l t))
      rintro u ⟨⟨h1, h2⟩, h3⟩
      have h4 := ((c.qf_spec l).2 u ⟨h2.1.le, h2.2⟩).2 t ht |>.1 h1
      rcases h4 with h | h
      · exact absurd (Or.inl ⟨h2.1, h⟩) h3
      · rcases h.1.eq_or_lt with e | e
        · exact e.symm
        · exact absurd (Or.inr ⟨e, h.2⟩) h3
    · rw [diff_eq_empty.2, measure_empty]
      rintro u (h | h)
      · have hu : u ∈ Icc (0:ℝ) 1 := ⟨h.1.le, by linarith [h.2, albe.2.1, albe.2.2]⟩
        exact ⟨((c.qf_spec l).2 u hu).2 t ht |>.2 (Or.inl h.2), h.1, hu.2⟩
      · have hu : u ∈ Icc (0:ℝ) 1 := ⟨by linarith [h.1, albe.1], h.2.trans c3⟩
        exact ⟨((c.qf_spec l).2 u hu).2 t ht |>.2 (Or.inr ⟨h.1.le, h.2⟩), by linarith [h.1, albe.1],
          hu.2⟩
  -- integrals over {q ≤ t}
  have hint : ∀ (f : ℝ → ℝ), Continuous f → ∀ t ∈ Icc (0:ℝ) 1,
      ∫ u in c.qf l ⁻¹' Iic t, f u ∂lam =
        (∫ u in (0:ℝ)..(c.A l t), f u) + ∫ u in (c.B l t)..(c.C l t), f u := by
    intro f hf t ht
    obtain ⟨he, a0, ab, bc, -⟩ := hset t ht
    rw [hlam, Measure.restrict_restrict (hqm measurableSet_Iic), setIntegral_congr_set he,
      setIntegral_union (Ioc_disjoint_Ioc_of_le ab) measurableSet_Ioc hf.integrableOn_Ioc
        hf.integrableOn_Ioc, ← intervalIntegral.integral_of_le a0,
      ← intervalIntegral.integral_of_le bc]
  have hq01 : ∀ᵐ u ∂lam, c.qf l u ∈ Icc (0:ℝ) 1 := by
    rw [hlam]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact ((c.qf_spec l).2 u (Ioc_subset_Icc_self hu)).1
  -- two measures that agree on half lines
  have main : ∀ (f h : ℝ → ℝ), Continuous f → Continuous h → (∀ u ∈ Ioc (0:ℝ) 1, 0 ≤ f u) →
      (∀ u ∈ Ioc (0:ℝ) 1, 0 ≤ h u) → (∀ t ∈ Icc (0:ℝ) 1,
        (∫ u in (0:ℝ)..(c.A l t), f u) + (∫ u in (c.B l t)..(c.C l t), f u) =
          ∫ s in (0:ℝ)..t, h s) →
      ∫ u, g (c.qf l u) * f u ∂lam = ∫ q, g q * h q ∂lam := by
    intro f h hf hh hf0 hh0 heq
    have hfm : Measurable fun u => ENNReal.ofReal (f u) := by
      exact ENNReal.measurable_ofReal.comp hf.measurable
    have hhm : Measurable fun u => ENNReal.ofReal (h u) := by
      exact ENNReal.measurable_ofReal.comp hh.measurable
    have hfi : Integrable f lam := hf.integrableOn_Ioc
    have hhi : Integrable h lam := hh.integrableOn_Ioc
    have hf0' : 0 ≤ᵐ[lam] f := by
      rw [hlam]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hf0 u hu
    have hh0' : 0 ≤ᵐ[lam] h := by
      rw [hlam]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hh0 u hu
    have : IsFiniteMeasure (lam.withDensity fun u => ENNReal.ofReal (f u)) :=
      isFiniteMeasure_withDensity_ofReal hfi.2
    have val : ∀ (f : ℝ → ℝ) (S : Set ℝ), Integrable f lam → 0 ≤ᵐ[lam] f → MeasurableSet S →
        (lam.withDensity fun u => ENNReal.ofReal (f u)) S = ENNReal.ofReal (∫ u in S, f u ∂lam) := by
      intro f S hi h0 hS
      rw [withDensity_apply _ hS, ofReal_integral_eq_lintegral_ofReal hi.restrict
        (ae_restrict_of_ae h0)]
    have hμ : (lam.withDensity fun u => ENNReal.ofReal (f u)).map (c.qf l) =
        lam.withDensity fun q => ENNReal.ofReal (h q) := by
      refine Measure.ext_of_Iic _ _ fun t => ?_
      rw [Measure.map_apply hqm measurableSet_Iic, val f _ hfi hf0' (hqm measurableSet_Iic),
        val h _ hhi hh0' measurableSet_Iic]
      congr 1
      have mid : ∀ t ∈ Icc (0:ℝ) 1, ∫ u in c.qf l ⁻¹' Iic t, f u ∂lam = ∫ q in Iic t, h q ∂lam := by
        intro t ht
        have e : Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 t := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
        rw [hint f hf t ht, heq t ht, intervalIntegral.integral_of_le ht.1, hlam,
          Measure.restrict_restrict measurableSet_Iic, e]
      rcases lt_or_ge t 0 with ht | ht
      · have z1 : lam (c.qf l ⁻¹' Iic t) = 0 := by
          refine measure_mono_null (fun u hu => ?_) (ae_iff.1 hq01)
          exact fun h => absurd (h.1.trans hu) (not_le.2 ht)
        have z2 : lam (Iic t) = 0 := by
          rw [hlam, Measure.restrict_apply measurableSet_Iic]
          refine measure_mono_null (fun u hu => ?_) measure_empty
          exact absurd (hu.2.1.trans_le hu.1) (not_lt.2 ht.le)
        rw [setIntegral_measure_zero _ z1, setIntegral_measure_zero _ z2]
      rcases le_or_gt t 1 with ht1 | ht1
      · exact mid t ⟨ht, ht1⟩
      · have a1 : (c.qf l ⁻¹' Iic t : Set ℝ) =ᵐ[lam] c.qf l ⁻¹' Iic 1 := by
          refine eventuallyEq_set.2 ?_
          filter_upwards [hq01] with u hu
          exact ⟨fun _ => hu.2, fun _ => hu.2.trans ht1.le⟩
        have a2 : (Iic t : Set ℝ) =ᵐ[lam] Iic 1 := by
          refine eventuallyEq_set.2 ?_
          rw [hlam]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact ⟨fun _ => hu.2, fun _ => hu.2.trans ht1.le⟩
        rw [setIntegral_congr_set a1, setIntegral_congr_set a2]
        exact mid 1 h01
    have conv : ∀ (f k : ℝ → ℝ), Measurable f → 0 ≤ᵐ[lam] f →
        ∫ u, k u ∂(lam.withDensity fun u => ENNReal.ofReal (f u)) = ∫ u, k u * f u ∂lam := by
      intro f k hf h0
      rw [integral_withDensity_eq_integral_toReal_smul
        (by exact ENNReal.measurable_ofReal.comp hf) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      filter_upwards [h0] with u hu
      rw [ENNReal.toReal_ofReal hu, smul_eq_mul, mul_comm]
    rw [← conv f (fun u => g (c.qf l u)) hf.measurable hf0', ← conv h g hh.measurable hh0', ← hμ,
      integral_map hqm.aemeasurable hg.aestronglyMeasurable]
  constructor
  · have h := main (fun _ => 1) (fun _ => 1) continuous_const continuous_const
      (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (fun t ht => by
        simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
        unfold C; ring)
    simpa using h
  · have hpc := c.pr_cont_x l
    refine main (c.Q l) (c.pr l) (c.Q_cont l) hpc (fun u hu => ?_)
      (fun u hu => (c.pr_mem l (Ioc_subset_Icc_self hu)).1) (fun t ht => ?_)
    · rw [← c.Q0 l]; exact (c.Q_mono l).monotone hu.1.le
    · have h := (c.A_spec l ht).2
      unfold G H QI at h
      have i : ∀ x y, IntervalIntegrable (c.Q l) volume x y := fun x y =>
        (c.Q_cont l).intervalIntegrable x y
      rw [← h, ← intervalIntegral.integral_interval_sub_left (i 0 (c.C l t)) (i 0 (c.B l t))]
      unfold C; ring

end Cell

/-! ## Claim (B), part 3: the equilibrium in the normal model -/

/-- A map that separates points (up to a constant) has null preimages of null sets. -/
lemma null_of_expanding (s N : Set ℝ) (f : ℝ → ℝ) (K : NNReal)
    (h : ∀ x ∈ s, ∀ y ∈ s, |x - y| ≤ K * |f x - f y|) (hN : volume N = 0) :
    volume (s ∩ f ⁻¹' N) = 0 := by
  have hinj : Set.InjOn f s := by
    intro x hx y hy e
    have := h x hx y hy
    rw [e, sub_self, abs_zero, mul_zero] at this
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
  set g := Function.invFunOn f s with hg
  have hlip : LipschitzOnWith K g (N ∩ f '' s) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    obtain ⟨x, hx, rfl⟩ := ha.2
    obtain ⟨y, hy, rfl⟩ := hb.2
    rw [hg, hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy, Real.dist_eq, Real.dist_eq]
    exact h x hx y hy
  have hsub : s ∩ f ⁻¹' N ⊆ g '' (N ∩ f '' s) := fun x hx =>
    ⟨f x, ⟨hx.2, x, hx.1, rfl⟩, hinj.leftInvOn_invFunOn hx.1⟩
  refine measure_mono_null hsub ?_
  have := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, measure_mono_null inter_subset_left hN, mul_zero] at this
  exact nonpos_iff_eq_zero.1 this

/-- The frequency of ones of the price code at mix `l`. -/
noncomputable def thf (l : ℝ) : ℝ := 1/2 + l / (4 * (1 + |l|))
/-- and the mix recovered from the frequency. -/
noncomputable def thInv (f : ℝ) : ℝ := (4 * f - 2) / (1 - |4 * f - 2|)

lemma thInv_thf (l : ℝ) : thInv (thf l) = l := by
  have h : (0:ℝ) < 1 + |l| := by positivity
  have e : 4 * thf l - 2 = l / (1 + |l|) := by unfold thf; field_simp; ring
  unfold thInv
  rw [e, abs_div, abs_of_pos h]
  have e2 : 1 - |l| / (1 + |l|) = 1 / (1 + |l|) := by field_simp; ring
  rw [e2]; field_simp

lemma thf_mem (l : ℝ) : thf l ∈ Ioo (1/4 : ℝ) (3/4) := by
  have h : (0:ℝ) < 4 * (1 + |l|) := by positivity
  have h1 : -(1/4) < l / (4 * (1 + |l|)) := by
    rw [lt_div_iff₀ h]; nlinarith [neg_abs_le l]
  have h2 : l / (4 * (1 + |l|)) < 1/4 := by
    rw [div_lt_iff₀ h]; nlinarith [le_abs_self l]
  unfold thf; exact ⟨by linarith, by linarith⟩

section CellData
variable (δ : ℝ) (k : ℤ)

/-- Weight of the value `v = δ (k + x)` given mix `l`: `exp (-3 v² / 2 + 2 l v)`. -/
noncomputable def W (l v : ℝ) : ℝ := Real.exp (-(3/2) * v ^ 2 + 2 * l * v)
noncomputable def rho (l x : ℝ) : ℝ := W l (δ * (k + x))
noncomputable def Zc (l : ℝ) : ℝ := ∫ x in (0:ℝ)..1, rho δ k l x
noncomputable def dens (l x : ℝ) : ℝ := rho δ k l (clamp x) / Zc δ k l
noncomputable def Phi (l x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, dens δ k l t
noncomputable def Db (l : ℝ) : ℝ := |δ| * (3 * |δ| * (|(k:ℝ)| + 1) + 2 * |l|)

lemma rho_cont : Continuous fun z : ℝ × ℝ => rho δ k z.1 z.2 := by
  unfold rho W; fun_prop

lemma Zc_cont : Continuous (Zc δ k) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun l x => rho δ k l x) (rho_cont δ k) 0 1

lemma Zc_pos (l : ℝ) : 0 < Zc δ k l :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (((rho_cont δ k).comp (by fun_prop : Continuous fun x : ℝ => (l, x))).intervalIntegrable _ _)
    (fun _ _ => Real.exp_pos _) zero_lt_one

lemma rho_ratio (l : ℝ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    rho δ k l x ≤ Real.exp (Db δ k l) * rho δ k l y := by
  unfold rho W
  rw [← Real.exp_add, Real.exp_le_exp]
  have e : -(3/2) * (δ * (k + x)) ^ 2 + 2 * l * (δ * (k + x)) =
      (δ * (x - y)) * (-(3/2) * δ * (2 * k + x + y) + 2 * l) +
      (-(3/2) * (δ * (k + y)) ^ 2 + 2 * l * (δ * (k + y))) := by ring
  rw [e]
  refine add_le_add ((le_abs_self _).trans ?_) le_rfl
  rw [abs_mul, abs_mul δ]
  have h1 : |x - y| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have h2 : |-(3/2) * δ * (2 * k + x + y) + 2 * l| ≤ 3 * |δ| * (|(k:ℝ)| + 1) + 2 * |l| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul, abs_two]))
    have h3 : |2 * (k:ℝ) + x + y| ≤ 2 * (|(k:ℝ)| + 1) := abs_le.2
      ⟨by linarith [neg_abs_le (k:ℝ), hx.1, hy.1], by linarith [le_abs_self (k:ℝ), hx.2, hy.2]⟩
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 3/2 * |δ| by positivity)
    linarith
  unfold Db
  have := mul_le_mul (mul_le_of_le_one_right (abs_nonneg δ) h1) h2 (abs_nonneg _) (abs_nonneg δ)
  exact this

lemma dens_bounds (l x : ℝ) :
    Real.exp (-Db δ k l) ≤ dens δ k l x ∧ dens δ k l x ≤ Real.exp (Db δ k l) := by
  have hZ := Zc_pos δ k l
  have hx := clamp_mem x
  have hi : IntervalIntegrable (rho δ k l) volume 0 1 :=
    ((rho_cont δ k).comp (by fun_prop : Continuous fun x : ℝ => (l, x))).intervalIntegrable _ _
  have h1 : rho δ k l (clamp x) ≤ Real.exp (Db δ k l) * Zc δ k l := by
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (intervalIntegrable_const (c := rho δ k l (clamp x))) (hi.const_mul (Real.exp (Db δ k l)))
      (fun y hy => rho_ratio δ k l hx hy)
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at h
    simpa [Zc] using h
  have h2 : Zc δ k l ≤ Real.exp (Db δ k l) * rho δ k l (clamp x) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one hi
      (intervalIntegrable_const (c := Real.exp (Db δ k l) * rho δ k l (clamp x)))
      (fun y hy => rho_ratio δ k l hy hx)
    rw [intervalIntegral.integral_const] at h
    simpa [Zc] using h
  unfold dens
  refine ⟨?_, (div_le_iff₀ hZ).2 h1⟩
  rw [le_div_iff₀ hZ, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h2

lemma dens_cont : Continuous fun z : ℝ × ℝ => dens δ k z.1 z.2 := by
  unfold dens
  exact ((rho_cont δ k).comp (continuous_fst.prodMk (continuous_clamp.comp continuous_snd))).div
    ((Zc_cont δ k).comp continuous_fst) fun z => (Zc_pos δ k z.1).ne'

lemma dens_cont_x (l : ℝ) : Continuous (dens δ k l) :=
  ((dens_cont δ k).comp (by fun_prop : Continuous fun x : ℝ => (l, x)) :)

lemma Phi_deriv (l x : ℝ) : HasDerivAt (Phi δ k l) (dens δ k l x) x :=
  (dens_cont_x δ k l).integral_hasStrictDerivAt 0 x |>.hasDerivAt

lemma Phi_cont : Continuous fun z : ℝ × ℝ => Phi δ k z.1 z.2 := by
  have h : Continuous (Function.uncurry fun (z : ℝ × ℝ) (t : ℝ) => dens δ k z.1 t) :=
    ((dens_cont δ k).comp (by fun_prop : Continuous fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2)) :)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h continuous_snd

lemma Phi_zero (l : ℝ) : Phi δ k l 0 = 0 := by simp [Phi]

lemma Phi_one (l : ℝ) : Phi δ k l 1 = 1 := by
  have h : Phi δ k l 1 = ∫ x in (0:ℝ)..1, rho δ k l x / Zc δ k l := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [dens, clamp_of_mem hx]
  rw [h, intervalIntegral.integral_div]
  exact div_self (Zc_pos δ k l).ne'

lemma Phi_slope (l : ℝ) {x y : ℝ} (h : x ≤ y) :
    Real.exp (-Db δ k l) * (y - x) ≤ Phi δ k l y - Phi δ k l x := by
  have hd : Differentiable ℝ (Phi δ k l) := fun u => (Phi_deriv δ k l u).differentiableAt
  exact mul_sub_le_image_sub_of_le_deriv hd
    (fun u => by rw [(Phi_deriv δ k l u).deriv]; exact (dens_bounds δ k l u).1) h

lemma Phi_mono (l : ℝ) : StrictMono (Phi δ k l) := fun x y h => by
  have := Phi_slope δ k l h.le
  have := mul_pos (Real.exp_pos (-Db δ k l)) (sub_pos.2 h)
  linarith

lemma Db_cont : Continuous (Db δ k) := by unfold Db; fun_prop

lemma exists_Q : ∃ Q : ℝ → ℝ → ℝ, (Continuous fun z : ℝ × ℝ => Q z.1 z.2) ∧
    ∀ l u, Phi δ k l (Q l u) = u := by
  have cb : Continuous fun z : ℝ × ℝ => |z.2| * Real.exp (Db δ k z.1) :=
    continuous_snd.abs.mul (Real.continuous_exp.comp ((Db_cont δ k).comp continuous_fst))
  have hb : ∀ z : ℝ × ℝ, 0 ≤ |z.2| * Real.exp (Db δ k z.1) := fun z => by positivity
  have key : ∀ z : ℝ × ℝ,
      Real.exp (-Db δ k z.1) * (|z.2| * Real.exp (Db δ k z.1)) = |z.2| := fun z => by
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  obtain ⟨r, hr, h⟩ := root_continuous (X := ℝ × ℝ) (fun z q => Phi δ k z.1 q - z.2)
    (((Phi_cont δ k).comp (by fun_prop : Continuous fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2))).sub
      (by fun_prop : Continuous fun w : (ℝ × ℝ) × ℝ => w.1.2))
    (fun z => -(|z.2| * Real.exp (Db δ k z.1))) (fun z => |z.2| * Real.exp (Db δ k z.1))
    cb.neg cb (fun z => by linarith [hb z])
    (fun z a _ b _ hab => by
      have := Phi_mono δ k z.1 hab
      linarith)
    (fun z => by
      have h1 := Phi_slope δ k z.1 (x := -(|z.2| * Real.exp (Db δ k z.1))) (y := 0)
        (by linarith [hb z])
      rw [Phi_zero, zero_sub, zero_sub, neg_neg, key] at h1
      linarith [neg_abs_le z.2])
    (fun z => by
      have h1 := Phi_slope δ k z.1 (x := 0) (y := |z.2| * Real.exp (Db δ k z.1)) (hb z)
      rw [Phi_zero, sub_zero, sub_zero, key] at h1
      linarith [le_abs_self z.2])
  exact ⟨fun l u => r (l, u), hr, fun l u => by linarith [(h (l, u)).2]⟩

noncomputable def Qc : ℝ → ℝ → ℝ := Classical.choose (exists_Q δ k)
lemma Qc_cont : Continuous fun z : ℝ × ℝ => Qc δ k z.1 z.2 := (Classical.choose_spec (exists_Q δ k)).1
lemma Phi_Qc (l u : ℝ) : Phi δ k l (Qc δ k l u) = u := (Classical.choose_spec (exists_Q δ k)).2 l u
lemma Qc_Phi (l x : ℝ) : Qc δ k l (Phi δ k l x) = x := (Phi_mono δ k l).injective (Phi_Qc δ k l _)

lemma Qc_deriv (l u : ℝ) : ∃ d, HasDerivAt (Qc δ k l) d u ∧
    Real.exp (-Db δ k l) ≤ d ∧ d ≤ Real.exp (Db δ k l) := by
  have hb := dens_bounds δ k l (Qc δ k l u)
  have h0 : 0 < dens δ k l (Qc δ k l u) := (Real.exp_pos _).trans_le hb.1
  have hc : ContinuousAt (Qc δ k l) u :=
    ((Qc_cont δ k).comp (by fun_prop : Continuous fun u : ℝ => (l, u))).continuousAt
  refine ⟨_, HasDerivAt.of_local_left_inverse hc (Phi_deriv δ k l _) h0.ne'
    (Eventually.of_forall fun y => Phi_Qc δ k l y), ?_, ?_⟩
  · rw [Real.exp_neg]; exact inv_anti₀ h0 hb.2
  · have := inv_anti₀ (Real.exp_pos _) hb.1
    rwa [← Real.exp_neg, neg_neg] at this

/-- The data of the cell `[δ k, δ (k+1)]`. -/
noncomputable def cellOf : Cell where
  Q := Qc δ k
  m l := Real.exp (-Db δ k l)
  M l := Real.exp (Db δ k l)
  n l := 15 + 8 * Db δ k l
  th := thf
  Qc := Qc_cont δ k
  mc := Real.continuous_exp.comp (Db_cont δ k).neg
  Mc := Real.continuous_exp.comp (Db_cont δ k)
  nc := continuous_const.add (continuous_const.mul (Db_cont δ k))
  thc := by
    unfold thf
    refine continuous_const.add (continuous_id.div
      (continuous_const.mul (continuous_const.add continuous_abs)) fun l => ?_)
    exact (by positivity : (0:ℝ) < 4 * (1 + |l|)).ne'
  Q0 l := by
    have := Qc_Phi δ k l 0
    rwa [Phi_zero] at this
  Q1 l := by
    have := Qc_Phi δ k l 1
    rwa [Phi_one] at this
  m0 l := Real.exp_pos _
  m1 l := Real.exp_le_one_iff.2 (neg_nonpos.2 (by unfold Db; positivity))
  M1 l := Real.one_le_exp (by unfold Db; positivity)
  Qd := Qc_deriv δ k
  th_mem := thf_mem
  n1 l := by
    have : 0 ≤ Db δ k l := by unfold Db; positivity
    linarith
  small l := by
    have hD : 0 ≤ Db δ k l := by unfold Db; positivity
    set D := Db δ k l with hDD
    set N := ⌊15 + 8 * D⌋₊ with hN
    have hNr : 14 + 8 * D ≤ (N:ℝ) := by
      have := Nat.lt_floor_add_one (15 + 8 * D)
      rw [← hN] at this; linarith
    have e : Real.exp (-D) ^ 3 / (8400 * Real.exp D ^ 2) = Real.exp (-(5 * D)) / 8400 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, div_mul_eq_div_div_swap, ← Real.exp_sub]
      congr 2; push_cast; ring
    rw [e]
    have h2 : (1/2 : ℝ) ^ N = Real.exp (-(N * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
    have h3 : (N:ℝ) * Real.log 2 ≥ 14 * Real.log 2 + 5 * D := by
      have l2 := Real.log_two_gt_d9
      have a := mul_le_mul_of_nonneg_right hNr (Real.log_pos one_lt_two).le
      have b := mul_le_mul_of_nonneg_right l2.le hD
      nlinarith
    have h4 : Real.exp (-(14 * Real.log 2)) = 1 / 16384 := by
      have : (14:ℝ) * Real.log 2 = ((14:ℕ):ℝ) * Real.log 2 := by norm_num
      rw [this, Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]; norm_num
    rw [h2]
    have h5 : Real.exp (-(N * Real.log 2)) ≤ Real.exp (-(14 * Real.log 2)) * Real.exp (-(5 * D)) := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith
    refine h5.trans ?_
    rw [h4]
    have := Real.exp_pos (-(5 * D))
    linarith

end CellData

namespace Cell
variable (c : Cell)

lemma pr_zero (l : ℝ) : c.pr l 0 = 0 := by
  have h : c.tau l (clamp 0) = 0 := by
    rw [clamp_of_nonpos le_rfl]; simp [tau]
  unfold pr
  rw [h, c.p0_zero, S_zero (c.seq_good l)]

lemma pr_one (l : ℝ) : c.pr l 1 = 1 := by
  have h : c.tau l (clamp 1) = 1 := by
    rw [clamp_of_one_le le_rfl]
    have := c.tau_g l (x := 1) ⟨zero_le_one, le_rfl⟩
    simpa using this
  unfold pr
  rw [h, c.p0_one]
  have := S_symm (c.seq l) 0
  rw [sub_zero, S_zero (c.seq_good l), sub_zero] at this
  exact this

lemma pr_mem_all (l q : ℝ) : c.pr l q ∈ Icc (0:ℝ) 1 := by
  have e : c.pr l q = c.pr l (clamp q) := by
    unfold pr; rw [clamp_of_mem (clamp_mem q)]
  rw [e]; exact c.pr_mem l (clamp_mem q)

/-- For a.e. `q` the mix can be read off the price. -/
lemma ae_freq_pr (l : ℝ) : ∀ᵐ q ∂U, freqOf (c.pr l q) = c.th l := by
  have hS := ae_freqOf_S (c.seq_good l) (⌊c.n l⌋₊ + 2) (c.th l) (c.seq_tail l)
    (by linarith [(c.th_mem l).2]) (fun i hi => c.seq_fair l i (by
      have := Nat.le_floor (show ((1:ℕ):ℝ) ≤ c.n l by exact_mod_cast c.n1 l)
      omega))
  set N := {x : ℝ | ¬(x ∈ Ioc (0:ℝ) 1 → freqOf (S (c.seq l) x) = c.th l)} with hN
  have hN0 : volume N = 0 := by
    rw [U, ae_restrict_iff' measurableSet_Ioc, ae_iff] at hS
    exact hS
  have hexp : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |x - y| ≤ (Real.toNNReal (15 / (2 * c.m l)) : ℝ) *
        |c.p0 l (c.tau l x) - c.p0 l (c.tau l y)| := by
    intro x hx y hy
    have hm := c.m0 l
    rw [Real.coe_toNNReal _ (by positivity)]
    wlog h : c.tau l x ≤ c.tau l y generalizing x y
    · have := this y hy x hx (le_of_not_ge h)
      rwa [abs_sub_comm, abs_sub_comm (c.p0 l _)]
    obtain ⟨mx, ex⟩ := c.tau_spec l hx
    obtain ⟨my, ey⟩ := c.tau_spec l hy
    have g := c.g_mono l mx my h
    rw [ex, ey] at g
    have s := (c.p0_slope l mx my h).1
    have s0 : 0 ≤ c.p0 l (c.tau l y) - c.p0 l (c.tau l x) :=
      le_trans (mul_nonneg (by positivity) (by linarith)) s
    have hxy : 0 ≤ y - x := le_trans (by linarith) g.1
    rw [abs_sub_comm, abs_of_nonneg hxy, abs_sub_comm (c.p0 l _), abs_of_nonneg s0,
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left g.2 hm.le
    linarith
  have hbad := null_of_expanding (Icc (0:ℝ) 1) N (fun q => c.p0 l (c.tau l q)) _ hexp hN0
  rw [U, ae_restrict_iff' measurableSet_Ioc, ae_iff]
  have h0 : ∀ᵐ q : ℝ, q ≠ 1 := measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := 1))
  refine measure_mono_null ?_ (measure_union_null hbad (ae_iff.1 h0))
  intro q hq
  simp only [mem_setOf_eq, Classical.not_imp] at hq
  obtain ⟨hq1, hq2⟩ := hq
  by_cases h1 : q = 1
  · exact Or.inr (not_not.2 h1)
  left
  have hqI : q ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hq1
  refine ⟨hqI, ?_⟩
  obtain ⟨mx, ex⟩ := c.tau_spec l hqI
  have hx0 : 0 < c.tau l q := by
    refine lt_of_le_of_ne mx.1 fun e => ?_
    rw [← e] at ex; norm_num at ex; exact hq1.1.ne ex
  have hp : c.p0 l (c.tau l q) ∈ Ioc (0:ℝ) 1 := by
    refine ⟨?_, (c.p0_mem l mx).2⟩
    have := (c.p0_slope l ⟨le_rfl, zero_le_one⟩ mx mx.1).1
    rw [c.p0_zero, sub_zero, sub_zero] at this
    exact lt_of_lt_of_le (mul_pos (by have := c.m0 l; positivity) hx0) this
  refine fun h => hq2 ?_
  have := h hp
  unfold pr
  rwa [clamp_of_mem hqI]

end Cell

section Price
variable (δ : ℝ)

/-- Price on the cell `k` (rescaled coordinate clamped to `[0,1]`). -/
noncomputable def Pk (k : ℤ) (z : ℝ × ℝ) : ℝ :=
  δ * (k + (cellOf δ k).pr z.2 ((cellOf δ k).qf z.2 (Phi δ k z.2 (clamp (z.1 / δ - k)))))

/-- The price, as a function of value and mix `l = v - z`. -/
noncomputable def P0 (z : ℝ × ℝ) : ℝ := Pk δ ⌊z.1 / δ⌋ z

lemma Pk_cont (k : ℤ) : Continuous (Pk δ k) := by
  have h1 : Continuous fun z : ℝ × ℝ => Phi δ k z.2 (clamp (z.1 / δ - k)) :=
    ((Phi_cont δ k).comp (continuous_snd.prodMk (continuous_clamp.comp
      ((continuous_fst.div_const δ).sub continuous_const))) :)
  have h2 : Continuous fun z : ℝ × ℝ =>
      (cellOf δ k).qf z.2 (Phi δ k z.2 (clamp (z.1 / δ - k))) :=
    ((cellOf δ k).qf_cont.comp (continuous_snd.prodMk h1) :)
  have h3 := (cellOf δ k).pr_cont.comp (continuous_snd.prodMk h2)
  exact continuous_const.mul (continuous_const.add h3)

lemma Pk_left (k : ℤ) (z : ℝ × ℝ) (h : z.1 / δ - k ≤ 0) : Pk δ k z = δ * k := by
  unfold Pk
  rw [clamp_of_nonpos h, Phi_zero, ((cellOf δ k).qf_spec z.2).1.1, Cell.pr_zero, add_zero]

lemma Pk_right (k : ℤ) (z : ℝ × ℝ) (h : 1 ≤ z.1 / δ - k) : Pk δ k z = δ * (k + 1) := by
  unfold Pk
  rw [clamp_of_one_le h, Phi_one, ((cellOf δ k).qf_spec z.2).1.2, Cell.pr_one]

variable (hδ : 0 < δ)
include hδ

lemma P0_cont : Continuous (P0 δ) := by
  set s : ℤ → Set (ℝ × ℝ) := fun k => {z | (k:ℝ) ≤ z.1 / δ ∧ z.1 / δ ≤ k + 1} with hs
  have hc : Continuous fun z : ℝ × ℝ => z.1 / δ := continuous_fst.div_const δ
  refine LocallyFinite.continuous (f := s) ?_ ?_ ?_ fun k => ?_
  · intro z
    refine ⟨(fun w : ℝ × ℝ => w.1 / δ) ⁻¹' Ioo (z.1 / δ - 1) (z.1 / δ + 1),
      (isOpen_Ioo.preimage hc).mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
    refine (Set.finite_Icc (⌊z.1 / δ⌋ - 3) (⌊z.1 / δ⌋ + 3)).subset ?_
    rintro k ⟨w, ⟨h1, h2⟩, h3, h4⟩
    have a := Int.floor_le (z.1 / δ)
    have b := Int.lt_floor_add_one (z.1 / δ)
    constructor
    · have : ((⌊z.1 / δ⌋ - 3 : ℤ) : ℝ) ≤ k := by push_cast; linarith
      exact_mod_cast this
    · have : (k:ℝ) ≤ ((⌊z.1 / δ⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  · exact eq_univ_of_forall fun z => mem_iUnion.2
      ⟨⌊z.1 / δ⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · exact fun k => (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  · refine (Pk_cont δ k).continuousOn.congr fun z hz => ?_
    obtain ⟨h1, h2⟩ := hz
    rcases h2.lt_or_eq with h | h
    · have : ⌊z.1 / δ⌋ = k := Int.floor_eq_iff.2 ⟨h1, h⟩
      rw [P0, this]
    · have : ⌊z.1 / δ⌋ = k + 1 := by
        rw [h]; exact_mod_cast Int.floor_intCast (R := ℝ) (k + 1)
      rw [P0, this, Pk_left δ (k+1) z (by rw [h]; push_cast; linarith),
        Pk_right δ k z (by rw [h]; linarith)]
      push_cast; ring

lemma P0_close (z : ℝ × ℝ) : |P0 δ z - z.1| ≤ δ := by
  have a := Int.floor_le (z.1 / δ)
  have b := Int.lt_floor_add_one (z.1 / δ)
  set k := ⌊z.1 / δ⌋ with hk
  have h := (cellOf δ k).pr_mem_all z.2 ((cellOf δ k).qf z.2 (Phi δ k z.2 (clamp (z.1 / δ - k))))
  have e : z.1 = δ * (z.1 / δ) := by field_simp
  have a' := mul_le_mul_of_nonneg_left a hδ.le
  have b' := mul_le_mul_of_nonneg_left b.le hδ.le
  have c := mul_le_mul_of_nonneg_left h.1 hδ.le
  have d := mul_le_mul_of_nonneg_left h.2 hδ.le
  unfold P0 Pk
  rw [← hk, abs_le]
  constructor <;> nlinarith

/-- What the traders read from the price: `Psi (P) = v - z` almost surely. -/
noncomputable def Psi (p : ℝ) : ℝ := thInv (freqOf (Int.fract (p / δ)))

omit hδ in
lemma measurable_Psi : Measurable (Psi δ) := by
  have h : Measurable thInv := by unfold thInv; fun_prop
  exact h.comp (measurable_freqOf.comp (measurable_fract.comp (measurable_id.div_const δ)))

lemma ae_Psi_cell (l : ℝ) (k : ℤ) : ∀ᵐ x ∂U, Psi δ (P0 δ (δ * (k + x), l)) = l := by
  set c := cellOf δ k with hc
  -- in the q variable
  have hq := c.ae_freq_pr l
  -- in the u variable: q(u) is uniform
  set Bq := {q : ℝ | freqOf (c.pr l q) ≠ c.th l} with hBq
  have hBm : MeasurableSet Bq := by
    have : Measurable fun q => freqOf (c.pr l q) :=
      measurable_freqOf.comp (c.pr_cont_x l).measurable
    exact (measurableSet_eq_fun this measurable_const).compl
  have hu : ∀ᵐ u ∂U, c.qf l u ∉ Bq := by
    have h := (c.fold_identity l (Bq.indicator fun _ => (1:ℝ))
      (measurable_const.indicator hBm)).1
    have z : ∫ q in Ioc (0:ℝ) 1, Bq.indicator (fun _ => (1:ℝ)) q = 0 := by
      refine integral_eq_zero_of_ae ?_
      change ∀ᵐ q ∂U, Bq.indicator (fun _ => (1:ℝ)) q = 0
      filter_upwards [hq] with q h
      exact indicator_of_notMem (by simp [hBq, h]) _
    rw [z] at h
    have hqm : Measurable (c.qf l) :=
      (c.qf_cont.comp (by fun_prop : Continuous fun u : ℝ => (l, u))).measurable
    have hi : Integrable (fun u => Bq.indicator (fun _ => (1:ℝ)) (c.qf l u)) U :=
      (integrable_const (1:ℝ)).indicator (hqm hBm)
    have := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun u => indicator_nonneg (fun _ _ => zero_le_one) _) hi).1 h
    filter_upwards [this] with u h0 hB
    simp [indicator_of_mem hB] at h0
  -- in the x variable
  set N := {u : ℝ | ¬(u ∈ Ioc (0:ℝ) 1 → c.qf l u ∉ Bq)} with hN
  have hN0 : volume N = 0 := by
    rw [U, ae_restrict_iff' measurableSet_Ioc, ae_iff] at hu
    exact hu
  have hexp : ∀ x y : ℝ, x ≤ y → y - x ≤ Real.exp (Db δ k l) * (Phi δ k l y - Phi δ k l x) := by
    intro x y h
    have := mul_le_mul_of_nonneg_left (Phi_slope δ k l h) (Real.exp_pos (Db δ k l)).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have hbad := null_of_expanding univ N (Phi δ k l) (Real.toNNReal (Real.exp (Db δ k l)))
    (fun x _ y _ => by
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
      rcases le_total x y with h | h
      · rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ y - x), abs_sub_comm (Phi δ k l x),
          abs_of_nonneg (sub_nonneg.2 ((Phi_mono δ k l).monotone h))]
        exact hexp x y h
      · rw [abs_of_nonneg (by linarith : 0 ≤ x - y),
          abs_of_nonneg (sub_nonneg.2 ((Phi_mono δ k l).monotone h))]
        exact hexp y x h) hN0
  rw [univ_inter] at hbad
  rw [U, ae_restrict_iff' measurableSet_Ioc]
  have h0 : ∀ᵐ x : ℝ, x ≠ 1 := measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := 1))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbad, h0] with x hx h1 hxI
  have hx1 : x < 1 := lt_of_le_of_ne hxI.2 h1
  have hP : Phi δ k l x ∈ Ioc (0:ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [← Phi_zero δ k l]; exact Phi_mono δ k l hxI.1
    · rw [← Phi_one δ k l]; exact (Phi_mono δ k l).monotone hxI.2
  have hgood : freqOf (c.pr l (c.qf l (Phi δ k l x))) = thf l := by
    by_contra h
    exact hx (fun h' => h' hP h)
  set y := c.pr l (c.qf l (Phi δ k l x)) with hy
  have hy01 := c.pr_mem_all l (c.qf l (Phi δ k l x))
  have hne : y ≠ 0 ∧ y ≠ 1 := by
    have d0 : ∀ i, digit 0 i = 0 := fun i => by simp [digit]
    have f0 : freqOf 0 = 0 ∧ freqOf 1 = 0 := by
      unfold freqOf
      norm_num [d0]
    have t := (thf_mem l).1
    constructor <;> intro e <;> rw [e] at hgood
    · rw [f0.1] at hgood; linarith
    · rw [f0.2] at hgood; linarith
  have hy' : y ∈ Ico (0:ℝ) 1 := ⟨hy01.1, lt_of_le_of_ne hy01.2 hne.2⟩
  have hfl : ⌊δ * (k + x) / δ⌋ = k := by
    rw [mul_div_cancel_left₀ _ hδ.ne']
    exact Int.floor_eq_iff.2 ⟨by linarith [hxI.1], by linarith⟩
  have hval : P0 δ (δ * (k + x), l) = δ * (k + y) := by
    unfold P0
    rw [hfl]
    unfold Pk
    have : clamp (δ * (k + x) / δ - k) = x := by
      rw [mul_div_cancel_left₀ _ hδ.ne', add_sub_cancel_left]
      exact clamp_of_mem (Ioc_subset_Icc_self hxI)
    simp only [this, ← hc, ← hy]
  unfold Psi
  rw [hval, mul_div_cancel_left₀ _ hδ.ne', Int.fract_intCast_add, Int.fract_eq_self.2 hy', hgood,
    thInv_thf]

lemma ae_Psi (l : ℝ) : ∀ᵐ v : ℝ, Psi δ (P0 δ (v, l)) = l := by
  rw [ae_iff]
  set N : ℤ → Set ℝ := fun k => {x | ¬(x ∈ Ioc (0:ℝ) 1 → Psi δ (P0 δ (δ * (k + x), l)) = l)}
    with hN
  have hN0 : ∀ k, volume (N k) = 0 := fun k => by
    have := ae_Psi_cell δ hδ l k
    rw [U, ae_restrict_iff' measurableSet_Ioc, ae_iff] at this
    exact this
  have hsub : {v : ℝ | ¬Psi δ (P0 δ (v, l)) = l} ⊆
      (⋃ k : ℤ, (fun v => δ⁻¹ * v + -k) ⁻¹' N k) ∪ range fun k : ℤ => δ * k := by
    intro v hv
    by_cases h : ∃ k : ℤ, δ * k = v
    · exact Or.inr h
    refine Or.inl (mem_iUnion.2 ⟨⌊v / δ⌋, fun h' => hv ?_⟩)
    have a := Int.floor_le (v / δ)
    have b := Int.lt_floor_add_one (v / δ)
    have e : δ⁻¹ * v + -(⌊v / δ⌋ : ℝ) = v / δ - ⌊v / δ⌋ := by ring
    have a' : (⌊v / δ⌋ : ℝ) ≠ v / δ := fun e => h ⟨⌊v / δ⌋, by rw [e]; field_simp⟩
    have := h' (by
      change δ⁻¹ * v + -(⌊v / δ⌋ : ℝ) ∈ Ioc (0:ℝ) 1
      rw [e]; exact ⟨sub_pos.2 (lt_of_le_of_ne a a'), by linarith⟩)
    change Psi δ (P0 δ (δ * (⌊v / δ⌋ + (δ⁻¹ * v + -(⌊v / δ⌋ : ℝ))), l)) = l at this
    rw [e] at this
    have e2 : δ * (⌊v / δ⌋ + (v / δ - ⌊v / δ⌋)) = v := by field_simp; ring
    rwa [e2] at this
  refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun k => ?_)
    ((countable_range _).measure_zero _))
  have : (fun v => δ⁻¹ * v + -(k:ℝ)) ⁻¹' N k = (fun v => δ⁻¹ * v) ⁻¹' ((fun y => y + -(k:ℝ)) ⁻¹' N k) :=
    rfl
  rw [this, Real.volume_preimage_mul_left (inv_ne_zero hδ.ne'), measure_preimage_add_right, hN0,
    mul_zero]

/-- On every cell the price is the mean of the value, under the weight `W l`. -/
lemma cell_identity (l : ℝ) (k : ℤ) (h : ℝ → ℝ) (hm : Measurable h) (C : ℝ)
    (hC : ∀ p ∈ Icc (δ * k) (δ * (k + 1)), |h p| ≤ C) :
    ∫ v in (δ * k)..(δ * (k + 1)), h (P0 δ (v, l)) * (v - P0 δ (v, l)) * W l v = 0 := by
  set c := cellOf δ k with hc
  set g : ℝ → ℝ := fun q => h (δ * (k + c.pr l q)) with hg
  have hgm : Measurable g := hm.comp ((continuous_const.mul
    (continuous_const.add (c.pr_cont_x l))).measurable)
  have hgb : ∀ q, |g q| ≤ C := fun q => by
    have p := c.pr_mem_all l q
    have a := mul_le_mul_of_nonneg_left p.1 hδ.le
    have b := mul_le_mul_of_nonneg_left p.2 hδ.le
    exact hC _ ⟨by linarith, by linarith⟩
  set G : ℝ → ℝ := fun u => g (c.qf l u) * (c.Q l u - c.pr l (c.qf l u)) with hG
  -- the fold identity
  have hG0 : ∫ u in Ioc (0:ℝ) 1, G u = 0 := by
    have i1 := (c.fold_identity l g hgm).2
    have i2 := (c.fold_identity l (fun q => g q * c.pr l q)
      (hgm.mul (c.pr_cont_x l).measurable)).1
    have hqm : Measurable (c.qf l) :=
      (c.qf_cont.comp (by fun_prop : Continuous fun u : ℝ => (l, u))).measurable
    have hb : Integrable (fun u => g (c.qf l u)) U :=
      Integrable.of_bound (hgm.comp hqm).aestronglyMeasurable C (ae_of_all _ fun u => hgb _)
    have hQ : Integrable (fun u => g (c.qf l u) * c.Q l u) U := by
      refine (show Integrable (c.Q l) U from (c.Q_cont l).integrableOn_Ioc).bdd_mul (c := C)
        (hgm.comp hqm).aestronglyMeasurable (ae_of_all _ fun u => hgb _)
    have hP : Integrable (fun u => g (c.qf l u) * c.pr l (c.qf l u)) U := by
      refine hb.mul_bdd (c := 1) ((c.pr_cont_x l).measurable.comp hqm).aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      have p := c.pr_mem_all l (c.qf l u)
      rw [Real.norm_eq_abs, abs_of_nonneg p.1]; exact p.2
    have e : G = fun u => g (c.qf l u) * c.Q l u - g (c.qf l u) * c.pr l (c.qf l u) := by
      funext u; simp only [hG]; ring
    rw [e]
    change ∫ u, (g (c.qf l u) * c.Q l u - g (c.qf l u) * c.pr l (c.qf l u)) ∂U = 0
    rw [integral_sub hQ hP]
    exact sub_eq_zero.2 (i1.trans i2.symm)
  -- substitution u = Phi x
  have hsub : ∫ x in Icc (0:ℝ) 1, dens δ k l x * G (Phi δ k l x) = 0 := by
    have himg : Phi δ k l '' Icc 0 1 = Icc 0 1 := by
      have hcont : Continuous (Phi δ k l) := continuous_iff_continuousAt.2 fun x =>
        (Phi_deriv δ k l x).continuousAt
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← Phi_zero δ k l]; exact (Phi_mono δ k l).monotone hx.1
        · rw [← Phi_one δ k l]; exact (Phi_mono δ k l).monotone hx.2
      · have := intermediate_value_Icc zero_le_one hcont.continuousOn
        rwa [Phi_zero, Phi_one] at this
    have h := integral_image_eq_integral_abs_deriv_smul (s := Icc (0:ℝ) 1) (f := Phi δ k l)
      (f' := dens δ k l) measurableSet_Icc (fun x _ => (Phi_deriv δ k l x).hasDerivWithinAt)
      (Phi_mono δ k l).injective.injOn G
    rw [himg, integral_Icc_eq_integral_Ioc, hG0] at h
    refine Eq.trans ?_ h.symm
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    rw [abs_of_pos ((Real.exp_pos _).trans_le (dens_bounds δ k l x).1), smul_eq_mul]
  -- back to v
  set F : ℝ → ℝ := fun v => h (P0 δ (v, l)) * (v - P0 δ (v, l)) * W l v with hF
  have hx : ∫ x in (0:ℝ)..1, F (δ * x + δ * k) = 0 := by
    have e : EqOn (fun x => F (δ * x + δ * k))
        (fun x => (δ * Zc δ k l) * (dens δ k l x * G (Phi δ k l x))) (uIcc 0 1) := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have hv : δ * x + δ * k = δ * (k + x) := by ring
      have hP : P0 δ (δ * (k + x), l) = δ * (k + c.pr l (c.qf l (Phi δ k l x))) := by
        have key : Pk δ k (δ * (k + x), l) = δ * (k + c.pr l (c.qf l (Phi δ k l x))) := by
          unfold Pk
          have : clamp (δ * (k + x) / δ - k) = x := by
            rw [mul_div_cancel_left₀ _ hδ.ne', add_sub_cancel_left]; exact clamp_of_mem hx
          simp only [this, ← hc]
        rcases hx.2.lt_or_eq with h1 | h1
        · have : ⌊δ * (k + x) / δ⌋ = k := by
            rw [mul_div_cancel_left₀ _ hδ.ne']
            exact Int.floor_eq_iff.2 ⟨by linarith [hx.1], by linarith⟩
          unfold P0; rw [this, key]
        · have h2 : δ * (k + x) / δ = ((k + 1 : ℤ) : ℝ) := by
            rw [mul_div_cancel_left₀ _ hδ.ne', h1]; push_cast; ring
          have : ⌊δ * (k + x) / δ⌋ = k + 1 := by rw [h2, Int.floor_intCast]
          unfold P0
          rw [this, Pk_left δ (k+1) _ (by change δ * (k + x) / δ - _ ≤ 0; rw [h2]; simp),
            h1, Phi_one, (c.qf_spec l).1.2, c.pr_one]
          push_cast; ring
      have hrho : W l (δ * (k + x)) = Zc δ k l * dens δ k l x := by
        unfold dens
        rw [clamp_of_mem hx, mul_div_cancel₀ _ (Zc_pos δ k l).ne']
        rfl
      have hQ : c.Q l (Phi δ k l x) = x := Qc_Phi δ k l x
      simp only [hF, hv, hP, hrho, hG, hg, hQ]
      ring
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, hsub, mul_zero]
  have h := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) F hδ.ne' (δ * k)
  rw [hx, mul_zero, zero_add, mul_one] at h
  have e : δ * (k + 1) = δ + δ * k := by ring
  rw [e]
  exact ((smul_eq_zero.1 h.symm).resolve_left (inv_ne_zero hδ.ne'))

lemma line_identity (l : ℝ) (h : ℝ → ℝ) (hm : Measurable h)
    (hC : ∀ k : ℤ, ∃ C, ∀ p ∈ Icc (δ * k) (δ * (k + 1)), |h p| ≤ C)
    (hi : Integrable fun v => h (P0 δ (v, l)) * (v - P0 δ (v, l)) * W l v) :
    ∫ v, h (P0 δ (v, l)) * (v - P0 δ (v, l)) * W l v = 0 := by
  have hU : ⋃ k : ℤ, Ioc (k • δ) ((k + 1) • δ) = univ := iUnion_Ioc_zsmul hδ
  rw [← setIntegral_univ, ← hU, integral_iUnion (fun _ => measurableSet_Ioc)
    (Set.pairwise_disjoint_Ioc_zsmul δ) hi.integrableOn]
  refine (tsum_congr fun k => ?_).trans tsum_zero
  obtain ⟨C, hC⟩ := hC k
  have e1 : k • δ = δ * k := by rw [zsmul_eq_mul, mul_comm]
  have e2 : (k + 1) • δ = δ * (k + 1) := by rw [zsmul_eq_mul, mul_comm]; push_cast; rfl
  have hle : δ * k ≤ δ * (k + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  rw [e1, e2, ← intervalIntegral.integral_of_le hle]
  exact cell_identity δ hδ l k h hm C hC

end Price

/-- The standard normal law. -/
noncomputable abbrev N01 : Measure ℝ := gaussianReal 0 1

lemma noise_one : noise 1 = N01 := by simp [noise]

noncomputable def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

lemma phi_eq (x : ℝ) : phi x = (Real.sqrt (2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [phi, gaussianPDFReal]

lemma integral_N01 (f : ℝ → ℝ) : ∫ x, f x ∂N01 = ∫ x, phi x * f x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  rfl

lemma phi_int : Integrable phi := integrable_gaussianPDFReal 0 1
lemma phi_one : ∫ x, phi x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := gaussianPDFReal_nonneg 0 1 x
lemma phi_cont : Continuous phi := by
  have : phi = fun x => (Real.sqrt (2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := funext phi_eq
  rw [this]; fun_prop

/-- The joint density `phi v * phi (v - l) * phi (s - v)` of value, mix and signal. -/
lemma integrable_phi3 :
    Integrable (fun w : ℝ × ℝ × ℝ => phi w.1 * phi (w.1 - w.2.1) * phi (w.2.2 - w.1))
      (volume.prod (volume.prod volume)) := by
  have hc := phi_cont
  have hm : Continuous fun w : ℝ × ℝ × ℝ => phi w.1 * phi (w.1 - w.2.1) * phi (w.2.2 - w.1) := by
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun v => ?_, ?_⟩
  · have h := (phi_int.comp_sub_left v).mul_prod (phi_int.comp_sub_right v)
    refine (h.const_mul (phi v)).congr (ae_of_all _ fun q => ?_)
    simp only; ring
  · refine phi_int.congr (ae_of_all _ fun v => ?_)
    have e : ∀ q : ℝ × ℝ, ‖phi v * phi (v - q.1) * phi (q.2 - v)‖ =
        phi v * (phi (v - q.1) * phi (q.2 - v)) := fun q => by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (phi_nonneg _) (phi_nonneg _))
        (phi_nonneg _)), mul_assoc]
    simp only [e]
    rw [integral_const_mul, integral_prod_mul (fun l => phi (v - l)) (fun s => phi (s - v)),
      integral_sub_left_eq_self phi volume v, integral_sub_right_eq_self phi v, phi_one, mul_one,
      mul_one]

section Equilibrium
variable (δ : ℝ) (hδ : 0 < δ)
include hδ

/-- The price `P (v, z)`. -/
noncomputable abbrev price (x : ℝ × ℝ) : ℝ := P0 δ (x.1, x.1 - x.2)

lemma price_cont : Continuous (price δ) :=
  (P0_cont δ hδ).comp (by fun_prop : Continuous fun x : ℝ × ℝ => (x.1, x.1 - x.2))

attribute [local irreducible] P0 Psi

/-- The first order condition under Bayes' rule, at almost every `(signal, price)`. -/
lemma ae_foc :
    ∀ᵐ sp ∂(sigPriceLaw (N01.prod N01) (price δ) 1),
      (∀ᵐ v ∂(belief (N01.prod N01) (price δ) 1 sp), |v - sp.2| ≤ δ) ∧
      ∫ v, (v - sp.2) * Real.exp (-(sp.1 - Psi δ sp.2) * (v - sp.2))
        ∂(belief (N01.prod N01) (price δ) 1 sp) = 0 := by
  set μ : Measure (ℝ × ℝ) := N01.prod N01 with hμ
  set P := price δ with hP
  have hPc : Continuous P := price_cont δ hδ
  have hPm : Measurable P := hPc.measurable
  set κ := belief μ P 1 with hκ
  have : IsMarkovKernel κ := by rw [hκ]; unfold belief; infer_instance
  set law := sigPriceLaw μ P 1 with hlaw
  have : IsProbabilityMeasure law := by
    rw [hlaw, sigPriceLaw]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hdis : law ⊗ₘ κ = (μ.prod (noise 1)).map (fun ω => ((ω.1.1 + ω.2, P ω.1), ω.1.1)) := by
    rw [hlaw, hκ, sigPriceLaw, belief]
    exact compProd_map_condDistrib (by fun_prop) (by fun_prop)
  clear_value κ law
  have hclose : ∀ᵐ sp ∂law, ∀ᵐ v ∂(κ sp), |v - sp.2| ≤ δ := by
    have hset : MeasurableSet {w : (ℝ × ℝ) × ℝ | |w.2 - w.1.2| ≤ δ} :=
      measurableSet_le (by fun_prop) measurable_const
    suffices h : ∀ᵐ w ∂(law ⊗ₘ κ), |w.2 - w.1.2| ≤ δ from Measure.ae_ae_of_ae_compProd h
    rw [hdis]
    have hmm : Measurable fun ω : (ℝ × ℝ) × ℝ => ((ω.1.1 + ω.2, P ω.1), ω.1.1) := by fun_prop
    refine (ae_map_iff (f := fun ω : (ℝ × ℝ) × ℝ => ((ω.1.1 + ω.2, P ω.1), ω.1.1))
      hmm.aemeasurable hset).2 (ae_of_all _ fun ω => ?_)
    change |ω.1.1 - P ω.1| ≤ δ
    rw [abs_sub_comm]
    exact P0_close δ hδ (ω.1.1, ω.1.1 - ω.1.2)
  set f : (ℝ × ℝ) × ℝ → ℝ := fun w =>
    (w.2 - w.1.2) * Real.exp (-(w.1.1 - Psi δ w.1.2) * (w.2 - w.1.2)) with hf
  have hΨm := measurable_Psi δ
  have hfm : Measurable f := by
    have : Measurable fun w : (ℝ × ℝ) × ℝ => Psi δ w.1.2 := hΨm.comp (by fun_prop)
    unfold f; fun_prop
  set H : ℝ × ℝ → ℝ := fun sp => ∫ v, f (sp, v) ∂(κ sp) with hH
  have hHm : Measurable H := (hfm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  set g : ℝ × ℝ → ℝ := fun sp => Real.sign (H sp) * Real.exp (-δ * |sp.1 - Psi δ sp.2|) with hg
  have hsm : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hgm : Measurable g := by
    have : Measurable fun sp : ℝ × ℝ => Psi δ sp.2 := hΨm.comp measurable_snd
    exact (hsm.comp hHm).mul (Real.measurable_exp.comp (by fun_prop))
  have hs1 : ∀ x, |Real.sign x| ≤ 1 := fun x => by
    rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num
  have hbound : ∀ (sp : ℝ × ℝ) (v : ℝ), |v - sp.2| ≤ δ → |g sp * f (sp, v)| ≤ δ := by
    intro sp v hv
    have h1 : -(sp.1 - Psi δ sp.2) * (v - sp.2) ≤ δ * |sp.1 - Psi δ sp.2| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
    have h2 : Real.exp (-δ * |sp.1 - Psi δ sp.2|) *
        Real.exp (-(sp.1 - Psi δ sp.2) * (v - sp.2)) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]; linarith
    have e : g sp * f (sp, v) = Real.sign (H sp) * (v - sp.2) *
        (Real.exp (-δ * |sp.1 - Psi δ sp.2|) * Real.exp (-(sp.1 - Psi δ sp.2) * (v - sp.2))) := by
      simp only [hg, hf]; ring
    rw [e, abs_mul, abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    have := mul_le_mul (mul_le_mul (hs1 (H sp)) hv (abs_nonneg _) zero_le_one) h2
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (by linarith)
    linarith
  set F : (ℝ × ℝ) × ℝ → ℝ := fun w => g w.1 * f w with hF
  have hFm : Measurable F := (hgm.comp measurable_fst).mul hfm
  -- the expectation of F vanishes
  have hE : ∫ ω, F ((ω.1.1 + ω.2, P ω.1), ω.1.1) ∂(μ.prod (noise 1)) = 0 := by
    have hcomp : Measurable fun ω : (ℝ × ℝ) × ℝ => ((ω.1.1 + ω.2, P ω.1), ω.1.1) := by fun_prop
    have hint : Integrable (fun ω => F ((ω.1.1 + ω.2, P ω.1), ω.1.1)) (μ.prod (noise 1)) := by
      refine Integrable.of_bound (hFm.comp hcomp).aestronglyMeasurable δ (ae_of_all _ fun ω => ?_)
      refine hbound _ _ ?_
      change |ω.1.1 - P ω.1| ≤ δ
      rw [abs_sub_comm]
      exact P0_close δ hδ (ω.1.1, ω.1.1 - ω.1.2)
    set J : ℝ × ℝ × ℝ → ℝ := fun w => phi w.1 * phi (w.1 - w.2.1) * phi (w.2.2 - w.1) *
      F ((w.2.2, P0 δ (w.1, w.2.1)), w.1) with hJ
    have hJm : Measurable J := by
      have h1 : Measurable fun w : ℝ × ℝ × ℝ => P0 δ (w.1, w.2.1) :=
        ((P0_cont δ hδ).comp (by fun_prop : Continuous fun w : ℝ × ℝ × ℝ => (w.1, w.2.1))).measurable
      have h2 : Measurable fun w : ℝ × ℝ × ℝ => phi w.1 * phi (w.1 - w.2.1) * phi (w.2.2 - w.1) := by
        have := phi_cont
        exact (by fun_prop : Continuous fun w : ℝ × ℝ × ℝ =>
          phi w.1 * phi (w.1 - w.2.1) * phi (w.2.2 - w.1)).measurable
      exact h2.mul (hFm.comp ((measurable_snd.snd.prodMk h1).prodMk measurable_fst))
    have hJb : ∀ w, ‖J w‖ ≤ δ * (phi w.1 * phi (w.1 - w.2.1) * phi (w.2.2 - w.1)) := by
      intro w
      have p3 : 0 ≤ phi w.1 * phi (w.1 - w.2.1) * phi (w.2.2 - w.1) :=
        mul_nonneg (mul_nonneg (phi_nonneg _) (phi_nonneg _)) (phi_nonneg _)
      rw [hJ, Real.norm_eq_abs, abs_mul, abs_of_nonneg p3, mul_comm δ]
      refine mul_le_mul_of_nonneg_left (hbound _ _ ?_) p3
      change |w.1 - P0 δ (w.1, w.2.1)| ≤ δ
      rw [abs_sub_comm]
      exact P0_close δ hδ (w.1, w.2.1)
    have hJi : Integrable J (volume.prod (volume.prod volume)) :=
      (integrable_phi3.const_mul δ).mono' hJm.aestronglyMeasurable (ae_of_all _ hJb)
    have step1 : ∫ ω, F ((ω.1.1 + ω.2, P ω.1), ω.1.1) ∂(μ.prod (noise 1)) =
        ∫ v, ∫ l, ∫ s, J (v, l, s) := by
      rw [integral_prod _ hint, hμ, integral_prod _ (by rw [← hμ]; exact hint.integral_prod_left),
        noise_one, integral_N01]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only []
      rw [integral_N01]
      have inner : ∀ z : ℝ, ∫ e, F ((v + e, P (v, z)), v) ∂N01 =
          ∫ s, phi (s - v) * F ((s, P0 δ (v, v - z)), v) := by
        intro z
        rw [integral_N01, ← integral_sub_right_eq_self
          (fun e => phi e * F ((v + e, P (v, z)), v)) v]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        simp only [add_sub_cancel]
        rfl
      simp only [inner]
      rw [← integral_sub_left_eq_self
        (fun z => phi z * ∫ s, phi (s - v) * F ((s, P0 δ (v, v - z)), v)) volume v,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun l => ?_)
      simp only [sub_sub_cancel]
      rw [← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [hJ]; ring
    have step2 : ∫ v, ∫ l, ∫ s, J (v, l, s) = ∫ q : ℝ × ℝ, ∫ v, J (v, q.1, q.2) := by
      have h1 : ∫ v, ∫ l, ∫ s, J (v, l, s) = ∫ v, ∫ q : ℝ × ℝ, J (v, q) := by
        refine integral_congr_ae ?_
        filter_upwards [hJi.prod_right_ae] with v hv
        exact (integral_prod _ hv).symm
      rw [h1]
      exact integral_integral_swap (f := fun v (q : ℝ × ℝ) => J (v, q)) hJi
    rw [step1, step2, Measure.volume_eq_prod, integral_prod _ (by exact hJi.integral_prod_right)]
    refine integral_eq_zero_of_ae ?_
    have haeΨ : ∀ᵐ l : ℝ, ∀ᵐ v : ℝ, Psi δ (P0 δ (v, l)) = l := ae_of_all _ (ae_Psi δ hδ)
    filter_upwards [haeΨ] with l hl
    refine integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)
    simp only [Pi.zero_apply]
    set h : ℝ → ℝ := fun p => g (s, p) * Real.exp ((s - l) * p) with hh
    set K : ℝ := (Real.sqrt (2 * π))⁻¹ ^ 3 * Real.exp (-l ^ 2 / 2 - s ^ 2 / 2) with hK
    have hK0 : 0 < K := by have := pi_pos; positivity
    have eJ : ∀ᵐ v : ℝ, J (v, l, s) =
        K * (h (P0 δ (v, l)) * (v - P0 δ (v, l)) * W l v) := by
      filter_upwards [hl] with v hv
      set p := P0 δ (v, l) with hp
      have ex : Real.exp (-v ^ 2 / 2) * Real.exp (-(v - l) ^ 2 / 2) * Real.exp (-(s - v) ^ 2 / 2) *
            Real.exp (-(s - l) * (v - p)) =
          Real.exp (-l ^ 2 / 2 - s ^ 2 / 2) * Real.exp ((s - l) * p) * W l v := by
        unfold W
        simp only [← Real.exp_add]
        congr 1; ring
      have : J (v, l, s) = (Real.sqrt (2 * π))⁻¹ ^ 3 * g (s, p) * (v - p) *
          (Real.exp (-v ^ 2 / 2) * Real.exp (-(v - l) ^ 2 / 2) * Real.exp (-(s - v) ^ 2 / 2) *
            Real.exp (-(s - l) * (v - p))) := by
        simp only [hJ, hF, hf, ← hp, hv, phi_eq]
        ring
      rw [this, ex]
      simp only [hh, hK]
      ring
    have hJv : Integrable (fun v => J (v, l, s)) := by
      have hb : Integrable (fun v => δ * (phi v * phi (v - l) * phi (s - v))) := by
        have hc := phi_cont
        refine Integrable.const_mul ?_ δ
        refine (phi_int.mul_const ((Real.sqrt (2 * π))⁻¹ * (Real.sqrt (2 * π))⁻¹)).mono'
          (by exact (by fun_prop : Continuous fun v => phi v * phi (v - l) * phi (s - v)).aestronglyMeasurable)
          (ae_of_all _ fun v => ?_)
        have b : ∀ x, phi x ≤ (Real.sqrt (2 * π))⁻¹ := fun x => by
          rw [phi_eq]
          refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
          nlinarith [sq_nonneg x]
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (phi_nonneg _) (phi_nonneg _))
          (phi_nonneg _)), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (b _) (b _) (phi_nonneg _) (by positivity))
          (phi_nonneg _)
      exact hb.mono' (hJm.comp (by fun_prop : Measurable fun v : ℝ => (v, l, s))).aestronglyMeasurable
        (ae_of_all _ fun v => hJb (v, l, s))
    have hhm : Measurable h :=
      (hgm.comp measurable_prodMk_left).mul (Real.measurable_exp.comp (by fun_prop))
    have hline : Integrable fun v => h (P0 δ (v, l)) * (v - P0 δ (v, l)) * W l v := by
      refine (hJv.const_mul K⁻¹).congr ?_
      filter_upwards [eJ] with v hv
      rw [hv, inv_mul_cancel_left₀ hK0.ne']
    rw [integral_congr_ae eJ, integral_const_mul, line_identity δ hδ l h hhm ?_ hline, mul_zero]
    intro k
    refine ⟨Real.exp (|s - l| * (|δ * k| + |δ * (k + 1)|)), fun p hp => ?_⟩
    have h1 : |g (s, p)| ≤ 1 := by
      have e1 : Real.exp (-δ * |s - Psi δ p|) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
        exact mul_nonneg hδ.le (abs_nonneg _)
      simp only [hg]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_one₀ (hs1 _) (Real.exp_pos _).le e1
    have h2 : Real.exp ((s - l) * p) ≤ Real.exp (|s - l| * (|δ * k| + |δ * (k + 1)|)) := by
      rw [Real.exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
      · linarith [hp.1, neg_abs_le (δ * k), abs_nonneg (δ * (k + 1))]
      · linarith [hp.2, le_abs_self (δ * (k + 1)), abs_nonneg (δ * k)]
    simp only [hh]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    rwa [one_mul] at this
  -- hence the conditional expectation vanishes
  have hFi : Integrable F (law ⊗ₘ κ) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable δ ?_
    refine Measure.ae_compProd_of_ae_ae (measurableSet_le hFm.norm measurable_const) ?_
    filter_upwards [hclose] with sp h
    filter_upwards [h] with v hv
    exact hbound sp v hv
  have h0 : ∫ sp, g sp * H sp ∂law = 0 := by
    have h1 : ∫ w, F w ∂(law ⊗ₘ κ) = 0 := by
      rw [hdis, integral_map (by fun_prop) hFm.aestronglyMeasurable]
      exact hE
    rw [Measure.integral_compProd hFi] at h1
    refine (integral_congr_ae (ae_of_all _ fun sp => ?_)).trans h1
    exact (integral_const_mul _ _).symm
  have habs : ∀ sp, g sp * H sp = |H sp| * Real.exp (-δ * |sp.1 - Psi δ sp.2|) := by
    intro sp
    have : Real.sign (H sp) * H sp = |H sp| := by
      rcases lt_trichotomy (H sp) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · simp [h]
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    rw [← this]; simp only [hg]; ring
  have hnn : 0 ≤ᵐ[law] fun sp => g sp * H sp := ae_of_all _ fun sp => by
    change 0 ≤ g sp * H sp
    rw [habs]; positivity
  have hgi : Integrable (fun sp => g sp * H sp) law := by
    have := hFi.integral_compProd
    refine this.congr (ae_of_all _ fun sp => ?_)
    change ∫ v, g sp * f (sp, v) ∂(κ sp) = g sp * H sp
    exact integral_const_mul _ _
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hgi).1 h0
  filter_upwards [hz, hclose] with sp h1 h2
  refine ⟨h2, ?_⟩
  rw [Pi.zero_apply, habs] at h1
  exact abs_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (Real.exp_pos _).ne')

end Equilibrium

/-- **Claim (B) of entry 165 (the conjecture fails when markets clear only almost surely).**
Normal model, all parameters 1: `v, z ~ N(0,1)` independent, signal errors `N(0,1)`, risk
tolerance 1, a continuum (any probability space) of traders. For every `δ > 0` there are a
continuous price `P` within `δ` of the value in every state and a demand function `X` such that
`X` is optimal under Bayes' rule (with finite expected utility), the market clears with
probability one, and `P` is not a function of `v - z`. -/
theorem breonDrish_false_of_clearing_ae (δ : ℝ) (hδ : 0 < δ)
    {I : Type*} [MeasurableSpace I] (lam : Measure I) [IsProbabilityMeasure lam] :
    let μ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    ∃ (P : ℝ × ℝ → ℝ) (X : ℝ → ℝ → ℝ),
      Continuous P ∧ Measurable (Function.uncurry X) ∧ (∀ x, |P x - x.1| ≤ δ) ∧
      OptimalDemand μ P 1 1 X ∧
      (∀ᵐ sp ∂(sigPriceLaw μ P 1), ∀ y : ℝ,
        Integrable (fun v => -Real.exp (-(y / 1) * (v - sp.2))) (belief μ P 1 sp)) ∧
      (∀ᵐ x ∂μ, ClearsAt lam (fun _ => 1) (fun _ => X) P x) ∧
      (¬ ∃ g : ℝ → ℝ, ∀ᵐ x ∂μ, P x = g (x.1 - x.2)) := by
  intro μ
  set X : ℝ → ℝ → ℝ := fun s p => s - Psi δ p with hX
  have hΨm := measurable_Psi δ
  have hfoc := ae_foc δ hδ
  have hmp : MeasurePreserving (fun x : ℝ × ℝ => (x.1, x.1 - x.2))
      (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id volume).skew_product (g := fun a b => a - b) (by fun_prop)
      (ae_of_all _ fun a => ?_)
    exact (Measure.measurePreserving_sub_left volume a).map_eq
  have hμac : μ ≪ volume.prod volume :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod
      (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  have hacμ : volume.prod volume ≪ μ :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).prod
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hPΨ : Measurable fun z : ℝ × ℝ => Psi δ (P0 δ z) :=
    hΨm.comp (P0_cont δ hδ).measurable
  refine ⟨price δ, X, price_cont δ hδ, ?_, fun x => P0_close δ hδ (x.1, x.1 - x.2), ?_, ?_, ?_, ?_⟩
  · have : Measurable fun q : ℝ × ℝ => Psi δ q.2 := hΨm.comp measurable_snd
    exact measurable_fst.sub this
  · filter_upwards [hfoc] with sp h
    obtain ⟨hcl, h0⟩ := h
    set κ := belief μ (price δ) 1 sp with hκ
    have hk : IsProbabilityMeasure κ := by
      rw [hκ]; unfold belief; infer_instance
    have hint : ∀ y : ℝ, Integrable (fun v => Real.exp (-y * (v - sp.2))) κ := by
      intro y
      refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable
        (Real.exp (|y| * δ)) ?_
      filter_upwards [hcl] with v hv
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    set x0 := sp.1 - Psi δ sp.2 with hx0
    have hi1 : Integrable (fun v => (v - sp.2) * Real.exp (-x0 * (v - sp.2))) κ := by
      refine (hint x0).bdd_mul (c := δ) (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [hcl] with v hv
      exact hv
    intro y _
    change expUtil κ 1 sp.2 y ≤ expUtil κ 1 sp.2 (X sp.1 sp.2)
    unfold expUtil
    simp only [div_one, hX, ← hx0, integral_neg, neg_le_neg_iff]
    have hmono : ∫ v, (Real.exp (-x0 * (v - sp.2)) -
        (y - x0) * ((v - sp.2) * Real.exp (-x0 * (v - sp.2)))) ∂κ ≤
        ∫ v, Real.exp (-y * (v - sp.2)) ∂κ := by
      refine integral_mono ((hint x0).sub (hi1.const_mul _)) (hint y) fun v => ?_
      have h1 := Real.add_one_le_exp (-(y - x0) * (v - sp.2))
      have h2 : Real.exp (-y * (v - sp.2)) =
          Real.exp (-x0 * (v - sp.2)) * Real.exp (-(y - x0) * (v - sp.2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-x0 * (v - sp.2))).le
      rw [← h2] at this
      linarith
    rw [integral_sub (hint x0) (hi1.const_mul _), integral_const_mul] at hmono
    rw [h0, mul_zero, sub_zero] at hmono
    exact hmono
  · filter_upwards [hfoc] with sp h y
    have hk : IsProbabilityMeasure (belief μ (price δ) 1 sp) := by
      unfold belief; infer_instance
    refine Integrable.neg (Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable
      (Real.exp (|y| * δ)) ?_)
    filter_upwards [h.1] with v hv
    rw [Real.norm_eq_abs]
    refine le_of_eq_of_le (abs_of_pos (Real.exp_pos _)) ?_
    refine Real.exp_le_exp.2 ?_
    rw [div_one]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  · have h1 : ∀ᵐ z ∂(volume.prod volume : Measure (ℝ × ℝ)), Psi δ (P0 δ z) = z.2 := by
      have hset : MeasurableSet {z : ℝ × ℝ | Psi δ (P0 δ z) = z.2} :=
        measurableSet_eq_fun hPΨ measurable_snd
      have h2 : ∀ᵐ w ∂(volume.prod volume : Measure (ℝ × ℝ)), Psi δ (P0 δ w.swap) = w.1 := by
        refine (Measure.ae_prod_iff_ae_ae ?_).2 (ae_of_all _ fun l => ae_Psi δ hδ l)
        exact measurableSet_eq_fun (hPΨ.comp measurable_swap) measurable_fst
      have h3 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        (μa := (volume.prod volume : Measure (ℝ × ℝ))) h2
      filter_upwards [h3] with z hz
      simpa using hz
    have h4 := hμac.ae_le (hmp.quasiMeasurePreserving.ae h1)
    filter_upwards [h4] with x hx
    have hid : Integrable (fun e : ℝ => e) N01 :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    have hmean : ∫ e, e ∂N01 = 0 := integral_id_gaussianReal
    have hval : ∫ e, X (x.1 + e) (price δ x) ∂(noise 1) = x.2 := by
      have e : (fun e => X (x.1 + e) (price δ x)) = fun e => x.2 + e := by
        funext e
        simp only [hX]
        have : Psi δ (price δ x) = x.1 - x.2 := hx
        rw [this]; ring
      rw [noise_one, e, integral_add (integrable_const _) hid, hmean, integral_const]
      simp
    unfold ClearsAt
    simp only [hval]
    exact ⟨integrable_const _, by simp⟩
  · rintro ⟨g, hg⟩
    have h1 : ∀ᵐ z ∂(volume.prod volume : Measure (ℝ × ℝ)), P0 δ z = g z.2 := by
      have h := hmp.quasiMeasurePreserving.ae (hacμ.ae_le hg)
      filter_upwards [h] with z hz
      simpa [price] using hz
    have h2 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (μa := (volume.prod volume : Measure (ℝ × ℝ))) h1
    obtain ⟨l, hl⟩ := (Measure.ae_ae_of_ae_prod h2).exists
    have hc : Continuous fun v => P0 δ (v, l) :=
      (P0_cont δ hδ).comp (by fun_prop : Continuous fun v : ℝ => (v, l))
    have : (fun v => P0 δ (v, l)) = fun _ => g l :=
      Measure.eq_of_ae_eq (μ := volume) (by
        filter_upwards [hl] with v hv
        simpa using hv) hc continuous_const
    have h3 := congrFun this (g l + 2 * δ)
    have h4 := P0_close δ hδ (g l + 2 * δ, l)
    rw [h3, abs_le] at h4
    linarith [h4.1]

end BreonDrish165

#print axioms BreonDrish165.breonDrish_true_of_clearing_everywhere
#print axioms BreonDrish165.breonDrish_false_of_clearing_ae

/-! Gate: the hypotheses of claim (A) are met by the linear equilibrium `P = 2(v - z)/3`,
demand `s - 3p/2`, all parameters 1. -/
namespace GateA
open MeasureTheory ProbabilityTheory Real BreonDrish165
open scoped NNReal ENNReal

noncomputable abbrev N : Measure ℝ := gaussianReal 0 1
noncomputable abbrev M0 : Measure (ℝ × ℝ) := N.prod N
noncomputable def PL (x : ℝ × ℝ) : ℝ := 2 * (x.1 - x.2) / 3
noncomputable def K0 : Kernel ℝ ℝ where
  toFun p := (gaussianReal 0 (1/2)).map (fun w => w + 3 * p / 4)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
    have h : ∀ p : ℝ, (gaussianReal 0 (1/2)).map (fun w => w + 3 * p / 4) A
        = gaussianReal 0 (1/2) (Prod.mk p ⁻¹' ((fun q : ℝ × ℝ => q.2 + 3 * q.1 / 4) ⁻¹' A)) := by
      intro p
      rw [Measure.map_apply (by fun_prop) hA]; rfl
    simp only [h]
    exact measurable_measure_prodMk_left ((by fun_prop : Measurable fun q : ℝ × ℝ => q.2 + 3 * q.1 / 4) hA)

lemma K0_apply (p : ℝ) : K0 p = gaussianReal (3 * p / 4) (1/2) := by
  change (gaussianReal 0 (1/2)).map (fun w => w + 3 * p / 4) = _
  rw [gaussianReal_map_add_const, zero_add]

instance : IsMarkovKernel K0 := ⟨fun p => by rw [K0_apply]; infer_instance⟩

/-- `(P, v - (v - z)/2)` are independent normals. -/
lemma rot : M0.map (fun x => (PL x, (x.1 + x.2) / 2))
    = (gaussianReal 0 (8/9)).prod (gaussianReal 0 (1/2)) := by
  have h := IsGaussian.map_rotation_eq_self (μ := N) (by simp [N]) (π / 4)
  have s2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have e : (fun x : ℝ × ℝ => (PL x, (x.1 + x.2) / 2))
      = (Prod.map (fun a => (-(2 * √2 / 3)) * a) (fun b => (√2 / 2) * b)) ∘
        (fun x : ℝ × ℝ => ((ContinuousLinearMap.rotation (π / 4) x).2,
          (ContinuousLinearMap.rotation (π / 4) x).1)) := by
    funext x
    simp only [Function.comp, Prod.map, ContinuousLinearMap.rotation_apply, cos_pi_div_four,
      sin_pi_div_four, smul_eq_mul, PL]
    refine Prod.ext ?_ ?_
    · linear_combination (-(x.1 - x.2) / 3) * s2
    · linear_combination (-(x.1 + x.2) / 4) * s2
  have hr : Measurable fun x : ℝ × ℝ => ContinuousLinearMap.rotation (π / 4) x :=
    (ContinuousLinearMap.rotation (π / 4)).continuous.measurable
  have hsw : M0.map (fun x : ℝ × ℝ => ((ContinuousLinearMap.rotation (π / 4) x).2,
      (ContinuousLinearMap.rotation (π / 4) x).1)) = M0 := by
    have : (fun x : ℝ × ℝ => ((ContinuousLinearMap.rotation (π / 4) x).2,
        (ContinuousLinearMap.rotation (π / 4) x).1))
        = Prod.swap ∘ (fun x => ContinuousLinearMap.rotation (π / 4) x) := rfl
    rw [this, ← Measure.map_map measurable_swap hr, h, Measure.prod_swap]
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), hsw,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  congr 2
  · simp
  · apply NNReal.eq
    push_cast
    rw [mul_one]; linear_combination (4/9 : ℝ) * s2
  · simp
  · apply NNReal.eq
    push_cast
    rw [mul_one]; linear_combination (1/4 : ℝ) * s2

lemma PL_meas : Measurable PL := by unfold PL; fun_prop

lemma law_P : M0.map PL = gaussianReal 0 (8/9) := by
  have : PL = Prod.fst ∘ (fun x => (PL x, (x.1 + x.2) / 2)) := rfl
  rw [this, ← Measure.map_map measurable_fst (by unfold PL; fun_prop), rot]
  simp

lemma joint : M0.map (fun x => (PL x, x.1)) = (M0.map PL) ⊗ₘ K0 := by
  have hm : Measurable fun x : ℝ × ℝ => (PL x, (x.1 + x.2) / 2) := by unfold PL; fun_prop
  have hg : Measurable fun q : ℝ × ℝ => (q.1, q.2 + 3 * q.1 / 4) := by fun_prop
  have e : (fun x : ℝ × ℝ => (PL x, x.1))
      = (fun q : ℝ × ℝ => (q.1, q.2 + 3 * q.1 / 4)) ∘ (fun x => (PL x, (x.1 + x.2) / 2)) := by
    funext x
    refine Prod.ext rfl ?_
    simp only [Function.comp, PL]; ring
  rw [law_P, e, ← Measure.map_map hg hm, rot]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hg, Measure.lintegral_compProd hf]
  refine (lintegral_prod (fun a : ℝ × ℝ => f (a.1, a.2 + 3 * a.1 / 4)) (hf.comp hg).aemeasurable).trans ?_
  refine lintegral_congr fun p => ?_
  change _ = ∫⁻ v, f (p, v) ∂((gaussianReal 0 (1/2)).map (fun w => w + 3 * p / 4))
  exact (lintegral_map (hf.comp measurable_prodMk_left : Measurable fun v => f (p, v)) (by fun_prop : Measurable fun w : ℝ => w + 3 * p / 4)).symm

lemma kappa_ae : ∀ᵐ p ∂(M0.map PL), kappa M0 PL p = K0 p := by
  exact condDistrib_ae_eq_of_measure_eq_compProd (X := PL) (Y := Prod.fst)
    PL_meas.aemeasurable measurable_fst.aemeasurable joint

lemma tilt_gauss (s p : ℝ) :
    (K0 p).withDensity (fun v => ENNReal.ofReal (gaussKer 1 s v / normConst (K0 p) 1 s))
      = gaussianReal ((s + 3 * p / 2) / 3) (1/3) := by
  set Zc := normConst (K0 p) 1 s with hZ
  have hZpos : 0 < Zc := normConst_pos (K0 p) one_pos s
  set m := (s + 3 * p / 2) / 3 with hm
  set C : ℝ := (√(2 * π * (1/2)))⁻¹ * rexp (-(s - 3 * p / 4) ^ 2 / 3) / Zc / (√(2 * π * (1/3)))⁻¹ with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have key : ∀ v, gaussianPDFReal (3 * p / 4) (1/2) v * (gaussKer 1 s v / Zc)
      = C * gaussianPDFReal m (1/3) v := by
    intro v
    have ex : rexp (-(v - 3 * p / 4) ^ 2 / (2 * (1/2))) * rexp (-(s - v) ^ 2 / (2 * 1 ^ 2))
        = rexp (-(s - 3 * p / 4) ^ 2 / 3) * rexp (-(v - m) ^ 2 / (2 * (1/3))) := by
      rw [← exp_add, ← exp_add, hm]; congr 1; ring
    have h3 : (√(2 * π * (1/3)))⁻¹ ≠ 0 := by positivity
    simp only [gaussianPDFReal, gaussKer, hC]
    push_cast
    field_simp
    field_simp at ex
    linear_combination ex
  have h1 : (K0 p).withDensity (fun v => ENNReal.ofReal (gaussKer 1 s v / Zc))
      = ENNReal.ofReal C • gaussianReal m (1/3) := by
    rw [K0_apply, gaussianReal_of_var_ne_zero _ (by norm_num), gaussianReal_of_var_ne_zero _ (by norm_num),
      ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold gaussKer; fun_prop),
      ← withDensity_smul _ (measurable_gaussianPDF _ _)]
    congr 1; funext v
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul hC0, key]
  have hprob : ((K0 p).withDensity (fun v => ENNReal.ofReal (gaussKer 1 s v / Zc))) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((integrable_gaussKer _ one_pos s).div_const _)
        (ae_of_all _ fun v => div_nonneg (by unfold gaussKer; positivity) hZpos.le), integral_div]
    change ENNReal.ofReal (Zc / Zc) = 1
    rw [div_self hZpos.ne', ENNReal.ofReal_one]
  rw [h1] at hprob ⊢
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at hprob
  rw [hprob, one_smul]

lemma util (s p y : ℝ) : expUtil (gaussianReal ((s + 3 * p / 2) / 3) (1/3)) 1 p y
    = -rexp (-y * (s - 3 * p / 2) / 3 + y ^ 2 / 6) := by
  unfold expUtil
  rw [integral_neg]
  have h : ∀ v, rexp (-(y / 1) * (v - p)) = rexp (y * p) * rexp ((-y) * v) := by
    intro v; rw [← exp_add]; congr 1; ring
  simp only [h]
  rw [integral_const_mul]
  have hm := congrFun (mgf_id_gaussianReal (μ := (s + 3 * p / 2) / 3) (v := 1/3)) (-y)
  simp only [mgf, id] at hm
  rw [hm, ← exp_add]; congr 2; push_cast; ring

lemma optimal : OptimalDemand M0 PL 1 1 (fun s p => s - 3 * p / 2) := by
  have hmar : (sigPriceLaw M0 PL 1).map Prod.snd = M0.map PL := by
    unfold sigPriceLaw
    have hf : Measurable fun ω : (ℝ × ℝ) × ℝ => (ω.1.1 + ω.2, PL ω.1) := by unfold PL; fun_prop
    rw [Measure.map_map measurable_snd hf]
    have : (Prod.snd ∘ fun ω : (ℝ × ℝ) × ℝ => (ω.1.1 + ω.2, PL ω.1)) = PL ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map PL_meas measurable_fst, Measure.map_fst_prod]
    simp
  have hk : ∀ᵐ sp ∂(sigPriceLaw M0 PL 1), kappa M0 PL sp.2 = K0 sp.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [hmar]; exact kappa_ae)
  filter_upwards [belief_ae M0 PL_meas one_pos, hk] with sp h1 h2
  have hb : belief M0 PL 1 sp = gaussianReal ((sp.1 + 3 * sp.2 / 2) / 3) (1/3) := by
    rw [h1, BreonDrish165.tilted_apply]
    unfold tiltDens
    rw [h2]
    exact tilt_gauss sp.1 sp.2
  intro y _
  simp only [hb, util, Set.mem_setOf_eq]
  refine neg_le_neg (exp_le_exp.2 ?_)
  nlinarith [sq_nonneg (y - (sp.1 - 3 * sp.2 / 2))]

lemma clears (v z : ℝ) : ClearsAt (Measure.dirac ()) (fun _ => 1) (fun _ s p => s - 3 * p / 2) PL (v, z) := by
  have h : ∫ e, (v + e - 3 * PL (v, z) / 2) ∂(noise 1) = z := by
    have e1 : ∀ e : ℝ, v + e - 3 * PL (v, z) / 2 = e + z := by intro e; unfold PL; ring
    simp only [e1]
    have hn : noise 1 = gaussianReal 0 1 := by unfold noise; simp
    rw [hn, integral_add (show Integrable (fun e : ℝ => e) (gaussianReal 0 1) from
      (memLp_id_gaussianReal 1).integrable le_rfl) (integrable_const _), integral_id_gaussianReal]
    simp
  refine ⟨?_, ?_⟩
  · exact integrable_const _ |>.congr (ae_of_all _ fun _ => h.symm) 
  · simp only [h]; simp

/-- Claim (A) applies to this market: its hypotheses can all be met. -/
theorem instance_A : ∃ g : ℝ → ℝ, ∀ v z : ℝ, PL (v, z) = g ((∫ _ : Unit, (1:ℝ) / 1 ^ 2 ∂Measure.dirac ()) * v - z) := by
  have hac : M0 ≪ volume :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  have hpos : volume.restrict (Set.univ ×ˢ Set.univ) ≪ M0 := by
    rw [Set.univ_prod_univ, Measure.restrict_univ]
    exact (gaussianReal_absolutelyContinuous' 0 one_ne_zero).prod (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  obtain ⟨g, _, _, h⟩ := breonDrish_true_of_clearing_everywhere (I := Unit) (Measure.dirac ())
    (fun _ => 1) (fun _ => 1) measurable_const measurable_const (fun _ => one_pos) (fun _ => one_pos)
    (integrable_const _) Set.univ Set.univ isOpen_univ isOpen_univ convex_univ convex_univ
    M0 hac hpos (by simp) PL PL_meas (by unfold PL; fun_prop) (fun _ s p => s - 3 * p / 2)
    (by fun_prop) (ae_of_all _ fun _ => optimal) (fun v _ z _ => clears v z)
  exact ⟨g, fun v z => h v (Set.mem_univ _) z (Set.mem_univ _)⟩

end GateA
