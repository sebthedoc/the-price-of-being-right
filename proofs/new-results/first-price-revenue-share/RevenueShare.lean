import Mathlib

/-!
# A revenue share for first-price auctions with value-by-value learners

`N >= 2` bidders, values iid with a common law `η` on `[0, ∞)` with finite mean. In a joint law of
values and bids in which the others' bids are independent of the own value and no bidder gains by
a measurable deviation `value ↦ bid`, the expected highest bid is at least
`(√N - 1)/(√N + 1)` times the expected second highest value.

Main results: `B65.revenue_share`, `B65.revenue_share_regret`,
`B65.revenue_share_value_by_value`, `B65.common_value_revenue`,
`B65.uniform_isEq` (a non-vacuity example).
-/

set_option linter.all false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace B65

/-! ## The auction -/

section Auction

variable {N : ℕ} [NeZero N]

/-- The highest entry. -/
def top (a : Fin N → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty a

lemma le_top (a : Fin N → ℝ) (i : Fin N) : a i ≤ top a := Finset.le_sup' a (Finset.mem_univ i)

lemma top_le {a : Fin N → ℝ} {c : ℝ} (h : ∀ i, a i ≤ c) : top a ≤ c :=
  Finset.sup'_le _ _ fun i _ => h i

lemma exists_top (a : Fin N → ℝ) : ∃ i, a i = top a := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  exact ⟨i, h.symm⟩

lemma measurable_top : Measurable (top : (Fin N → ℝ) → ℝ) := by
  have : (top : (Fin N → ℝ) → ℝ)
      = Finset.univ.sup' Finset.univ_nonempty (fun j (a : Fin N → ℝ) => a j) := by
    funext a
    rw [Finset.sup'_apply]
    rfl
  rw [this]
  exact Finset.measurable_sup' _ fun j _ => measurable_pi_apply j

/-- A tie rule: the object is given, with some probabilities, to a highest bidder. -/
structure TieRule (N : ℕ) [NeZero N] where
  sh : (Fin N → ℝ) → Fin N → ℝ
  meas : ∀ i, Measurable fun a => sh a i
  nonneg : ∀ a i, 0 ≤ sh a i
  sum_one : ∀ a, ∑ i, sh a i = 1
  highest : ∀ a i, a i < top a → sh a i = 0

lemma TieRule.le_one (T : TieRule N) (a : Fin N → ℝ) (i : Fin N) : T.sh a i ≤ 1 := by
  rw [← T.sum_one a]
  exact Finset.single_le_sum (f := fun j => T.sh a j) (fun j _ => T.nonneg a j) (Finset.mem_univ i)

lemma TieRule.strict (T : TieRule N) (a : Fin N → ℝ) (i : Fin N) (h : ∀ j, j ≠ i → a j < a i) :
    T.sh a i = 1 := by
  rw [← T.sum_one a, Finset.sum_eq_single i (fun j _ hj => ?_)
    (fun h => absurd (Finset.mem_univ i) h)]
  exact T.highest a j ((h j hj).trans_le (le_top a i))

/-- The tie rule that splits equally. -/
def equalSplit (N : ℕ) [NeZero N] : TieRule N where
  sh a i := if a i = top a then ((Finset.univ.filter fun j => a j = top a).card : ℝ)⁻¹ else 0
  meas i := by
    have hs : ∀ j : Fin N, MeasurableSet {a : Fin N → ℝ | a j = top a} := fun j =>
      measurableSet_eq_fun (measurable_pi_apply j) measurable_top
    refine Measurable.ite (hs i) (Measurable.inv ?_) measurable_const
    convert Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun j _ =>
      Measurable.ite (hs j) (measurable_const (a := (1:ℝ))) (measurable_const (a := (0:ℝ)))
      using 1
    funext a
    rw [Finset.sum_boole]
    rfl
  nonneg a i := by split <;> positivity
  sum_one a := by
    have h : (Finset.univ.filter fun j => a j = top a).card ≠ 0 := by
      obtain ⟨i, hi⟩ := exists_top a
      exact Finset.card_ne_zero.2 ⟨i, by simpa using hi⟩
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (by exact_mod_cast h)]
  highest a i h := if_neg h.ne

/-- Payoff of bidder `i` with values `v` and bids `a`. -/
def pay (T : TieRule N) (i : Fin N) (v a : Fin N → ℝ) : ℝ := T.sh a i * (v i - a i)

variable (hN : 2 ≤ N)

include hN in
lemma erase_ne (i : Fin N) : (Finset.univ.erase i : Finset (Fin N)).Nonempty := by
  have : 0 < (Finset.univ.erase i : Finset (Fin N)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  exact Finset.card_pos.1 this

/-- The highest entry among the others. -/
def others (i : Fin N) (a : Fin N → ℝ) : ℝ := (Finset.univ.erase i).sup' (erase_ne hN i) a

/-- The second highest entry. -/
def second (a : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => others hN i a

lemma others_le_iff (i : Fin N) (a : Fin N → ℝ) (c : ℝ) :
    others hN i a ≤ c ↔ ∀ j, j ≠ i → a j ≤ c := by
  simp [others, Finset.sup'_le_iff]

lemma others_lt_iff (i : Fin N) (a : Fin N → ℝ) (c : ℝ) :
    others hN i a < c ↔ ∀ j, j ≠ i → a j < c := by
  simp [others, Finset.sup'_lt_iff]

lemma others_le_top (i : Fin N) (a : Fin N → ℝ) : others hN i a ≤ top a :=
  (others_le_iff hN i a _).2 fun j _ => le_top a j

lemma others_nonneg (i : Fin N) {a : Fin N → ℝ} (h : ∀ j, 0 ≤ a j) : 0 ≤ others hN i a := by
  obtain ⟨j, hj⟩ := erase_ne hN i
  exact (h j).trans (Finset.le_sup' a hj)

lemma measurable_others (i : Fin N) : Measurable (others hN i) := by
  have : others hN i = (Finset.univ.erase i).sup' (erase_ne hN i)
      (fun j (a : Fin N → ℝ) => a j) := by
    funext a
    rw [Finset.sup'_apply]
    rfl
  rw [this]
  exact Finset.measurable_sup' _ fun j _ => measurable_pi_apply j

/-- What `i` earns from the bid `d` if it counts as winning only when `d` is strictly above all
other bids. -/
def gain (i : Fin N) (d : ℝ) (z : (Fin N → ℝ) × (Fin N → ℝ)) : ℝ :=
  if ∀ j, j ≠ i → z.2 j < d then z.1 i - d else 0

/-- **Equilibrium with regret at most `ε`.** Values are iid with law `η`; the others' bids are
independent of the own value; no bidder gains more than `ε` by any measurable deviation that bids
`d w` with `0 ≤ d w ≤ w` at own value `w`, the deviator being credited only with the strict wins
(`gain`). This is implied by the usual condition with any tie rule (`obey_of_deviation`) and by
the condition value by value (`obey_of_value_by_value`). The expected highest bid is finite. -/
structure IsEq (T : TieRule N) (η : Measure ℝ) (σ : Measure ((Fin N → ℝ) × (Fin N → ℝ)))
    (ε : ℝ) : Prop where
  prob : IsProbabilityMeasure σ
  values : σ.map Prod.fst = Measure.pi fun _ => η
  bids : ∀ᵐ z ∂σ, ∀ i, 0 ≤ z.2 i
  indep : ∀ i, IndepFun (fun z => z.1 i) (fun z (j : {j : Fin N // j ≠ i}) => z.2 j) σ
  int_rev : Integrable (fun z => top z.2) σ
  obey : ∀ i, ∀ d : ℝ → ℝ, Measurable d → (∀ w, 0 ≤ w → d w ∈ Icc 0 w) →
    ∫ z, gain i (d (z.1 i)) z ∂σ ≤ (∫ z, pay T i z.1 z.2 ∂σ) + ε

/-- Expected highest bid. -/
def revenue (σ : Measure ((Fin N → ℝ) × (Fin N → ℝ))) : ℝ := ∫ z, top z.2 ∂σ

end Auction

/-! ## Quantile function -/

section Quantile

variable (η : Measure ℝ)

/-- Quantile function on `(0,1)`, zero elsewhere. -/
def xq (r : ℝ) : ℝ := if r ∈ Ioo (0:ℝ) 1 then sInf {z | 0 ≤ z ∧ r ≤ cdf η z} else 0

variable {η} [IsProbabilityMeasure η]

lemma cdf_neg (h0 : ∀ᵐ w ∂η, 0 ≤ w) {z : ℝ} (hz : z < 0) : cdf η z = 0 := by
  rw [cdf_eq_real, measureReal_def, measure_mono_null (t := {w | ¬ 0 ≤ w}) (fun w hw => ?_)
    (ae_iff.1 h0), ENNReal.toReal_zero]
  exact not_le.2 (lt_of_le_of_lt hw hz)

lemma xq_nonneg (r : ℝ) : 0 ≤ xq η r := by
  unfold xq
  split
  · exact Real.sInf_nonneg fun z hz => hz.1
  · exact le_rfl

lemma xq_le_iff (h0 : ∀ᵐ w ∂η, 0 ≤ w) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (z : ℝ) :
    xq η r ≤ z ↔ r ≤ cdf η z := by
  rw [xq, if_pos hr]
  set S := {z | 0 ≤ z ∧ r ≤ cdf η z} with hS
  have hbdd : BddBelow S := ⟨0, fun w hw => hw.1⟩
  have hne : S.Nonempty := by
    have h1 : ∀ᶠ w in atTop, r < cdf η w := (tendsto_cdf_atTop η).eventually_const_lt hr.2
    obtain ⟨w, hw, hw0⟩ := (h1.and (eventually_ge_atTop 0)).exists
    exact ⟨w, hw0, hw.le⟩
  constructor
  · intro h
    have key : ∀ w, z < w → r ≤ cdf η w := by
      intro w hw
      obtain ⟨s, hs, hsw⟩ := exists_lt_of_csInf_lt hne (h.trans_lt hw)
      exact hs.2.trans (monotone_cdf η hsw.le)
    have hc : Tendsto (cdf η) (𝓝[>] z) (𝓝 (cdf η z)) :=
      ((cdf η).right_continuous z).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    refine ge_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using key w hw
  · intro h
    refine csInf_le hbdd ⟨?_, h⟩
    by_contra hz
    rw [cdf_neg h0 (not_le.1 hz)] at h
    exact absurd hr.1 (not_lt.2 h)

lemma xq_mono (h0 : ∀ᵐ w ∂η, 0 ≤ w) : MonotoneOn (xq η) (Ioo 0 1) := fun s hs t ht hst =>
  (xq_le_iff h0 hs _).2 (hst.trans ((xq_le_iff h0 ht _).1 le_rfl))

lemma measurable_xq (h0 : ∀ᵐ w ∂η, 0 ≤ w) : Measurable (xq η) := by
  refine measurable_of_Iic fun z => ?_
  have : xq η ⁻¹' Iic z = (Ioo (0:ℝ) 1 ∩ Iic (cdf η z)) ∪ ((Ioo (0:ℝ) 1)ᶜ ∩ {_r | 0 ≤ z}) := by
    ext r
    by_cases hr : r ∈ Ioo (0:ℝ) 1
    · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, hr,
        not_true, false_and, or_false, true_and]
      exact xq_le_iff h0 hr z
    · have : xq η r = 0 := if_neg hr
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, hr,
        not_false_iff, true_and, false_and, false_or, mem_setOf_eq, this]
  rw [this]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

lemma map_xq (h0 : ∀ᵐ w ∂η, 0 ≤ w) : (volume.restrict (Ioo (0:ℝ) 1)).map (xq η) = η := by
  have hm := measurable_xq h0
  haveI : IsProbabilityMeasure (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by simp⟩
  haveI : IsProbabilityMeasure ((volume.restrict (Ioo (0:ℝ) 1)).map (xq η)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  refine Measure.ext_of_Iic _ _ fun z => ?_
  have e : xq η ⁻¹' Iic z ∩ Ioo 0 1 = Ioo 0 1 ∩ Iic (cdf η z) := by
    ext r
    constructor
    · rintro ⟨h, hr⟩; exact ⟨hr, (xq_le_iff h0 hr z).1 h⟩
    · rintro ⟨hr, h⟩; exact ⟨(xq_le_iff h0 hr z).2 h, hr⟩
  have e2 : volume (Ioo (0:ℝ) 1 ∩ Iic (cdf η z)) = ENNReal.ofReal (cdf η z) := by
    refine le_antisymm ?_ ?_
    · refine (measure_mono (t := Ioc 0 (cdf η z)) fun r hr => ?_).trans_eq ?_
      · exact ⟨hr.1.1, hr.2⟩
      · rw [Real.volume_Ioc, sub_zero]
    · refine le_of_eq_of_le ?_ (measure_mono (s := Ioo 0 (cdf η z)) fun r hr => ?_)
      · rw [Real.volume_Ioo, sub_zero]
      · exact ⟨⟨hr.1, hr.2.trans_le (cdf_le_one _ _)⟩, hr.2.le⟩
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply' measurableSet_Ioo, e, e2,
    ofReal_cdf]

lemma int_xq (h0 : ∀ᵐ w ∂η, 0 ≤ w) (hint : Integrable (fun w => w) η) :
    IntegrableOn (xq η) (Ioo 0 1) := by
  rw [← map_xq h0] at hint
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_xq h0).aemeasurable).1 hint

/-- Layer cake for integrals against the quantile function. -/
lemma layer (h0 : ∀ᵐ w ∂η, 0 ≤ w) (hint : Integrable (fun w => w) η) {g : ℝ → ℝ}
    (hg : Continuous g) :
    Integrable (fun z => ∫ r in Ioo (cdf η z) 1, g r) (volume.restrict (Ioi (0:ℝ))) ∧
    ∫ r in Ioo (0:ℝ) 1, xq η r * g r = ∫ z in Ioi (0:ℝ), ∫ r in Ioo (cdf η z) 1, g r := by
  have hm := measurable_xq h0
  set μ := volume.restrict (Ioo (0:ℝ) 1) with hμ
  set ν := volume.restrict (Ioi (0:ℝ)) with hν
  set F : ℝ → ℝ → ℝ := fun r z => (Iio (xq η r)).indicator (fun _ => g r) z with hF
  have hFm : Measurable (Function.uncurry F) := by
    have : Function.uncurry F
        = {p : ℝ × ℝ | p.2 < xq η p.1}.indicator (fun p => g p.1) := by
      funext p
      simp only [Function.uncurry, hF, indicator_apply, mem_Iio, mem_setOf_eq]
    rw [this]
    exact (hg.measurable.comp measurable_fst).indicator
      (measurableSet_lt measurable_snd (hm.comp measurable_fst))
  have hinner : ∀ (h : ℝ → ℝ) (r : ℝ),
      ∫ z, (Iio (xq η r)).indicator (fun _ => h r) z ∂ν = xq η r * h r := by
    intro h r
    rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul, hν, measureReal_def,
      Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (xq_nonneg r)]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  have hFi : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine ae_of_all _ fun r => ?_
      show Integrable ((Iio (xq η r)).indicator fun _ => g r) ν
      refine (integrable_indicator_iff measurableSet_Iio).2 ?_
      haveI : IsFiniteMeasure (ν.restrict (Iio (xq η r))) := ⟨by
        rw [Measure.restrict_apply_univ, hν, Measure.restrict_apply measurableSet_Iio,
          Iio_inter_Ioi, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top⟩
      exact integrable_const (g r)
    · have e : (fun r => ∫ z, ‖Function.uncurry F (r, z)‖ ∂ν) = fun r => xq η r * ‖g r‖ := by
        funext r
        rw [← hinner (fun r => ‖g r‖) r]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [Function.uncurry, hF, norm_indicator_eq_indicator_norm]
      rw [e]
      refine Integrable.mono' ((int_xq h0 hint).const_mul C)
        (hm.mul hg.norm.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (xq_nonneg r) (norm_nonneg _)), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC r ⟨hr.1.le, hr.2.le⟩) (xq_nonneg r)
  have hz : ∀ z ∈ Ioi (0:ℝ), ∫ r, F r z ∂μ = ∫ r in Ioo (cdf η z) 1, g r := by
    intro z _
    have e : ∫ r, F r z ∂μ = ∫ r, (Ioi (cdf η z)).indicator g r ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have : z < xq η r ↔ cdf η z < r := by
        rw [← not_le, ← not_le, xq_le_iff h0 hr]
      simp only [hF, indicator_apply, mem_Iio, mem_Ioi, this]
    rw [e, integral_indicator measurableSet_Ioi, hμ, Measure.restrict_restrict measurableSet_Ioi,
      inter_comm, Ioo_inter_Ioi, max_eq_right (cdf_nonneg _ _)]
  have hz' : (fun z => ∫ r, F r z ∂μ) =ᵐ[ν] fun z => ∫ r in Ioo (cdf η z) 1, g r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z h using hz z h
  refine ⟨hFi.integral_prod_right.congr hz', ?_⟩
  have h1 : ∫ r, xq η r * g r ∂μ = ∫ r, ∫ z, F r z ∂ν ∂μ :=
    integral_congr_ae (ae_of_all _ fun r => (hinner g r).symm)
  rw [h1, integral_integral_swap hFi]
  exact integral_congr_ae hz'

end Quantile

end B65

namespace B65

/-! ## One deviation for all types together -/

section Lemma

variable (η : Measure ℝ) (κ : ℝ)

/-- The deviation of the quantile `t`: solves `κ d' = x - d`, `d 0 = 0`. -/
def dq (t : ℝ) : ℝ := κ⁻¹ * ∫ r in (0:ℝ)..t, Real.exp (-(t - r) / κ) * xq η r

variable {η κ} [IsProbabilityMeasure η]
  (h0 : ∀ᵐ w ∂η, 0 ≤ w) (hint : Integrable (fun w => w) η) (hκ : 0 < κ)

include h0 hint in
lemma xq_ii {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (xq η) volume a b := by
  have h : IntervalIntegrable (xq η) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (int_xq h0 hint)
  exact h.mono_set (by rw [uIcc_of_le (zero_le_one' ℝ)]; exact uIcc_subset_Icc ha hb)

include h0 hint in
lemma exp_ii {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (t : ℝ) :
    IntervalIntegrable (fun r => Real.exp (-(t - r) / κ) * xq η r) volume a b :=
  (xq_ii h0 hint ha hb).continuousOn_mul (by fun_prop : Continuous _).continuousOn

lemma int_exp (hκ : 0 < κ) (a b t : ℝ) :
    ∫ r in a..b, Real.exp (-(t - r) / κ)
      = κ * (Real.exp (-(t - b) / κ) - Real.exp (-(t - a) / κ)) := by
  have h : ∀ r, HasDerivAt (fun r => κ * Real.exp (-(t - r) / κ)) (Real.exp (-(t - r) / κ)) r := by
    intro r
    have h1 : HasDerivAt (fun r => -(t - r) / κ) (1 / κ) r := by
      have := (((hasDerivAt_id r).const_sub t).neg).div_const κ
      simpa using this
    have := (h1.exp).const_mul κ
    refine this.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r)
    ((by fun_prop : Continuous fun r => Real.exp (-(t - r) / κ)).intervalIntegrable _ _)]
  ring

include h0 hκ in
lemma dq_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ dq η κ t :=
  mul_nonneg (inv_nonneg.2 hκ.le) (intervalIntegral.integral_nonneg ht fun r _ =>
    mul_nonneg (Real.exp_pos _).le (xq_nonneg r))

include h0 hint in
lemma dq_cont : ContinuousOn (dq η κ) (Icc 0 1) := by
  have e : dq η κ = fun t => κ⁻¹ * (Real.exp (-t / κ)
      * ∫ r in (0:ℝ)..t, Real.exp (r / κ) * xq η r) := by
    funext t
    have h : ∫ r in (0:ℝ)..t, Real.exp (-(t - r) / κ) * xq η r
        = Real.exp (-t / κ) * ∫ r in (0:ℝ)..t, Real.exp (r / κ) * xq η r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      show Real.exp (-(t - r) / κ) * xq η r
        = Real.exp (-t / κ) * (Real.exp (r / κ) * xq η r)
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    unfold dq
    rw [h]
  have h1 : IntervalIntegrable (fun r => Real.exp (r / κ) * xq η r) volume 0 1 :=
    (xq_ii h0 hint (by simp) (by simp)).continuousOn_mul
      (by fun_prop : Continuous fun r => Real.exp (r / κ)).continuousOn
  have h2 := intervalIntegral.continuousOn_primitive_interval' h1 (a := 0) left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at h2
  rw [e]
  exact continuousOn_const.mul ((by fun_prop : Continuous fun t => Real.exp (-t / κ)).continuousOn.mul h2)

include h0 hint hκ in
/-- Where `x ≥ c` on `(s, t)`, `d t` is at least the mixture of `d s` and `c`. -/
lemma dq_step {s t c : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t)
    (hc : ∀ r ∈ Ioo s t, c ≤ xq η r) :
    Real.exp (-(t - s) / κ) * dq η κ s + (1 - Real.exp (-(t - s) / κ)) * c ≤ dq η κ t := by
  have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have e1 : ∫ r in (0:ℝ)..s, Real.exp (-(t - r) / κ) * xq η r
      = Real.exp (-(t - s) / κ) * ∫ r in (0:ℝ)..s, Real.exp (-(s - r) / κ) * xq η r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    show _ = _ * (_ * _)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : c * (κ * (1 - Real.exp (-(t - s) / κ)))
      ≤ ∫ r in s..t, Real.exp (-(t - r) / κ) * xq η r := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
      (f := fun r => c * Real.exp (-(t - r) / κ))
      (g := fun r => Real.exp (-(t - r) / κ) * xq η r) hst
      ((by fun_prop : Continuous fun r => c * Real.exp (-(t - r) / κ)).intervalIntegrable _ _)
      (exp_ii h0 hint hs ht t) fun r hr => by
        rw [mul_comm c]; exact mul_le_mul_of_nonneg_left (hc r hr) (Real.exp_pos _).le
    rw [intervalIntegral.integral_const_mul, int_exp hκ] at h
    simpa using h
  unfold dq
  rw [← intervalIntegral.integral_add_adjacent_intervals (exp_ii h0 hint h00 hs t)
    (exp_ii h0 hint hs ht t), e1, mul_add]
  refine add_le_add (le_of_eq (by ring)) ?_
  have := mul_le_mul_of_nonneg_left e2 (inv_nonneg.2 hκ.le)
  refine le_trans (le_of_eq ?_) this
  field_simp

include h0 hint hκ in
lemma dq_le {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : dq η κ t ≤ xq η t := by
  have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
    (f := fun r => Real.exp (-(t - r) / κ) * xq η r)
    (g := fun r => Real.exp (-(t - r) / κ) * xq η t) ht.1.le
    (exp_ii h0 hint h00 htI t)
    ((by fun_prop : Continuous fun r => Real.exp (-(t - r) / κ) * xq η t).intervalIntegrable _ _)
    fun r hr => mul_le_mul_of_nonneg_left
      (xq_mono h0 ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2.le) (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const, int_exp hκ] at h
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero, sub_zero] at h
  have h2 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hκ.le)
  rw [mul_assoc, inv_mul_cancel_left₀ hκ.ne'] at h2
  refine h2.trans (mul_le_of_le_one_left (xq_nonneg t) ?_)
  linarith [Real.exp_pos (-t / κ)]

include h0 hint hκ in
lemma dq_mono : MonotoneOn (dq η κ) (Ioo 0 1) := by
  intro s hs t ht hst
  have h := dq_step h0 hint hκ (c := xq η s) ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hst
    fun r hr => xq_mono h0 hs ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩ hr.1.le
  refine le_trans ?_ h
  have h1 := dq_le h0 hint hκ hs
  have h2 : Real.exp (-(t - s) / κ) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le)
  have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h2)
  linear_combination this

include h0 hint hκ in
/-- `κ d τ + ∫_0^τ d = ∫_0^τ x`. -/
lemma dq_identity {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) :
    κ * dq η κ τ + ∫ t in (0:ℝ)..τ, dq η κ t = ∫ t in (0:ℝ)..τ, xq η t := by
  have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  set μ := volume.restrict (Ioc (0:ℝ) τ) with hμ
  have hxm := measurable_xq h0
  have hxi : Integrable (xq η) μ := (xq_ii h0 hint h00 hτ).1
  set F : ℝ → ℝ → ℝ := fun t r =>
    (Iic t).indicator (fun r => κ⁻¹ * (Real.exp (-(t - r) / κ) * xq η r)) r with hF
  have hFm : Measurable (Function.uncurry F) := by
    have : Function.uncurry F = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
        (fun p => κ⁻¹ * (Real.exp (-(p.1 - p.2) / κ) * xq η p.2)) := by
      funext p
      simp only [Function.uncurry, hF, indicator_apply, mem_Iic, mem_setOf_eq]
    rw [this]
    refine Measurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
    exact measurable_const.mul ((by fun_prop : Continuous fun p : ℝ × ℝ =>
      Real.exp (-(p.1 - p.2) / κ)).measurable.mul (hxm.comp measurable_snd))
  have hFi : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hb : Integrable (fun p : ℝ × ℝ => κ⁻¹ * xq η p.2) (μ.prod μ) :=
      (hxi.comp_snd μ).const_mul _
    refine hb.mono' hFm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, hF, indicator_apply, mem_Iic]
    have hk : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
    split
    · rename_i h
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg hk (mul_nonneg (Real.exp_pos _).le (xq_nonneg _)))]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (xq_nonneg _) ?_) hk
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le)
    · rw [norm_zero]; exact mul_nonneg hk (xq_nonneg _)
  have h1 : ∫ t in (0:ℝ)..τ, dq η κ t = ∫ t, ∫ r, F t r ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hτ.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [hF]
    rw [integral_indicator measurableSet_Iic, hμ, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioc_inter_Iic, min_eq_right ht.2, dq, intervalIntegral.integral_of_le ht.1.le,
      integral_const_mul]
  have h2 : ∀ r ∈ Ioc (0:ℝ) τ, ∫ t, F t r ∂μ
      = xq η r - κ⁻¹ * (κ * (Real.exp (-(τ - r) / κ) * xq η r)) := by
    intro r hr
    have e : ∫ t, F t r ∂μ
        = ∫ t, (Ici r).indicator (fun t => κ⁻¹ * (Real.exp (-(t - r) / κ) * xq η r)) t ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [hF, indicator_apply, mem_Iic, mem_Ici]
    have e2 : (Ici r ∩ Ioc 0 τ : Set ℝ) = Icc r τ := by
      ext t
      constructor
      · rintro ⟨a, -, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨a, hr.1.trans_le a, b⟩
    have e3 : ∫ t in r..τ, Real.exp (-(t - r) / κ) = κ * (1 - Real.exp (-(τ - r) / κ)) := by
      have : ∫ t in r..τ, Real.exp (-(t - r) / κ)
          = ∫ t in r..τ, Real.exp (-(τ - (τ + r - t)) / κ) := by
        congr 1
        funext t
        congr 2
        ring
      rw [this, intervalIntegral.integral_comp_sub_left (fun y => Real.exp (-(τ - y) / κ)),
        int_exp hκ]
      have a1 : τ + r - τ = r := by ring
      have a2 : τ + r - r = τ := by ring
      rw [a1, a2]
      simp
    rw [e, integral_indicator measurableSet_Ici, hμ, Measure.restrict_restrict measurableSet_Ici,
      e2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, e3]
    field_simp
  have h3 : κ * dq η κ τ = ∫ r, κ⁻¹ * (κ * (Real.exp (-(τ - r) / κ) * xq η r)) ∂μ := by
    unfold dq
    rw [mul_inv_cancel_left₀ hκ.ne', intervalIntegral.integral_of_le hτ.1, ← hμ]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [inv_mul_cancel_left₀ hκ.ne']
  have h4 : Integrable (fun r => κ⁻¹ * (κ * (Real.exp (-(τ - r) / κ) * xq η r))) μ :=
    (((exp_ii h0 hint h00 hτ τ).1).const_mul κ).const_mul κ⁻¹
  rw [h1, integral_integral_swap hFi, h3, intervalIntegral.integral_of_le hτ.1, ← hμ,
    setIntegral_congr_fun (μ := volume) measurableSet_Ioc h2, ← hμ, integral_sub hxi h4]
  ring

include h0 hint hκ in
/-- **The lemma.** For the law `lam` of the highest other bid, the deviation `d` earns at least
`∫ x e^{-(1-t)/κ} - κ E M`. -/
lemma dev_lower {lam : Measure ℝ} [IsProbabilityMeasure lam] (hl : ∀ᵐ m ∂lam, 0 ≤ m)
    (hli : Integrable (fun m => m) lam) :
    (∫ t in Ioo (0:ℝ) 1, xq η t * Real.exp (-(1 - t) / κ)) - κ * ∫ m, m ∂lam
      ≤ ∫ t in Ioo (0:ℝ) 1, (xq η t - dq η κ t) * lam.real (Iio (dq η κ t)) := by
  have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  set μ := volume.restrict (Ioo (0:ℝ) 1) with hμ
  have hxm := measurable_xq h0
  have hxi : Integrable (xq η) μ := int_xq h0 hint
  have hdc := dq_cont (κ := κ) h0 hint
  have hdm : AEMeasurable (dq η κ) μ :=
    ((hdc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).aemeasurable
  set d := hdm.mk (dq η κ) with hd
  have hdmm : Measurable d := hdm.measurable_mk
  have hde : ∀ᵐ t ∂μ, dq η κ t = d t := hdm.ae_eq_mk
  have hdi : Integrable (dq η κ) μ :=
    (hdc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  set f := fun t => xq η t - dq η κ t with hf
  have hfi : Integrable f μ := hxi.sub hdi
  have hf0 : ∀ᵐ t ∂μ, 0 ≤ f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      using sub_nonneg.2 (dq_le h0 hint hκ ht)
  -- the integral of `x - d`
  have hIoo : ∀ g : ℝ → ℝ, ∫ t, g t ∂μ = ∫ t in (0:ℝ)..1, g t := fun g => by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hfI : ∫ t, f t ∂μ = ∫ t, xq η t * Real.exp (-(1 - t) / κ) ∂μ := by
    have h1 := dq_identity h0 hint hκ h11
    have h2 : κ * dq η κ 1 = ∫ t, xq η t * Real.exp (-(1 - t) / κ) ∂μ := by
      unfold dq
      rw [mul_inv_cancel_left₀ hκ.ne', hIoo]
      simp only [mul_comm]
    rw [hf, integral_sub hxi hdi, hIoo (xq η), hIoo (dq η κ)]
    linarith
  -- the mass lost where the deviation bid does not win
  set A : Set (ℝ × ℝ) := {p | d p.1 ≤ p.2} with hA
  have hAm : MeasurableSet A := measurableSet_le (hdmm.comp measurable_fst) measurable_snd
  set H : ℝ × ℝ → ℝ := A.indicator (fun p => f p.1) with hH
  have hHi : Integrable H (μ.prod lam) := (hfi.comp_fst lam).indicator hAm
  have hfix : ∀ m, 0 ≤ m → ∫ t, H (t, m) ∂μ ≤ κ * m := by
    intro m hm
    set B := {t | t ∈ Ioo (0:ℝ) 1 ∧ dq η κ t ≤ m} with hB
    set τ := sSup (insert 0 B) with hτ
    have hbdd : BddAbove (insert (0:ℝ) B) := ⟨1, fun t ht => by
      rcases ht with rfl | ht
      · exact zero_le_one
      · exact ht.1.2.le⟩
    have hτ0 : 0 ≤ τ := le_csSup hbdd (mem_insert _ _)
    have hτ1 : τ ≤ 1 := csSup_le (insert_nonempty _ _) fun t ht => by
      rcases ht with rfl | ht
      · exact zero_le_one
      · exact ht.1.2.le
    have hbelow : ∀ t ∈ Ioo 0 τ, t ∈ B := by
      intro t ht
      obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) ht.2
      rcases hs with rfl | hs
      · exact absurd hts (not_lt.2 ht.1.le)
      have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, hts.trans hs.1.2⟩
      exact ⟨htI, (dq_mono h0 hint hκ htI hs.1 hts.le).trans hs.2⟩
    have hdτ : dq η κ τ ≤ m := by
      rcases hτ0.eq_or_lt with h | h
      · rw [← h, dq, intervalIntegral.integral_same, mul_zero]; exact hm
      have hc : ContinuousWithinAt (dq η κ) (Ioo 0 τ) τ :=
        (hdc τ ⟨hτ0, hτ1⟩).mono fun t ht => ⟨ht.1.le, ht.2.le.trans hτ1⟩
      haveI : (𝓝[Ioo 0 τ] τ).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo h.ne]
        exact right_mem_Icc.2 h.le
      refine le_of_tendsto hc ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using (hbelow t ht).2
    have hae : ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 → (d t ≤ m ↔ t ∈ Ioc 0 τ) := by
      have h1 := (ae_restrict_iff' measurableSet_Ioo).1 hde
      filter_upwards [h1, Measure.ae_ne volume τ] with t ht hne htI
      rw [← ht htI]
      constructor
      · intro h
        exact ⟨htI.1, le_csSup hbdd (mem_insert_of_mem _ ⟨htI, h⟩)⟩
      · intro h
        exact (hbelow t ⟨h.1, lt_of_le_of_ne h.2 hne⟩).2
    have e : ∫ t, H (t, m) ∂μ = ∫ t in Ioc 0 τ, f t := by
      have e1 : ∫ t, H (t, m) ∂μ = ∫ t, (Ioc 0 τ).indicator f t ∂μ := by
        refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).2 ?_)
        filter_upwards [hae] with t ht htI
        have : (t, m) ∈ A ↔ t ∈ Ioc 0 τ := ht htI
        by_cases h : t ∈ Ioc 0 τ
        · rw [hH, indicator_of_mem (this.2 h), indicator_of_mem h]
        · rw [hH, indicator_of_notMem (fun c => h (this.1 c)), indicator_of_notMem h]
      rw [e1, integral_indicator measurableSet_Ioc, hμ, Measure.restrict_restrict measurableSet_Ioc]
      refine setIntegral_congr_set ?_
      refine ae_eq_set.2 ⟨?_, ?_⟩
      · rw [diff_eq_empty.2 inter_subset_left, measure_empty]
      · refine measure_mono_null (t := {1}) (fun t ht => ?_) (by simp)
        have h1 : t ≤ 1 := ht.1.2.trans hτ1
        refine (h1.eq_or_lt).resolve_right fun h => ht.2 ⟨ht.1, ht.1.1, h⟩
    have h2 := dq_identity h0 hint hκ ⟨hτ0, hτ1⟩
    have i1 := xq_ii h0 hint h00 ⟨hτ0, hτ1⟩
    have i2 : IntervalIntegrable (dq η κ) volume 0 τ :=
      (hdc.mono (uIcc_subset_Icc h00 ⟨hτ0, hτ1⟩)).intervalIntegrable
    rw [e, ← intervalIntegral.integral_of_le hτ0, hf, intervalIntegral.integral_sub i1 i2]
    have := mul_le_mul_of_nonneg_left hdτ hκ.le
    linarith
  have hlost : ∫ t, f t * lam.real (Ici (d t)) ∂μ ≤ κ * ∫ m, m ∂lam := by
    have e : ∫ t, f t * lam.real (Ici (d t)) ∂μ = ∫ m, ∫ t, H (t, m) ∂μ ∂lam := by
      rw [← integral_integral_swap (f := fun t m => H (t, m)) hHi]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      have : (fun m => H (t, m)) = (Ici (d t)).indicator fun _ => f t := by
        funext m
        simp only [hH, hA, indicator_apply, mem_setOf_eq, mem_Ici]
      simp only [this]
      rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]
    rw [e, ← integral_const_mul]
    refine integral_mono_ae hHi.integral_prod_right (hli.const_mul κ) ?_
    filter_upwards [hl] with m hm using hfix m hm
  have hG : Measurable fun c : ℝ => lam.real (Iio c) :=
    Monotone.measurable fun a b h => measureReal_mono (Iio_subset_Iio h)
  have hsplit : ∀ᵐ t ∂μ, (xq η t - dq η κ t) * lam.real (Iio (dq η κ t))
      = f t - f t * lam.real (Ici (d t)) := by
    filter_upwards [hde] with t ht
    have : lam.real (Ici (d t)) = 1 - lam.real (Iio (d t)) := by
      rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
    rw [this, ht, hf]
    simp only [ht]
    ring
  have hi2 : Integrable (fun t => f t * lam.real (Ici (d t))) μ := by
    refine hfi.mul_bdd (c := 1) ?_ (ae_of_all _ fun t => ?_)
    · have : (fun t => lam.real (Ici (d t))) = fun t => 1 - lam.real (Iio (d t)) := by
        funext t
        rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
      rw [this]
      exact (measurable_const.sub (hG.comp hdmm)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  rw [integral_congr_ae hsplit, integral_sub hfi hi2, hfI]
  linarith

include h0 hint hκ in
/-- A measurable deviation that depends on the value only does as well (atoms are harmless). -/
lemma dev_value {lam : Measure ℝ} [IsProbabilityMeasure lam] (hl : ∀ᵐ m ∂lam, 0 ≤ m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ → ℝ, Measurable d ∧ (∀ w, 0 ≤ w → d w ∈ Icc 0 w) ∧
      (∫ t in Ioo (0:ℝ) 1, (xq η t - dq η κ t) * lam.real (Iio (dq η κ t))) - δ
        ≤ ∫ w, (w - d w) * lam.real (Iio (d w)) ∂η := by
  set G := fun c : ℝ => lam.real (Iio c) with hGd
  have hGm : Measurable G :=
    Monotone.measurable fun a b h => measureReal_mono (Iio_subset_Iio h)
  have hG0 : ∀ c, 0 ≤ G c := fun c => measureReal_nonneg
  have hG1 : ∀ c, G c ≤ 1 := fun c => measureReal_le_one
  have hGz : G 0 = 0 := by
    show lam.real (Iio 0) = 0
    rw [measureReal_def, measure_mono_null (t := {m | ¬ 0 ≤ m}) (fun m hm => not_le.2 hm)
      (ae_iff.1 hl), ENNReal.toReal_zero]
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq ℝ
  obtain ⟨D, hDc, hDd⟩ : ∃ D : Set ℝ, D.Countable ∧ Dense D :=
    TopologicalSpace.exists_countable_dense ℝ
  obtain ⟨r, hr⟩ := (hDc.insert 0).exists_eq_range (insert_nonempty _ _)
  set e : ℕ → ℝ → ℝ := fun n w => if 0 ≤ r n ∧ r n ≤ w then r n else 0 with he
  have hem : ∀ n, Measurable (e n) := fun n => by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter measurableSet_Ici
  have hemem : ∀ n w, 0 ≤ w → e n w ∈ Icc 0 w := by
    intro n w hw
    simp only [he]
    split
    · rename_i h; exact h
    · exact ⟨le_rfl, hw⟩
  set F : ℕ → ℝ → ℝ := fun n w => (w - e n w) * G (e n w) with hF
  have hFm : ∀ n, Measurable (F n) := fun n =>
    (measurable_id.sub (hem n)).mul (hGm.comp (hem n))
  have hFneg : ∀ n w, w < 0 → F n w = 0 := by
    intro n w hw
    have : e n w = 0 := if_neg fun h => absurd (h.1.trans h.2) (not_le.2 hw)
    simp only [hF, this, hGz, mul_zero]
  have hFle : ∀ n w, F n w ≤ max w 0 := by
    intro n w
    rcases le_or_gt 0 w with hw | hw
    · have h := hemem n w hw
      refine le_trans ?_ (le_max_left _ _)
      exact (mul_le_of_le_one_right (sub_nonneg.2 h.2) (hG1 _)).trans (sub_le_self _ h.1)
    · rw [hFneg n w hw]; exact le_max_right _ _
  have hbdd : ∀ w, BddAbove (range fun n => F n w) := fun w =>
    ⟨max w 0, by rintro _ ⟨n, rfl⟩; exact hFle n w⟩
  set P := fun w => ⨆ n, F n w with hP
  have hex : ∀ w, ∃ n, P w - δ ≤ F n w := fun w => by
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (show P w - δ < ⨆ n, F n w from sub_lt_self _ hδ)
    exact ⟨n, hn.le⟩
  have hPm : Measurable P := Measurable.iSup hFm
  classical
  have hset : ∀ n, MeasurableSet {w | P w - δ ≤ F n w} := fun n =>
    measurableSet_le (hPm.sub measurable_const) (hFm n)
  set N := fun w => Nat.find (hex w) with hN
  have hNm : Measurable N := measurable_find hex hset
  set d := fun w => e (N w) w with hd
  have hdm : Measurable d := by
    have : Measurable fun p : ℕ × ℝ => e p.1 p.2 :=
      measurable_from_prod_countable_right hem
    exact this.comp (hNm.prodMk measurable_id)
  refine ⟨d, hdm, fun w hw => hemem _ w hw, ?_⟩
  have hdF : ∀ w, P w - δ ≤ (w - d w) * G (d w) := fun w => Nat.find_spec (hex w)
  have hP0 : ∀ w, 0 ≤ P w := by
    intro w
    refine le_trans ?_ (le_ciSup (hbdd w) 0)
    rcases le_or_gt 0 w with hw | hw
    · exact mul_nonneg (sub_nonneg.2 (hemem 0 w hw).2) (hG0 _)
    · rw [hFneg 0 w hw]
  have hPle : ∀ w, P w ≤ max w 0 := fun w => ciSup_le fun n => hFle n w
  have hPi : Integrable P η := by
    refine Integrable.mono' (hint.pos_part) hPm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hP0 w)]
    exact hPle w
  have hdi : Integrable (fun w => (w - d w) * G (d w)) η := by
    refine Integrable.mono' hint ((measurable_id.sub hdm).mul
      (hGm.comp hdm)).aestronglyMeasurable ?_
    filter_upwards [h0] with w hw
    have h := hemem (N w) w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.2 h.2) (hG0 _))]
    exact (mul_le_of_le_one_right (sub_nonneg.2 h.2) (hG1 _)).trans (sub_le_self _ h.1)
  have h1 : (∫ w, P w ∂η) - δ ≤ ∫ w, (w - d w) * G (d w) ∂η := by
    have := integral_mono (hPi.sub (integrable_const δ)) hdi hdF
    rw [integral_sub' hPi (integrable_const δ), integral_const] at this
    simpa using this
  refine le_trans (sub_le_sub_right ?_ δ) h1
  have h2 : ∫ w, P w ∂η = ∫ t in Ioo (0:ℝ) 1, P (xq η t) := by
    conv_lhs => rw [← map_xq h0]
    exact integral_map (measurable_xq h0).aemeasurable hPm.aestronglyMeasurable
  rw [h2]
  have hPx : IntegrableOn (fun t => P (xq η t)) (Ioo 0 1) := by
    have h := hPi
    rw [← map_xq h0] at h
    exact (integrable_map_measure hPm.aestronglyMeasurable (measurable_xq h0).aemeasurable).1 h
  refine integral_mono_of_nonneg ?_ hPx ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (sub_nonneg.2 (dq_le h0 hint hκ ht)) (hG0 _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hc0 : 0 ≤ dq η κ t := dq_nonneg h0 hκ ht.1.le
  have hcx := dq_le h0 hint hκ ht
  set c := dq η κ t with hc
  set w := xq η t with hw
  have hw0 : 0 ≤ w := xq_nonneg t
  show (w - c) * G c ≤ P w
  rcases hc0.eq_or_lt with h | h
  · rw [← h, hGz, mul_zero]; exact hP0 w
  have hseq : ∀ n : ℕ, ∃ a, a ∈ Ioo (max 0 (c - 1 / ((n:ℝ) + 1))) c ∧ a ∈ D := by
    intro n
    obtain ⟨a, haD, ha⟩ := hDd.exists_between
      (max_lt h (sub_lt_self c (Nat.one_div_pos_of_nat (α := ℝ) (n := n))))
    exact ⟨a, ha, haD⟩
  choose a ha haD using hseq
  have halim : Tendsto a atTop (𝓝 c) := by
    have h2 : Tendsto (fun n : ℕ => c - 1 / ((n:ℝ) + 1)) atTop (𝓝 c) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds
      (fun n => (le_max_right _ _).trans (ha n).1.le) fun n => (ha n).2.le
  have hGlim : Tendsto (fun n => G (a n)) atTop (𝓝 (G c)) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · have hU : (⋃ n : ℕ, Iio (c - 1 / ((n:ℝ) + 1))) = Iio c := by
        ext y
        simp only [mem_iUnion, mem_Iio]
        constructor
        · rintro ⟨n, hn⟩
          exact hn.trans (sub_lt_self c Nat.one_div_pos_of_nat)
        · intro hy
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
          exact ⟨n, by linarith⟩
      have hmono : Monotone fun n : ℕ => Iio (c - 1 / ((n:ℝ) + 1)) := fun m n hmn =>
        Iio_subset_Iio (sub_le_sub_left (Nat.one_div_le_one_div hmn) c)
      have ht := tendsto_measure_iUnion_atTop (μ := lam) hmono
      rw [hU] at ht
      have ht' := (ENNReal.tendsto_toReal (measure_ne_top lam _)).comp ht
      filter_upwards [ht'.eventually_const_lt hb] with n hn
      exact hn.trans_le (measureReal_mono
        (Iio_subset_Iio ((le_max_right _ _).trans (ha n).1.le)))
    · exact Eventually.of_forall fun n =>
        lt_of_le_of_lt (measureReal_mono (Iio_subset_Iio (ha n).2.le)) hb
  refine le_of_tendsto' ((halim.const_sub w).mul hGlim) fun n => ?_
  have han : 0 ≤ a n := (le_max_left _ _).trans (ha n).1.le
  have : a n ∈ range r := by rw [← hr]; exact mem_insert_of_mem _ (haD n)
  obtain ⟨k, hk⟩ := this
  have hek : e k w = a n := by
    simp only [he, hk]
    exact if_pos ⟨han, (ha n).2.le.trans hcx⟩
  refine le_trans (le_of_eq ?_) (le_ciSup (hbdd w) k)
  simp only [hF, hek]

end Lemma

end B65

namespace B65

/-! ## The equilibrium condition: the usual forms imply `obey` -/

section Forms

variable {N : ℕ} [NeZero N] {η : Measure ℝ} [IsProbabilityMeasure η]
  {σ : Measure ((Fin N → ℝ) × (Fin N → ℝ))}

lemma val_law (hv : σ.map Prod.fst = Measure.pi fun _ : Fin N => η) (i : Fin N) :
    σ.map (fun z => z.1 i) = η := by
  have : (fun z : (Fin N → ℝ) × (Fin N → ℝ) => z.1 i) = (fun v => v i) ∘ Prod.fst := rfl
  rw [this, ← Measure.map_map (measurable_pi_apply i) measurable_fst, hv]
  exact (measurePreserving_eval (fun _ : Fin N => η) i).map_eq

lemma val_nonneg (h0 : ∀ᵐ w ∂η, 0 ≤ w) (hv : σ.map Prod.fst = Measure.pi fun _ : Fin N => η)
    (i : Fin N) : ∀ᵐ z ∂σ, 0 ≤ z.1 i := by
  rw [← val_law hv i] at h0
  exact ae_of_ae_map ((measurable_pi_apply i).comp measurable_fst).aemeasurable h0

lemma val_int (hint : Integrable (fun w => w) η)
    (hv : σ.map Prod.fst = Measure.pi fun _ : Fin N => η) (i : Fin N) :
    Integrable (fun z => z.1 i) σ := by
  rw [← val_law hv i] at hint
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    ((measurable_pi_apply i).comp measurable_fst).aemeasurable).1 hint

lemma measurable_gain {i : Fin N} {d : (Fin N → ℝ) × (Fin N → ℝ) → ℝ} (hd : Measurable d) :
    Measurable fun z => gain i (d z) z := by
  refine Measurable.ite ?_ (((measurable_pi_apply i).comp measurable_fst).sub hd) measurable_const
  have : {z : (Fin N → ℝ) × (Fin N → ℝ) | ∀ j, j ≠ i → z.2 j < d z}
      = ⋂ j, ⋂ (_ : j ≠ i), {z | z.2 j < d z} := by ext z; simp
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) hd

lemma norm_gain {i : Fin N} {d : ℝ} {z : (Fin N → ℝ) × (Fin N → ℝ)} (hd : d ∈ Icc 0 (z.1 i)) :
    ‖gain i d z‖ ≤ z.1 i := by
  have h0 : 0 ≤ z.1 i := hd.1.trans hd.2
  unfold gain
  split
  · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hd.2)]
    exact sub_le_self _ hd.1
  · rwa [norm_zero]

lemma int_gain (h0 : ∀ᵐ w ∂η, 0 ≤ w) (hint : Integrable (fun w => w) η)
    (hv : σ.map Prod.fst = Measure.pi fun _ : Fin N => η) (i : Fin N) {d : ℝ → ℝ}
    (hd : Measurable d) (hdw : ∀ w, 0 ≤ w → d w ∈ Icc 0 w) :
    Integrable (fun z => gain i (d (z.1 i)) z) σ := by
  refine (val_int hint hv i).mono' (measurable_gain
    (hd.comp ((measurable_pi_apply i).comp measurable_fst))).aestronglyMeasurable ?_
  filter_upwards [val_nonneg h0 hv i] with z hz using norm_gain (hdw _ hz)

/-- The usual condition, with the true payoff of the deviation under the tie rule, implies the
`gain` condition of `IsEq`. -/
theorem obey_of_deviation (T : TieRule N) (h0 : ∀ᵐ w ∂η, 0 ≤ w)
    (hint : Integrable (fun w => w) η) [IsProbabilityMeasure σ]
    (hv : σ.map Prod.fst = Measure.pi fun _ : Fin N => η) (i : Fin N) {d : ℝ → ℝ}
    (hd : Measurable d) (hdw : ∀ w, 0 ≤ w → d w ∈ Icc 0 w) {c : ℝ}
    (h : ∫ z, pay T i z.1 (Function.update z.2 i (d (z.1 i))) ∂σ ≤ c) :
    ∫ z, gain i (d (z.1 i)) z ∂σ ≤ c := by
  refine le_trans ?_ h
  have hum : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
      Function.update z.2 i (d (z.1 i)) := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact hd.comp ((measurable_pi_apply j).comp measurable_fst)
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_snd
  have hpm : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
      pay T i z.1 (Function.update z.2 i (d (z.1 i))) := by
    refine ((T.meas i).comp hum).mul (((measurable_pi_apply i).comp measurable_fst).sub ?_)
    exact (measurable_pi_apply i).comp hum
  have hpi : Integrable (fun z => pay T i z.1 (Function.update z.2 i (d (z.1 i)))) σ := by
    refine (val_int hint hv i).mono' hpm.aestronglyMeasurable ?_
    filter_upwards [val_nonneg h0 hv i] with z hz
    have h2 := hdw _ hz
    rw [pay, Function.update_self, Real.norm_eq_abs, abs_mul, abs_of_nonneg (T.nonneg _ _),
      abs_of_nonneg (sub_nonneg.2 h2.2)]
    exact (mul_le_of_le_one_left (sub_nonneg.2 h2.2) (T.le_one _ _)).trans (sub_le_self _ h2.1)
  refine integral_mono_ae (int_gain h0 hint hv i hd hdw) hpi ?_
  filter_upwards [val_nonneg h0 hv i] with z hz
  have h2 := hdw _ hz
  show gain i (d (z.1 i)) z ≤ pay T i z.1 (Function.update z.2 i (d (z.1 i)))
  rw [pay, Function.update_self]
  unfold gain
  split
  · rename_i hw
    rw [T.strict _ i fun j hj => by
      rw [Function.update_of_ne hj, Function.update_self]; exact hw j hj, one_mul]
  · exact mul_nonneg (T.nonneg _ _) (sub_nonneg.2 h2.2)

/-- The condition value by value, `E[u_i | v_i] ≥ E[(v_i - d) 1{other bids < d} | v_i]` for
every bid `d ≥ 0` (written with integrals over all sets of own values), implies the condition for
measurable deviations. -/
theorem obey_of_value_by_value (T : TieRule N) (h0 : ∀ᵐ w ∂η, 0 ≤ w)
    (hint : Integrable (fun w => w) η)
    (hv : σ.map Prod.fst = Measure.pi fun _ : Fin N => η) (i : Fin N)
    (hpay : Integrable (fun z => pay T i z.1 z.2) σ)
    (h : ∀ c, 0 ≤ c → ∀ A : Set ℝ, MeasurableSet A →
      ∫ z in (fun z => z.1 i) ⁻¹' A, gain i c z ∂σ
        ≤ ∫ z in (fun z => z.1 i) ⁻¹' A, pay T i z.1 z.2 ∂σ)
    {d : ℝ → ℝ} (hd : Measurable d) (hdw : ∀ w, 0 ≤ w → d w ∈ Icc 0 w) :
    ∫ z, gain i (d (z.1 i)) z ∂σ ≤ ∫ z, pay T i z.1 z.2 ∂σ := by
  set dn : ℕ → ℝ → ℝ := fun n w => max 0 (((⌈(2:ℝ) ^ n * d w⌉ : ℝ) - 1) / 2 ^ n) with hdn
  have hdnm : ∀ n, Measurable (dn n) := fun n =>
    measurable_const.max ((((measurable_of_countable fun k : ℤ => (k:ℝ)).comp
      (Int.measurable_ceil.comp (measurable_const.mul hd))).sub measurable_const).div_const _)
  have hp : ∀ n : ℕ, (0:ℝ) < 2 ^ n := fun n => by positivity
  have hle : ∀ n w, 0 ≤ d w → dn n w ≤ d w := by
    intro n w hw
    refine max_le hw ?_
    rw [div_le_iff₀ (hp n)]
    have := Int.ceil_lt_add_one ((2:ℝ) ^ n * d w)
    linarith [mul_comm (d w) ((2:ℝ) ^ n)]
  have hdnw : ∀ n w, 0 ≤ w → dn n w ∈ Icc 0 w := fun n w hw =>
    ⟨le_max_left _ _, (hle n w (hdw w hw).1).trans (hdw w hw).2⟩
  have hz0 := val_nonneg h0 hv i
  have hstep : ∀ n, ∫ z, gain i (dn n (z.1 i)) z ∂σ ≤ ∫ z, pay T i z.1 z.2 ∂σ := by
    intro n
    set A : ℤ → Set ℝ := fun k => {w | ⌈(2:ℝ) ^ n * d w⌉ = k} with hA
    have hAm : ∀ k, MeasurableSet (A k) := fun k =>
      (Int.measurable_ceil.comp (measurable_const.mul hd)) (measurableSet_singleton k)
    set B : ℤ → Set ((Fin N → ℝ) × (Fin N → ℝ)) := fun k => (fun z => z.1 i) ⁻¹' A k with hB
    have hBm : ∀ k, MeasurableSet (B k) := fun k =>
      ((measurable_pi_apply i).comp measurable_fst) (hAm k)
    have hBd : Pairwise (Function.onFun Disjoint B) := fun a b hab =>
      Set.disjoint_left.2 fun z ha hb => hab (ha.symm.trans hb)
    have hBU : (⋃ k, B k) = univ := eq_univ_of_forall fun z => mem_iUnion.2 ⟨_, rfl⟩
    have hf := int_gain h0 hint hv i (hdnm n) (hdnw n)
    have s1 := hasSum_integral_iUnion (μ := σ) hBm hBd (hf.integrableOn (s := ⋃ k, B k))
    have s2 := hasSum_integral_iUnion (μ := σ) hBm hBd (hpay.integrableOn (s := ⋃ k, B k))
    rw [hBU, setIntegral_univ] at s1 s2
    refine hasSum_le (fun k => ?_) s1 s2
    have e : ∫ z in B k, gain i (dn n (z.1 i)) z ∂σ
        = ∫ z in B k, gain i (max 0 (((k:ℝ) - 1) / 2 ^ n)) z ∂σ := by
      refine setIntegral_congr_fun (hBm k) fun z hz => ?_
      have : ⌈(2:ℝ) ^ n * d (z.1 i)⌉ = k := hz
      simp only [hdn, this]
    rw [e]
    exact h _ (le_max_left _ _) (A k) (hAm k)
  refine le_of_tendsto' (f := fun n => ∫ z, gain i (dn n (z.1 i)) z ∂σ) (x := atTop) ?_ hstep
  refine tendsto_integral_of_dominated_convergence (fun z => z.1 i) (fun n => ?_)
    (val_int hint hv i) (fun n => ?_) ?_
  · exact (measurable_gain
      ((hdnm n).comp ((measurable_pi_apply i).comp measurable_fst))).aestronglyMeasurable
  · filter_upwards [hz0] with z hz using norm_gain (hdnw n _ hz)
  · filter_upwards [hz0] with z hz
    set w := z.1 i with hw
    have hd0 := (hdw w hz).1
    rcases hd0.eq_or_lt with h1 | h1
    · have : ∀ n, dn n w = d w := fun n =>
        le_antisymm (hle n w hd0) (h1 ▸ le_max_left _ _)
      simp only [this]
      exact tendsto_const_nhds
    have hlt : ∀ n, dn n w < d w := by
      intro n
      refine max_lt h1 ?_
      rw [div_lt_iff₀ (hp n)]
      have := Int.ceil_lt_add_one ((2:ℝ) ^ n * d w)
      linarith [mul_comm (d w) ((2:ℝ) ^ n)]
    have hlim : Tendsto (fun n => dn n w) atTop (𝓝 (d w)) := by
      have h2 : Tendsto (fun n : ℕ => d w - (1/2:ℝ) ^ n) atTop (𝓝 (d w)) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
          (by norm_num) (by norm_num)).const_sub (d w)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun n => ?_)
        fun n => (hlt n).le
      refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ (hp n), sub_mul, ← mul_pow]
      have := Int.le_ceil ((2:ℝ) ^ n * d w)
      norm_num
      linarith
    by_cases hc : ∀ j, j ≠ i → z.2 j < d w
    · have hev : ∀ᶠ n in atTop, ∀ j, j ≠ i → z.2 j < dn n w := by
        refine eventually_all.2 fun j => ?_
        by_cases hj : j = i
        · exact Eventually.of_forall fun n h => absurd hj h
        filter_upwards [hlim.eventually_const_lt (hc j hj)] with n hn using fun _ => hn
      have e : gain i (d w) z = w - d w := if_pos hc
      rw [e]
      refine (hlim.const_sub w).congr' ?_
      filter_upwards [hev] with n hn
      exact (if_pos hn).symm
    · have e : ∀ n, gain i (dn n w) z = 0 := fun n =>
        if_neg fun h => hc fun j hj => (h j hj).trans (hlt n)
      have e' : gain i (d w) z = 0 := if_neg hc
      simp only [e, e']
      exact tendsto_const_nhds

end Forms

/-! ## The theorem -/

section Main

variable {N : ℕ} [NeZero N] {η : Measure ℝ} [IsProbabilityMeasure η]
  {σ : Measure ((Fin N → ℝ) × (Fin N → ℝ))} {T : TieRule N} {ε : ℝ}

/-- The summed deviation inequality, for every `κ > 0`. -/
theorem key_inequality (hN : 2 ≤ N) (h0 : ∀ᵐ w ∂η, 0 ≤ w) (hint : Integrable (fun w => w) η)
    (h : IsEq T η σ ε) {κ : ℝ} (hκ : 0 < κ) :
    (N:ℝ) * (∫ t in Ioo (0:ℝ) 1, xq η t * Real.exp (-(1 - t) / κ))
      - (∫ v, top v ∂Measure.pi (fun _ : Fin N => η)) - N * ε
      ≤ (N * κ - 1) * revenue σ := by
  haveI := h.prob
  set X := ∫ t in Ioo (0:ℝ) 1, xq η t * Real.exp (-(1 - t) / κ) with hX
  have hv0 : ∀ᵐ z ∂σ, ∀ i, 0 ≤ z.1 i := ae_all_iff.2 fun i => val_nonneg h0 h.values i
  have htv : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => top z.1) σ := by
    have hsum : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => ∑ j, z.1 j) σ :=
      integrable_finsetSum _ fun i _ => val_int hint h.values i
    refine hsum.mono' (measurable_top.comp measurable_fst).aestronglyMeasurable ?_
    filter_upwards [hv0] with z hz
    obtain ⟨i, hi⟩ := exists_top z.1
    show ‖top z.1‖ ≤ ∑ j, z.1 j
    rw [← hi, Real.norm_eq_abs, abs_of_nonneg (hz i)]
    exact Finset.single_le_sum (f := z.1) (fun j _ => hz j) (Finset.mem_univ i)
  have hpm : ∀ i, Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => pay T i z.1 z.2 := fun i =>
    ((T.meas i).comp measurable_snd).mul (((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply i).comp measurable_snd))
  have hpi : ∀ i, Integrable (fun z => pay T i z.1 z.2) σ := by
    intro i
    refine ((val_int hint h.values i).add h.int_rev).mono' (hpm i).aestronglyMeasurable ?_
    filter_upwards [hv0, h.bids] with z a b
    rw [pay, Real.norm_eq_abs, abs_mul, abs_of_nonneg (T.nonneg _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (T.le_one _ _)).trans ?_
    have c := le_top z.2 i
    exact abs_le.2 ⟨by show -(z.1 i + top z.2) ≤ _; linarith [a i, b i],
      by show _ ≤ z.1 i + top z.2; linarith [a i, b i]⟩
  have each : ∀ i, X - κ * revenue σ ≤ (∫ z, pay T i z.1 z.2 ∂σ) + ε := by
    intro i
    set M := fun z : (Fin N → ℝ) × (Fin N → ℝ) => others hN i z.2 with hM
    have hMm : Measurable M := (measurable_others hN i).comp measurable_snd
    have hM0 : ∀ᵐ z ∂σ, 0 ≤ M z := by
      filter_upwards [h.bids] with z b using others_nonneg hN i b
    have hMi : Integrable M σ := by
      refine h.int_rev.mono' hMm.aestronglyMeasurable ?_
      filter_upwards [hM0] with z a
      rw [Real.norm_eq_abs, abs_of_nonneg a]; exact others_le_top hN i z.2
    set lam := σ.map M with hlam
    haveI : IsProbabilityMeasure lam :=
      ⟨by rw [hlam, Measure.map_apply hMm MeasurableSet.univ]; simp⟩
    have hl : ∀ᵐ m ∂lam, 0 ≤ m := (ae_map_iff hMm.aemeasurable measurableSet_Ici).2 hM0
    have hli : Integrable (fun m => m) lam :=
      (integrable_map_measure measurable_id.aestronglyMeasurable hMm.aemeasurable).2 hMi
    have hEM : ∫ m, m ∂lam ≤ revenue σ := by
      rw [hlam, integral_map (μ := σ) hMm.aemeasurable (f := fun x : ℝ => x)
        measurable_id.aestronglyMeasurable]
      exact integral_mono hMi h.int_rev fun z => others_le_top hN i z.2
    -- the own value is independent of the highest other bid
    have hind : IndepFun (fun z => z.1 i) M σ := by
      set g : ({j : Fin N // j ≠ i} → ℝ) → ℝ := fun f =>
        others hN i fun j => if hj : j = i then 0 else f ⟨j, hj⟩ with hg
      have hgm : Measurable g := by
        refine (measurable_others hN i).comp (measurable_pi_iff.2 fun j => ?_)
        by_cases hj : j = i
        · simp only [dif_pos hj]; exact measurable_const
        · simp only [dif_neg hj]; exact measurable_pi_apply _
      have e : M = g ∘ fun z (j : {j : Fin N // j ≠ i}) => z.2 j := by
        funext z
        refine Finset.sup'_congr _ rfl fun j hj => ?_
        have : j ≠ i := (Finset.mem_erase.1 hj).1
        simp only [dif_neg this]
      rw [e]
      exact (h.indep i).comp measurable_id hgm
    have hxm : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => z.1 i :=
      (measurable_pi_apply i).comp measurable_fst
    have hjoint : σ.map (fun z => (z.1 i, M z)) = η.prod lam := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hxm.aemeasurable hMm.aemeasurable).1 hind,
        val_law h.values i]
    have key : ∫ t in Ioo (0:ℝ) 1, (xq η t - dq η κ t) * lam.real (Iio (dq η κ t))
        ≤ (∫ z, pay T i z.1 z.2 ∂σ) + ε := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨d, hdm, hdw, hdev⟩ := dev_value h0 hint hκ hl hδ
      have hob := h.obey i d hdm hdw
      set H : ℝ × ℝ → ℝ := fun p => if p.2 < d p.1 then p.1 - d p.1 else 0 with hH
      have hHm : Measurable H :=
        Measurable.ite (measurableSet_lt measurable_snd (hdm.comp measurable_fst))
          (measurable_fst.sub (hdm.comp measurable_fst)) measurable_const
      have hHi : Integrable H (η.prod lam) := by
        refine (hint.comp_fst lam).mono' hHm.aestronglyMeasurable ?_
        have : ∀ᵐ p ∂η.prod lam, 0 ≤ p.1 := Measure.quasiMeasurePreserving_fst.ae h0
        filter_upwards [this] with p hp
        have h2 := hdw _ hp
        simp only [hH]
        split
        · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h2.2)]; exact sub_le_self _ h2.1
        · rwa [norm_zero]
      have e1 : ∫ z, gain i (d (z.1 i)) z ∂σ = ∫ w, (w - d w) * lam.real (Iio (d w)) ∂η := by
        have a : ∫ z, gain i (d (z.1 i)) z ∂σ = ∫ z, H (z.1 i, M z) ∂σ := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          have : (∀ j, j ≠ i → z.2 j < d (z.1 i)) ↔ M z < d (z.1 i) :=
            (others_lt_iff hN i z.2 _).symm
          simp only [gain, hH, this]
        rw [a, ← integral_map (μ := σ) (hxm.prodMk hMm).aemeasurable
          hHm.aestronglyMeasurable, hjoint, integral_prod H hHi]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        have : (fun m => H (w, m)) = (Iio (d w)).indicator fun _ => w - d w := by
          funext m
          simp only [hH, indicator_apply, mem_Iio]
        show ∫ m, H (w, m) ∂lam = _
        rw [this, integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_comm]
      rw [e1] at hob
      linarith
    have low := dev_lower h0 hint hκ hl hli
    rw [← hX] at low
    have := mul_le_mul_of_nonneg_left hEM hκ.le
    linarith
  have htot : ∑ i, ∫ z, pay T i z.1 z.2 ∂σ
      ≤ (∫ v, top v ∂Measure.pi (fun _ : Fin N => η)) - revenue σ := by
    have e : ∫ v, top v ∂Measure.pi (fun _ : Fin N => η) = ∫ z, top z.1 ∂σ := by
      rw [← h.values]
      exact integral_map measurable_fst.aemeasurable measurable_top.aestronglyMeasurable
    rw [e, revenue, ← integral_finsetSum _ fun i _ => hpi i, ← integral_sub htv h.int_rev]
    refine integral_mono (integrable_finsetSum _ fun i _ => hpi i) (htv.sub h.int_rev) fun z => ?_
    show ∑ i, pay T i z.1 z.2 ≤ top z.1 - top z.2
    have e1 : ∀ i, pay T i z.1 z.2 = T.sh z.2 i * z.1 i - T.sh z.2 i * top z.2 := by
      intro i
      rcases (le_top z.2 i).lt_or_eq with h1 | h1
      · simp [pay, T.highest _ _ h1]
      · rw [pay, h1, mul_sub]
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_sub_distrib, ← Finset.sum_mul,
      T.sum_one, one_mul]
    refine sub_le_sub_right ?_ _
    calc ∑ i, T.sh z.2 i * z.1 i ≤ ∑ i, T.sh z.2 i * top z.1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_top _ _) (T.nonneg _ _)
      _ = top z.1 := by rw [← Finset.sum_mul, T.sum_one, one_mul]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  rw [Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linear_combination hs + htot

/-! ## Expected highest and second highest value -/

/-- Expected value of a statistic with distribution function `∫_0^{F z} g`. -/
lemma expect_eq (h0 : ∀ᵐ w ∂η, 0 ≤ w) (hint : Integrable (fun w => w) η)
    {Y : (Fin N → ℝ) → ℝ} (hY : Integrable Y (Measure.pi fun _ : Fin N => η))
    (hY0 : 0 ≤ᵐ[Measure.pi fun _ : Fin N => η] Y) (hYm : Measurable Y)
    {g : ℝ → ℝ} (hg : Continuous g) (hg1 : ∫ r in (0:ℝ)..1, g r = 1)
    (hcdf : ∀ z, 0 < z → (Measure.pi fun _ : Fin N => η).real {v | Y v ≤ z}
      = ∫ r in (0:ℝ)..(cdf η z), g r) :
    ∫ v, Y v ∂(Measure.pi fun _ : Fin N => η) = ∫ t in Ioo (0:ℝ) 1, xq η t * g t := by
  rw [(layer h0 hint hg).2, hY.integral_eq_integral_meas_lt hY0]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have e : {v | z < Y v} = {v | Y v ≤ z}ᶜ := by ext v; simp
  show (Measure.pi fun _ : Fin N => η).real {v | z < Y v} = ∫ r in Ioo (cdf η z) 1, g r
  rw [e, probReal_compl_eq_one_sub (measurableSet_le hYm measurable_const), hcdf z hz,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (cdf_le_one _ _)]
  have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 (cdf η z)) (hg.intervalIntegrable (cdf η z) 1)
  rw [hg1] at this
  linarith

lemma pi_box (z : ℝ) (i : Fin N) :
    (Measure.pi fun _ : Fin N => η).real (univ.pi fun j => if j = i then Ioi z else Iic z)
      = (1 - cdf η z) * cdf η z ^ (N - 1) := by
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos rfl]
  congr 1
  · rw [← measureReal_def, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  · rw [Finset.prod_congr rfl (g := fun _ => cdf η z) fun j hj => ?_, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [if_neg (Finset.mem_erase.1 hj).1, cdf_eq_real, measureReal_def]

lemma pi_all (z : ℝ) :
    (Measure.pi fun _ : Fin N => η).real (univ.pi fun _ => Iic z) = cdf η z ^ N := by
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, cdf_eq_real, measureReal_def]

lemma int_coord (hint : Integrable (fun w => w) η) (i : Fin N) :
    Integrable (fun v : Fin N → ℝ => v i) (Measure.pi fun _ : Fin N => η) := by
  have h := measurePreserving_eval (fun _ : Fin N => η) i
  exact (h.integrable_comp measurable_id.aestronglyMeasurable).2 hint

lemma ae_coord (h0 : ∀ᵐ w ∂η, 0 ≤ w) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin N => η), ∀ i, 0 ≤ v i := by
  refine ae_all_iff.2 fun i => ?_
  have h := measurePreserving_eval (fun _ : Fin N => η) i
  rw [← h.map_eq] at h0
  exact ae_of_ae_map h.measurable.aemeasurable h0

/-- `E max v = ∫ x(r) N r^{N-1} dr`. -/
lemma expect_top (h0 : ∀ᵐ w ∂η, 0 ≤ w) (hint : Integrable (fun w => w) η) :
    ∫ v, top v ∂(Measure.pi fun _ : Fin N => η)
      = ∫ t in Ioo (0:ℝ) 1, xq η t * ((N:ℝ) * t ^ (N - 1)) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hnn : ∀ᵐ v ∂Measure.pi (fun _ : Fin N => η), 0 ≤ top v ∧ top v ≤ ∑ i, v i := by
    filter_upwards [ae_coord h0] with v hv
    obtain ⟨i, hi⟩ := exists_top v
    rw [← hi]
    exact ⟨hv i, Finset.single_le_sum (f := v) (fun j _ => hv j) (Finset.mem_univ i)⟩
  have hint' : ∀ a : ℝ, ∫ r in (0:ℝ)..a, (N:ℝ) * r ^ (N - 1) = a ^ N := by
    intro a
    rw [intervalIntegral.integral_const_mul, integral_pow,
      show N - 1 + 1 = N by omega, zero_pow hN0, sub_zero, Nat.cast_sub (by omega : 1 ≤ N),
      Nat.cast_one, sub_add_cancel, mul_div_cancel₀]
    exact Nat.cast_ne_zero.2 hN0
  refine expect_eq h0 hint ?_ ?_ measurable_top (by fun_prop) (by rw [hint', one_pow]) fun z hz => ?_
  · have hsum : Integrable (fun v : Fin N → ℝ => ∑ j, v j) (Measure.pi fun _ : Fin N => η) :=
      integrable_finsetSum _ fun i _ => int_coord hint i
    refine hsum.mono' measurable_top.aestronglyMeasurable ?_
    filter_upwards [hnn] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg hv.1]; exact hv.2
  · filter_upwards [hnn] with v hv using hv.1
  · have e : {v : Fin N → ℝ | top v ≤ z} = univ.pi fun _ => Iic z := by
      ext v
      simp only [mem_setOf_eq, mem_univ_pi, mem_Iic]
      exact ⟨fun h i => (le_top v i).trans h, top_le⟩
    rw [e, pi_all, hint']

/-- Density of the quantile of the second highest value. -/
def wsec (N : ℕ) (r : ℝ) : ℝ := (N:ℝ) * ((N:ℝ) - 1) * r ^ (N - 2) * (1 - r)

lemma wsec_int (hN : 2 ≤ N) (a : ℝ) :
    ∫ r in (0:ℝ)..a, wsec N r = (N:ℝ) * a ^ (N - 1) - ((N:ℝ) - 1) * a ^ N := by
  have h : ∀ r, HasDerivAt (fun r : ℝ => (N:ℝ) * r ^ (N - 1) - ((N:ℝ) - 1) * r ^ N)
      (wsec N r) r := by
    intro r
    have h1 := ((hasDerivAt_pow (N - 1) r).const_mul (N:ℝ)).sub
      ((hasDerivAt_pow N r).const_mul ((N:ℝ) - 1))
    refine h1.congr_deriv ?_
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    simp only [wsec, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
      show m + 1 - 1 = m by omega]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r)
    ((by unfold wsec; fun_prop : Continuous (wsec N)).intervalIntegrable _ _)]
  simp [zero_pow (show N - 1 ≠ 0 by omega), zero_pow (show N ≠ 0 by omega)]

/-- `E (second highest v) = ∫ x(r) N (N-1) r^{N-2} (1-r) dr`. -/
lemma expect_second (hN : 2 ≤ N) (h0 : ∀ᵐ w ∂η, 0 ≤ w) (hint : Integrable (fun w => w) η) :
    ∫ v, second hN v ∂(Measure.pi fun _ : Fin N => η)
      = ∫ t in Ioo (0:ℝ) 1, xq η t * wsec N t := by
  set π := Measure.pi fun _ : Fin N => η with hπ
  have hsm : Measurable (second hN) := by
    refine measurable_of_Iic fun c => ?_
    have : second hN ⁻¹' Iic c = ⋃ i : Fin N, others hN i ⁻¹' Iic c := by
      ext v
      simp only [mem_preimage, mem_Iic, mem_iUnion, second, Finset.inf'_le_iff,
        Finset.mem_univ, true_and]
    rw [this]
    exact MeasurableSet.iUnion fun i => measurable_others hN i measurableSet_Iic
  have hnn : ∀ᵐ v ∂π, 0 ≤ second hN v ∧ second hN v ≤ ∑ i, v i := by
    filter_upwards [ae_coord h0] with v hv
    refine ⟨Finset.le_inf' _ _ fun i _ => others_nonneg hN i hv, ?_⟩
    have i0 : Fin N := 0
    refine (Finset.inf'_le _ (Finset.mem_univ i0)).trans ?_
    refine (others_le_top hN i0 v).trans (top_le fun j => ?_)
    exact Finset.single_le_sum (f := v) (fun j _ => hv j) (Finset.mem_univ j)
  refine expect_eq h0 hint ?_ ?_ hsm (by unfold wsec; fun_prop) ?_ fun z hz => ?_
  · have hsum : Integrable (fun v : Fin N → ℝ => ∑ j, v j) π :=
      integrable_finsetSum _ fun i _ => int_coord hint i
    refine hsum.mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hnn] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg hv.1]; exact hv.2
  · filter_upwards [hnn] with v hv using hv.1
  · rw [wsec_int hN, one_pow, one_pow]; ring
  · rw [wsec_int hN]
    set C : Set (Fin N → ℝ) := univ.pi fun _ => Iic z with hC
    set E : Fin N → Set (Fin N → ℝ) := fun i => univ.pi fun j => if j = i then Ioi z else Iic z
      with hE
    have hEm : ∀ i, MeasurableSet (E i) := fun i => MeasurableSet.univ_pi fun j => by
      split <;> measurability
    have hmemE : ∀ (i : Fin N) (v : Fin N → ℝ), v ∈ E i ↔ z < v i ∧ ∀ j, j ≠ i → v j ≤ z := by
      intro i v
      simp only [hE, mem_univ_pi]
      constructor
      · intro h
        refine ⟨by simpa using h i, fun j hj => ?_⟩
        simpa [hj] using h j
      · rintro ⟨a, b⟩ j
        by_cases hj : j = i
        · subst hj; simpa using a
        · simpa [hj] using b j hj
    have e : {v : Fin N → ℝ | second hN v ≤ z} = C ∪ ⋃ i, E i := by
      ext v
      have h1 : second hN v ≤ z ↔ ∃ i, ∀ j, j ≠ i → v j ≤ z := by
        simp only [second, Finset.inf'_le_iff, Finset.mem_univ, true_and, others_le_iff]
      rw [mem_setOf_eq, h1, mem_union, mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hv : v i ≤ z
        · refine Or.inl fun j _ => ?_
          by_cases hj : j = i
          · rw [hj]; exact hv
          · exact hi j hj
        · exact Or.inr ⟨i, (hmemE i v).2 ⟨not_le.1 hv, hi⟩⟩
      · rintro (h | ⟨i, h⟩)
        · exact ⟨0, fun j _ => h j (mem_univ _)⟩
        · exact ⟨i, ((hmemE i v).1 h).2⟩
    have hdis : Disjoint C (⋃ i, E i) := by
      refine Set.disjoint_left.2 fun v hv hu => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      exact absurd ((hmemE i v).1 hi).1 (not_lt.2 (hv i (mem_univ _)))
    have hpd : Pairwise (Function.onFun Disjoint E) := by
      intro a b hab
      refine Set.disjoint_left.2 fun v ha hb => ?_
      exact absurd ((hmemE a v).1 ha).1 (not_lt.2 (((hmemE b v).1 hb).2 a hab))
    rw [e, measureReal_union hdis (MeasurableSet.iUnion hEm), measureReal_iUnion_fintype hpd hEm,
      hC, pi_all, Finset.sum_congr rfl fun i _ => pi_box z i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [show N - 1 = m by omega, show cdf η z ^ N = cdf η z ^ m * cdf η z by rw [hm, pow_succ]]
    ring

/-! ## The revenue share -/

/-- The only inequality of the proof, pointwise in the quantile. -/
lemma bracket (hN : 2 ≤ N) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    (N:ℝ) * r ^ (N - 1) + wsec N r / (Real.sqrt N + 1)
      ≤ N * Real.exp (-(1 - r) / (1 / ((N:ℝ) - Real.sqrt N))) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  set q := Real.sqrt ((m + 2 : ℕ) : ℝ) with hq
  have hq2 : ((m + 2 : ℕ) : ℝ) = q ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ m + 2))
  set s := 1 - r with hs
  have hs1 : s ≤ 1 := by linarith [hr.1]
  have hs0 : 0 ≤ s := by linarith [hr.2]
  have hpos : 0 ≤ 1 + (q - 2) * s := by nlinarith
  have h1 : r ^ m ≤ Real.exp (-s * m) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hr.1 (by have := Real.add_one_le_exp (-s); linarith) m
  have h2 : 1 + (q - 2) * s ≤ Real.exp ((q - 2) * s) := by
    have := Real.add_one_le_exp ((q - 2) * s); linarith
  have h3 : r ^ m * (1 + (q - 2) * s) ≤ Real.exp (-s / (1 / (((m + 2 : ℕ) : ℝ) - q))) := by
    refine (mul_le_mul h1 h2 hpos (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    rw [div_div_eq_mul_div, div_one]
    push_cast
    ring
  have hm : (m:ℝ) = q ^ 2 - 2 := by push_cast at hq2; linarith
  have e : ((m + 2 : ℕ) : ℝ) * r ^ (m + 2 - 1) + wsec (m + 2) r / (q + 1)
      = ((m + 2 : ℕ) : ℝ) * (r ^ m * (1 + (q - 2) * s)) := by
    have hr' : r = 1 - s := by rw [hs]; ring
    have h4 : ((m + 2 : ℕ) : ℝ) - 1 = (q - 1) * (q + 1) := by rw [hq2]; ring
    unfold wsec
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, h4, ← hs, pow_succ]
    have hq0 : q + 1 ≠ 0 := by positivity
    field_simp
    rw [hr']
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

/-- **With regret at most `ε`.** -/
theorem revenue_share_regret (hN : 2 ≤ N) (h0 : ∀ᵐ w ∂η, 0 ≤ w)
    (hint : Integrable (fun w => w) η) (h : IsEq T η σ ε) :
    (Real.sqrt N - 1) / (Real.sqrt N + 1)
        * (∫ v, second hN v ∂Measure.pi (fun _ : Fin N => η))
      - N * (Real.sqrt N - 1) * ε ≤ revenue σ := by
  set q := Real.sqrt N with hq
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hq2 : (N:ℝ) = q ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hq1 : 1 < q := (Real.lt_sqrt zero_le_one).2 (by linarith)
  have hNq : 0 < (N:ℝ) - q := by nlinarith
  set κ := 1 / ((N:ℝ) - q) with hκd
  have hκ : 0 < κ := one_div_pos.2 hNq
  have key := key_inequality hN h0 hint h hκ
  have hNκ : (N:ℝ) * κ - 1 = 1 / (q - 1) := by
    have a : q - 1 ≠ 0 := by linarith
    have b : (N:ℝ) - q ≠ 0 := hNq.ne'
    rw [hκd]
    field_simp
    rw [hq2]; ring
  set S := ∫ v, second hN v ∂Measure.pi (fun _ : Fin N => η) with hS
  set Y := ∫ v, top v ∂Measure.pi (fun _ : Fin N => η) with hY
  set X := ∫ t in Ioo (0:ℝ) 1, xq η t * Real.exp (-(1 - t) / κ) with hX
  have hxi := int_xq h0 hint
  have hmul : ∀ g : ℝ → ℝ, Continuous g →
      Integrable (fun t => xq η t * g t) (volume.restrict (Ioo (0:ℝ) 1)) := by
    intro g hg
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg.continuousOn
    refine Integrable.mul_bdd (c := C) hxi hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      using hC t ⟨ht.1.le, ht.2.le⟩
  have hXY : Y + S / (q + 1) ≤ N * X := by
    have i1 := hmul (fun t => (N:ℝ) * t ^ (N - 1)) (by fun_prop)
    have i2 := hmul (wsec N) (by unfold wsec; fun_prop)
    have i3 := hmul (fun t => Real.exp (-(1 - t) / κ)) (by fun_prop)
    have i4 : Integrable (fun t => xq η t * ((N:ℝ) * t ^ (N - 1)) + xq η t * wsec N t / (q + 1))
        (volume.restrict (Ioo (0:ℝ) 1)) := i1.add (i2.div_const _)
    rw [hY, hS, expect_top h0 hint, expect_second hN h0 hint, hX, ← integral_div,
      ← integral_add i1 (i2.div_const _), ← integral_const_mul]
    refine integral_mono_ae i4 (i3.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hb := bracket hN (r := t) ⟨ht.1.le, ht.2.le⟩
    rw [← hq, ← hκd] at hb
    have := mul_le_mul_of_nonneg_left hb (xq_nonneg (η := η) t)
    show _ ≤ (N:ℝ) * (xq η t * Real.exp (-(1 - t) / κ))
    linear_combination this
  rw [hNκ] at key
  have h1 : S / (q + 1) - N * ε ≤ 1 / (q - 1) * revenue σ := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ q - 1)
  have a : q - 1 ≠ 0 := by linarith
  rw [← mul_assoc, mul_one_div_cancel a, one_mul] at h2
  refine le_trans (le_of_eq ?_) h2
  ring

/-- **The theorem.** The expected highest bid is at least `(√N - 1)/(√N + 1)` times the expected
second highest value. -/
theorem revenue_share (hN : 2 ≤ N) (h0 : ∀ᵐ w ∂η, 0 ≤ w)
    (hint : Integrable (fun w => w) η) (h : IsEq T η σ 0) :
    (Real.sqrt N - 1) / (Real.sqrt N + 1)
        * (∫ v, second hN v ∂Measure.pi (fun _ : Fin N => η)) ≤ revenue σ := by
  have := revenue_share_regret hN h0 hint h
  simpa using this

/-- **Common known value 1**, `κ = 1/(N-1)`. -/
theorem common_value_revenue (hN : 2 ≤ N) (h : IsEq T (Measure.dirac 1) σ ε) :
    1 - N * Real.exp (1 - N) - N * (N - 1) * ε ≤ revenue σ := by
  have h0 : ∀ᵐ w ∂Measure.dirac (1:ℝ), 0 ≤ w := by
    rw [ae_dirac_eq]; exact (zero_le_one : (0:ℝ) ≤ 1)
  have hint : Integrable (fun w => w) (Measure.dirac (1:ℝ)) := by
    refine (integrable_const (1:ℝ)).congr ?_
    rw [Filter.EventuallyEq, ae_dirac_eq]; rfl
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0:ℝ) < N - 1 := by linarith
  set κ := 1 / ((N:ℝ) - 1) with hκd
  have hκ : 0 < κ := one_div_pos.2 hN1
  have key := key_inequality hN h0 hint h hκ
  have hx : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), xq (Measure.dirac (1:ℝ)) t = 1 := by
    have : ∀ᵐ w ∂(volume.restrict (Ioo (0:ℝ) 1)).map (xq (Measure.dirac (1:ℝ))), w = 1 := by
      rw [map_xq h0, ae_dirac_eq]; rfl
    exact ae_of_ae_map (measurable_xq h0).aemeasurable this
  have hY : ∫ v, top v ∂Measure.pi (fun _ : Fin N => Measure.dirac (1:ℝ)) = 1 := by
    have h1 : ∀ᵐ v ∂Measure.pi (fun _ : Fin N => Measure.dirac (1:ℝ)), top v = 1 := by
      have : ∀ᵐ v ∂Measure.pi (fun _ : Fin N => Measure.dirac (1:ℝ)), ∀ i, v i = 1 := by
        refine ae_all_iff.2 fun i => ?_
        have m := measurePreserving_eval (fun _ : Fin N => Measure.dirac (1:ℝ)) i
        have : ∀ᵐ w ∂Measure.dirac (1:ℝ), w = 1 := by rw [ae_dirac_eq]; rfl
        rw [← m.map_eq] at this
        exact ae_of_ae_map m.measurable.aemeasurable this
      filter_upwards [this] with v hv
      exact le_antisymm (top_le fun i => (hv i).le) (hv 0 ▸ le_top v 0)
    rw [integral_congr_ae h1]
    simp
  have hX : ∫ t in Ioo (0:ℝ) 1, xq (Measure.dirac (1:ℝ)) t * Real.exp (-(1 - t) / κ)
      = κ * (1 - Real.exp (1 - N)) := by
    have e : ∫ t in Ioo (0:ℝ) 1, xq (Measure.dirac (1:ℝ)) t * Real.exp (-(1 - t) / κ)
        = ∫ t in Ioo (0:ℝ) 1, Real.exp (-(1 - t) / κ) := by
      refine integral_congr_ae ?_
      filter_upwards [hx] with t ht
      rw [ht, one_mul]
    have a : -(1 - (0:ℝ)) / κ = 1 - N := by
      rw [hκd, sub_zero, div_div_eq_mul_div, div_one]; ring
    rw [e, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      int_exp hκ, a, sub_self, neg_zero, zero_div, Real.exp_zero]
  rw [hX, hY] at key
  have hNκ : (N:ℝ) * κ - 1 = κ := by rw [hκd]; field_simp; ring
  rw [hNκ] at key
  have h2 := mul_le_mul_of_nonneg_left key hN1.le
  have a : ((N:ℝ) - 1) * κ = 1 := by rw [hκd]; field_simp
  rw [← mul_assoc ((N:ℝ) - 1) κ, a, one_mul] at h2
  refine le_trans (le_of_eq ?_) h2
  linear_combination (-(N:ℝ) * (1 - Real.exp (1 - N))) * a

end Main

end B65

namespace B65

/-! ## The theorem with the value-by-value condition spelled out -/

theorem revenue_share_value_by_value {N : ℕ} [NeZero N] (hN : 2 ≤ N) (T : TieRule N)
    {η : Measure ℝ} [IsProbabilityMeasure η] (h0 : ∀ᵐ w ∂η, 0 ≤ w)
    (hint : Integrable (fun w => w) η)
    (σ : Measure ((Fin N → ℝ) × (Fin N → ℝ))) [IsProbabilityMeasure σ]
    (values : σ.map Prod.fst = Measure.pi fun _ => η)
    (bids : ∀ᵐ z ∂σ, ∀ i, 0 ≤ z.2 i)
    (indep : ∀ i, IndepFun (fun z => z.1 i) (fun z (j : {j : Fin N // j ≠ i}) => z.2 j) σ)
    (int_rev : Integrable (fun z => top z.2) σ)
    (noregret : ∀ i, ∀ d, 0 ≤ d → ∀ A : Set ℝ, MeasurableSet A →
      ∫ z in (fun z => z.1 i) ⁻¹' A, gain i d z ∂σ
        ≤ ∫ z in (fun z => z.1 i) ⁻¹' A, pay T i z.1 z.2 ∂σ) :
    (Real.sqrt N - 1) / (Real.sqrt N + 1)
        * (∫ v, second hN v ∂Measure.pi (fun _ : Fin N => η)) ≤ revenue σ := by
  refine revenue_share (T := T) hN h0 hint
    ⟨inferInstance, values, bids, indep, int_rev, fun i d hd hdw => ?_⟩
  have hpay : Integrable (fun z => pay T i z.1 z.2) σ := by
    have hm : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => pay T i z.1 z.2 :=
      ((T.meas i).comp measurable_snd).mul (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd))
    refine ((val_int hint values i).add int_rev).mono' hm.aestronglyMeasurable ?_
    filter_upwards [val_nonneg h0 values i, bids] with z a b
    rw [pay, Real.norm_eq_abs, abs_mul, abs_of_nonneg (T.nonneg _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (T.le_one _ _)).trans ?_
    have c := le_top z.2 i
    exact abs_le.2 ⟨by show -(z.1 i + top z.2) ≤ _; linarith [b i],
      by show _ ≤ z.1 i + top z.2; linarith [b i]⟩
  rw [add_zero]
  exact obey_of_value_by_value T h0 hint values i hpay (noregret i) hd hdw

end B65

namespace B65

/-! ## Non-vacuity: uniform values, everybody bids `(1 - 1/N) v` -/

section Example

variable {N : ℕ} [NeZero N]

/-- Uniform law on `[0,1]`. -/
def unif : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- The linear bidding equilibrium as a joint law of values and bids. -/
def linEq (N : ℕ) : Measure ((Fin N → ℝ) × (Fin N → ℝ)) :=
  (Measure.pi fun _ : Fin N => unif).map fun v => (v, fun j => ((N:ℝ) - 1) / N * v j)

lemma unif_le {y : ℝ} (hy : 0 ≤ y) : unif.real (Iic y) = min y 1 := by
  have : Iic y ∩ Icc (0:ℝ) 1 = Icc 0 (min y 1) := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [unif, measureReal_def, Measure.restrict_apply measurableSet_Iic, this, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal (le_min hy zero_le_one)]

lemma unif_lt {y : ℝ} (hy : 0 ≤ y) : unif.real (Iio y) = min y 1 := by
  rw [← unif_le hy]
  have : NullSingletonClass unif := by unfold unif; infer_instance
  exact measureReal_congr Iio_ae_eq_Iic

/-- Probability that all other values satisfy a bound. -/
lemma others_box (i : Fin N) (S : Set ℝ) :
    (Measure.pi fun _ : Fin N => unif).real {v | ∀ j, j ≠ i → v j ∈ S}
      = unif.real S ^ (N - 1) := by
  have e : {v : Fin N → ℝ | ∀ j, j ≠ i → v j ∈ S}
      = univ.pi fun j => if j = i then univ else S := by
    ext v
    simp only [mem_setOf_eq, mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases hj : j = i <;> simp [hj]
  rw [e, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos rfl, measure_univ, ENNReal.toReal_one,
    one_mul, Finset.prod_congr rfl (g := fun _ => unif.real S) fun j hj => ?_, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [if_neg (Finset.mem_erase.1 hj).1, measureReal_def]

/-- The own value is independent of the other values. -/
lemma own_indep (i : Fin N) :
    IndepFun (fun v : Fin N → ℝ => v i) (fun v (j : {j : Fin N // j ≠ i}) => v j)
      (Measure.pi fun _ : Fin N => unif) := by
  have h : iIndepFun (fun (j : Fin N) (v : Fin N → ℝ) => v j)
      (Measure.pi fun _ : Fin N => unif) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h2 := h.indepFun_finset {i} (Finset.univ.erase i)
    (Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _))
    fun j => measurable_pi_apply j
  refine h2.comp
    (φ := fun f : ({i} : Finset (Fin N)) → ℝ => f ⟨i, Finset.mem_singleton_self i⟩)
    (ψ := fun (f : {x // x ∈ Finset.univ.erase i} → ℝ) (j : {j : Fin N // j ≠ i}) =>
      f ⟨j, Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩⟩)
    (measurable_pi_apply _) (measurable_pi_iff.2 fun j => measurable_pi_apply _)

/-- The expected payoff from a bid that depends on the own value, as an integral over that value. -/
lemma expect_bid (i : Fin N) {f b : ℝ → ℝ} (hf : Measurable f) (hb : Measurable b)
    (hfb : ∀ᵐ w ∂unif, ‖f w‖ ≤ 1) (S : ℝ → Set ℝ)
    (hS : MeasurableSet {v : Fin N → ℝ | ∀ j, j ≠ i → v j ∈ S (v i)}) :
    ∫ v, {v : Fin N → ℝ | ∀ j, j ≠ i → v j ∈ S (v i)}.indicator (fun v => f (v i)) v
        ∂(Measure.pi fun _ : Fin N => unif)
      = ∫ w, f w * unif.real (S w) ^ (N - 1) ∂unif := by
  set π := Measure.pi fun _ : Fin N => unif with hπ
  set R := fun (v : Fin N → ℝ) (j : {j : Fin N // j ≠ i}) => v (j : Fin N) with hR
  have hRm : Measurable R := measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hxm : Measurable fun v : Fin N → ℝ => v i := measurable_pi_apply i
  have hlaw : π.map (fun v => v i) = unif := (measurePreserving_eval (fun _ => unif) i).map_eq
  haveI : IsProbabilityMeasure (π.map R) :=
    ⟨by rw [Measure.map_apply hRm MeasurableSet.univ]; simp⟩
  have hj : π.map (fun v => (v i, R v)) = unif.prod (π.map R) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hxm.aemeasurable hRm.aemeasurable).1 (own_indep i),
      hlaw]
  set A : Set (ℝ × ({j : Fin N // j ≠ i} → ℝ)) := {p | ∀ j, p.2 j ∈ S p.1} with hA
  have hpre : (fun v => (v i, R v)) ⁻¹' A = {v | ∀ j, j ≠ i → v j ∈ S (v i)} := by
    ext v
    exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩
  have hAm : MeasurableSet A := by
    set g : ℝ × ({j : Fin N // j ≠ i} → ℝ) → (Fin N → ℝ) := fun p j =>
      if h : j = i then p.1 else p.2 ⟨j, h⟩ with hg
    have hgm : Measurable g := by
      refine measurable_pi_iff.2 fun j => ?_
      by_cases h : j = i
      · simp only [hg, dif_pos h]; exact measurable_fst
      · simp only [hg, dif_neg h]; exact (measurable_pi_apply _).comp measurable_snd
    have : A = g ⁻¹' {v | ∀ j, j ≠ i → v j ∈ S (v i)} := by
      ext p
      have gi : g p i = p.1 := by simp [hg]
      have gj : ∀ j (h : j ≠ i), g p j = p.2 ⟨j, h⟩ := fun j h => by simp [hg, h]
      simp only [hA, mem_setOf_eq, mem_preimage, gi]
      constructor
      · intro a j h; rw [gj j h]; exact a _
      · intro a j
        have := a j j.2
        rwa [gj j j.2] at this
    rw [this]
    exact hgm hS
  set H := A.indicator (fun p => f p.1) with hH
  have hHm : Measurable H := (hf.comp measurable_fst).indicator hAm
  have hHi : Integrable H (unif.prod (π.map R)) := by
    refine Integrable.of_bound hHm.aestronglyMeasurable 1 ?_
    have := (Measure.quasiMeasurePreserving_fst (μ := unif) (ν := π.map R)).ae hfb
    filter_upwards [this] with p hp
    exact (norm_indicator_le_norm_self (fun p => f p.1) p).trans hp
  have e1 : ∫ v, {v : Fin N → ℝ | ∀ j, j ≠ i → v j ∈ S (v i)}.indicator (fun v => f (v i)) v ∂π
      = ∫ v, H (v i, R v) ∂π := by
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    rw [← hpre]
    rfl
  rw [e1, ← integral_map (μ := π) (hxm.prodMk hRm).aemeasurable hHm.aestronglyMeasurable, hj,
    integral_prod H hHi]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have hT : MeasurableSet (Prod.mk w ⁻¹' A) := measurable_prodMk_left hAm
  have e2 : (fun m => H (w, m)) = (Prod.mk w ⁻¹' A).indicator fun _ => f w := rfl
  show ∫ m, H (w, m) ∂π.map R = _
  rw [e2, integral_indicator_const _ hT, smul_eq_mul, mul_comm, measureReal_def,
    Measure.map_apply hRm hT]
  congr 1
  have : R ⁻¹' (Prod.mk w ⁻¹' A) = {v | ∀ j, j ≠ i → v j ∈ S w} := by
    ext v
    exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩
  rw [this, ← measureReal_def, others_box]

/-- The pointwise inequality behind the linear equilibrium. -/
lemma lin_opt (hN : 2 ≤ N) {w d : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc 0 w) :
    (w - d) * min (d / (((N:ℝ) - 1) / N)) 1 ^ (N - 1)
      ≤ (w - ((N:ℝ) - 1) / N * w) * w ^ (N - 1) := by
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  set c := ((N:ℝ) - 1) / N with hc
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hcN : (1 - c) * ((m:ℝ) + 1) = 1 := by
    have : (N:ℝ) = m + 1 := by rw [hm]; push_cast; ring
    rw [hc, this]
    have : (m:ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hN1 : N - 1 = m := by omega
  rw [hN1]
  set y := min (d / c) 1 with hy
  have hy0 : 0 ≤ y := le_min (div_nonneg hd.1 hc0.le) zero_le_one
  have hy1 : y ≤ 1 := min_le_right _ _
  have hcy : c * y ≤ d := by
    have := mul_le_mul_of_nonneg_left (min_le_left (d / c) 1) hc0.le
    rwa [mul_div_cancel₀ _ hc0.ne'] at this
  -- tangent line of the convex power
  have tang : y ^ (m+1) + ((m:ℝ) + 1) * y ^ m * (w - y) ≤ w ^ (m+1) := by
    rcases hy0.eq_or_lt with h | h
    · rw [← h, zero_pow (Nat.succ_ne_zero m)]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · omega
      · rw [zero_pow h0.ne']; simpa using pow_nonneg hw.1 (m+1)
    have hb := one_add_mul_sub_le_pow (a := w / y)
      (le_trans (by norm_num) (div_nonneg hw.1 h.le)) (m+1)
    rw [div_pow, le_div_iff₀ (pow_pos h _)] at hb
    refine le_trans (le_of_eq ?_) hb
    push_cast
    rw [pow_succ]
    field_simp
  have h1 : (w - d) * y ^ m ≤ (w - c * y) * y ^ m :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hy0 _)
  refine h1.trans ?_
  have hcm : c * ((m:ℝ) + 1) = m := by linear_combination -hcN
  have h2 : (w - c * y) * y ^ m * ((m:ℝ) + 1) ≤ w ^ (m+1) := by
    refine le_trans (le_of_eq ?_) tang
    rw [pow_succ]
    linear_combination (-(y * y ^ m)) * hcm
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - c by
    have : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; linarith
    linarith)
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
  · linear_combination (-((w - c * y) * y ^ m)) * hcN
  · rw [pow_succ]; ring

/-- **Non-vacuity.** With uniform values and any tie rule, bidding `(1 - 1/N) v` is an equilibrium
in the textbook sense (true payoffs, any measurable deviation with `0 ≤ d w ≤ w`), it satisfies
`IsEq` with `ε = 0`, and its revenue is `(N-1)/(N+1)`. -/
theorem uniform_isEq (hN : 2 ≤ N) (T : TieRule N) :
    (∀ i, ∀ d : ℝ → ℝ, Measurable d → (∀ w, 0 ≤ w → d w ∈ Icc 0 w) →
      ∫ z, pay T i z.1 (Function.update z.2 i (d (z.1 i))) ∂linEq N
        ≤ ∫ z, pay T i z.1 z.2 ∂linEq N) ∧
    IsEq T unif (linEq N) 0 ∧ revenue (linEq N) = ((N:ℝ) - 1) / (N + 1) := by
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  set c := ((N:ℝ) - 1) / N with hc
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; linarith
  set π := Measure.pi fun _ : Fin N => unif with hπ
  set h := fun v : Fin N → ℝ => (v, fun j => c * v j) with hh
  have hhm : Measurable h := measurable_id.prodMk
    (measurable_pi_iff.2 fun j => measurable_const.mul (measurable_pi_apply j))
  have hσ : linEq N = π.map h := rfl
  haveI : IsProbabilityMeasure (linEq N) :=
    ⟨by rw [hσ, Measure.map_apply hhm MeasurableSet.univ]; simp⟩
  have hu0 : ∀ᵐ w ∂unif, w ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have h0 : ∀ᵐ w ∂unif, 0 ≤ w := by filter_upwards [hu0] with w hw using hw.1
  have hint : Integrable (fun w => w) unif := Integrable.of_bound
    measurable_id.aestronglyMeasurable 1 (by
      filter_upwards [hu0] with w hw
      show ‖w‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg hw.1]; exact hw.2)
  have hv : (linEq N).map Prod.fst = π := by
    rw [hσ, Measure.map_map measurable_fst hhm]
    exact Measure.map_id
  have hπ01 : ∀ᵐ v ∂π, ∀ i, v i ∈ Icc (0:ℝ) 1 := by
    refine ae_all_iff.2 fun i => ?_
    have m := measurePreserving_eval (fun _ : Fin N => unif) i
    have := hu0
    rw [← m.map_eq] at this
    exact ae_of_ae_map m.measurable.aemeasurable this
  have htop : ∀ v : Fin N → ℝ, top (fun j => c * v j) = c * top v := by
    intro v
    refine le_antisymm (top_le fun j => mul_le_mul_of_nonneg_left (le_top v j) hc0.le) ?_
    obtain ⟨j, hj⟩ := exists_top v
    rw [← hj]
    exact le_top (fun j => c * v j) j
  have htopi : Integrable (top : (Fin N → ℝ) → ℝ) π := by
    refine Integrable.of_bound measurable_top.aestronglyMeasurable 1 ?_
    filter_upwards [hπ01] with v hv
    obtain ⟨j, hj⟩ := exists_top v
    rw [← hj, Real.norm_eq_abs, abs_of_nonneg (hv j).1]; exact (hv j).2
  have hrev : Integrable (fun z => top z.2) (linEq N) := by
    rw [hσ]
    refine (integrable_map_measure (measurable_top.comp measurable_snd).aestronglyMeasurable
      hhm.aemeasurable).2 ?_
    refine (htopi.const_mul c).congr (ae_of_all _ fun v => ?_)
    exact (htop v).symm
  -- the deviation inequality with true payoffs
  have hdev : ∀ i, ∀ d : ℝ → ℝ, Measurable d → (∀ w, 0 ≤ w → d w ∈ Icc 0 w) →
      ∫ z, pay T i z.1 (Function.update z.2 i (d (z.1 i))) ∂linEq N
        ≤ ∫ z, pay T i z.1 z.2 ∂linEq N := by
    intro i d hd hdw
    have hxm : Measurable fun v : Fin N → ℝ => v i := measurable_pi_apply i
    -- the two payoffs as functions of the values
    have hum : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        Function.update z.2 i (d (z.1 i)) := by
      refine measurable_pi_iff.2 fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        exact hd.comp ((measurable_pi_apply j).comp measurable_fst)
      · simp only [Function.update_of_ne hj]
        exact (measurable_pi_apply j).comp measurable_snd
    have hpm1 : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        pay T i z.1 (Function.update z.2 i (d (z.1 i))) :=
      ((T.meas i).comp hum).mul (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp hum))
    have hpm2 : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => pay T i z.1 z.2 :=
      ((T.meas i).comp measurable_snd).mul (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd))
    rw [hσ, integral_map hhm.aemeasurable hpm1.aestronglyMeasurable,
      integral_map hhm.aemeasurable hpm2.aestronglyMeasurable]
    set S1 : ℝ → Set ℝ := fun w => Iic (d w / c) with hS1
    set S2 : ℝ → Set ℝ := fun w => Iio w with hS2
    have hm1 : MeasurableSet {v : Fin N → ℝ | ∀ j, j ≠ i → v j ∈ S1 (v i)} := by
      have : {v : Fin N → ℝ | ∀ j, j ≠ i → v j ∈ S1 (v i)}
          = ⋂ j, ⋂ (_ : j ≠ i), {v | v j ≤ d (v i) / c} := by ext v; simp [hS1]
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_pi_apply j) ((hd.comp hxm).div_const _)
    have hm2 : MeasurableSet {v : Fin N → ℝ | ∀ j, j ≠ i → v j ∈ S2 (v i)} := by
      have : {v : Fin N → ℝ | ∀ j, j ≠ i → v j ∈ S2 (v i)}
          = ⋂ j, ⋂ (_ : j ≠ i), {v | v j < v i} := by ext v; simp [hS2]
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply j) hxm
    set f1 : ℝ → ℝ := fun w => max 0 (min (w - d w) 1) with hf1
    set f2 : ℝ → ℝ := fun w => max 0 (min ((1 - c) * w) 1) with hf2
    have hf1m : Measurable f1 :=
      measurable_const.max ((measurable_id.sub hd).min measurable_const)
    have hf2m : Measurable f2 :=
      measurable_const.max ((measurable_const.mul measurable_id).min measurable_const)
    have hb : ∀ g : ℝ → ℝ, ∀ w, ‖max 0 (min (g w) 1)‖ ≤ 1 := fun g w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_right _ _)
    have e1 := expect_bid i (f := f1) (b := d) hf1m hd
      (ae_of_all _ fun w => hb (fun w => w - d w) w) S1 hm1
    have e2 := expect_bid i (f := f2) (b := d) hf2m hd
      (ae_of_all _ fun w => hb (fun w => (1 - c) * w) w) S2 hm2
    have hf1e : ∀ w ∈ Icc (0:ℝ) 1, f1 w = w - d w := by
      intro w hw
      have a := hdw w hw.1
      simp only [hf1]
      rw [min_eq_left (by linarith [a.1, hw.2]), max_eq_right (sub_nonneg.2 a.2)]
    have hf2e : ∀ w ∈ Icc (0:ℝ) 1, f2 w = w - c * w := by
      intro w hw
      have a : 0 ≤ (1 - c) * w := mul_nonneg (by linarith) hw.1
      have b : (1 - c) * w ≤ 1 := by nlinarith [hw.1, hw.2, hc0]
      simp only [hf2]
      rw [min_eq_left b, max_eq_right a]; ring
    have hbf : ∀ (g : ℝ → ℝ), Measurable g → (∀ w, ‖g w‖ ≤ 1) → ∀ (S : ℝ → Set ℝ),
        MeasurableSet {v : Fin N → ℝ | ∀ j, j ≠ i → v j ∈ S (v i)} →
        Integrable ({v : Fin N → ℝ | ∀ j, j ≠ i → v j ∈ S (v i)}.indicator fun v => g (v i)) π :=
      fun g hg hg1 S hS => (Integrable.of_bound (hg.comp hxm).aestronglyMeasurable 1
        (ae_of_all _ fun v => hg1 _)).indicator hS
    have i1 := hbf f1 hf1m (fun w => hb (fun w => w - d w) w) S1 hm1
    have i2 := hbf f2 hf2m (fun w => hb (fun w => (1 - c) * w) w) S2 hm2
    have hp1 : Integrable (fun v => pay T i (h v).1 (Function.update (h v).2 i (d ((h v).1 i))))
        π := by
      refine Integrable.of_bound (hpm1.comp hhm).aestronglyMeasurable 1 ?_
      filter_upwards [hπ01] with v hv
      have a := hdw _ (hv i).1
      simp only [hh, pay, Function.update_self]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (T.nonneg _ _),
        abs_of_nonneg (sub_nonneg.2 a.2)]
      refine (mul_le_of_le_one_left (sub_nonneg.2 a.2) (T.le_one _ _)).trans ?_
      linarith [a.1, (hv i).2]
    have hp2 : Integrable (fun v => pay T i (h v).1 (h v).2) π := by
      refine Integrable.of_bound (hpm2.comp hhm).aestronglyMeasurable 1 ?_
      filter_upwards [hπ01] with v hv
      have a : 0 ≤ v i - c * v i := by nlinarith [(hv i).1]
      simp only [hh, pay]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (T.nonneg _ _), abs_of_nonneg a]
      refine (mul_le_of_le_one_left a (T.le_one _ _)).trans ?_
      nlinarith [(hv i).1, (hv i).2]
    have up : ∫ v, pay T i (h v).1 (Function.update (h v).2 i (d ((h v).1 i))) ∂π
        ≤ ∫ w, f1 w * unif.real (S1 w) ^ (N - 1) ∂unif := by
      rw [← e1]
      refine integral_mono_ae hp1 i1 ?_
      filter_upwards [hπ01] with v hv
      have a := hdw _ (hv i).1
      simp only [hh, pay, Function.update_self]
      by_cases hm : v ∈ {v : Fin N → ℝ | ∀ j, j ≠ i → v j ∈ S1 (v i)}
      · rw [indicator_of_mem hm, hf1e _ (hv i)]
        exact mul_le_of_le_one_left (sub_nonneg.2 a.2) (T.le_one _ _)
      · rw [indicator_of_notMem hm]
        obtain ⟨j, hj⟩ := not_forall.1 hm
        obtain ⟨hji, hjm⟩ := Classical.not_imp.1 hj
        have hlt : d (v i) < c * v j := by
          have := (div_lt_iff₀ hc0).1 (not_le.1 hjm)
          linarith
        rw [T.highest, zero_mul]
        rw [Function.update_self]
        refine lt_of_lt_of_le ?_ (le_top _ j)
        rwa [Function.update_of_ne hji]
    have low : ∫ w, f2 w * unif.real (S2 w) ^ (N - 1) ∂unif
        ≤ ∫ v, pay T i (h v).1 (h v).2 ∂π := by
      rw [← e2]
      refine integral_mono_ae i2 hp2 ?_
      filter_upwards [hπ01] with v hv
      have a : 0 ≤ v i - c * v i := by nlinarith [(hv i).1]
      simp only [hh, pay]
      by_cases hm : v ∈ {v : Fin N → ℝ | ∀ j, j ≠ i → v j ∈ S2 (v i)}
      · rw [indicator_of_mem hm, hf2e _ (hv i), T.strict _ i fun j hj =>
          mul_lt_mul_of_pos_left (hm j hj) hc0, one_mul]
      · rw [indicator_of_notMem hm]
        exact mul_nonneg (T.nonneg _ _) a
    refine up.trans (le_trans ?_ low)
    have hGm : ∀ S : ℝ → ℝ, Measurable S → Measurable fun w => unif.real (Iio (S w)) :=
      fun S hS => (Monotone.measurable (f := fun y => unif.real (Iio y))
        fun a b h => measureReal_mono (Iio_subset_Iio h)).comp hS
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · exact ae_of_all _ fun w => mul_nonneg (le_max_left _ _) (pow_nonneg measureReal_nonneg _)
    · refine Integrable.of_bound ?_ 1 (ae_of_all _ fun w => ?_)
      · exact (hf2m.mul ((hGm _ measurable_id).pow_const _)).aestronglyMeasurable
      · rw [norm_mul, norm_pow]
        refine mul_le_one₀ (hb (fun w => (1 - c) * w) w) (pow_nonneg (norm_nonneg _) _) ?_
        refine pow_le_one₀ (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    filter_upwards [hu0] with w hw
    have a := hdw w hw.1
    rw [hf1e w hw, hf2e w hw, hS1, hS2]
    simp only
    rw [unif_le (div_nonneg a.1 hc0.le), unif_lt hw.1, min_eq_left hw.2]
    exact lin_opt hN hw a
  refine ⟨hdev, ?_, ?_⟩
  · refine ⟨inferInstance, hv, ?_, fun i => ?_, hrev, fun i d hd hdw => ?_⟩
    · rw [hσ]
      refine (ae_map_iff hhm.aemeasurable ?_).2 ?_
      · have : {z : (Fin N → ℝ) × (Fin N → ℝ) | ∀ i, 0 ≤ z.2 i} = ⋂ i, {z | 0 ≤ z.2 i} := by
          ext z; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
      · filter_upwards [hπ01] with v hv i using mul_nonneg hc0.le (hv i).1
    · have h1 : IndepFun (fun v : Fin N → ℝ => v i)
          (fun v (j : {j : Fin N // j ≠ i}) => c * v j) π :=
        (own_indep i).comp measurable_id
          (measurable_pi_iff.2 fun j => measurable_const.mul (measurable_pi_apply j))
      have a : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => z.1 i :=
        (measurable_pi_apply i).comp measurable_fst
      have b : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
          fun j : {j : Fin N // j ≠ i} => z.2 j :=
        measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp measurable_snd
      have h2 := (indepFun_iff_map_prod_eq_prod_map_map
        (a.comp hhm).aemeasurable (b.comp hhm).aemeasurable).1 h1
      rw [indepFun_iff_map_prod_eq_prod_map_map a.aemeasurable b.aemeasurable, hσ,
        Measure.map_map (a.prodMk b) hhm, Measure.map_map a hhm, Measure.map_map b hhm]
      exact h2
    · rw [add_zero]
      exact obey_of_deviation T h0 hint hv i hd hdw (hdev i d hd hdw)
  · have e : revenue (linEq N) = c * ∫ v, top v ∂π := by
      have m := integral_map (μ := π) hhm.aemeasurable
        (f := fun z : (Fin N → ℝ) × (Fin N → ℝ) => top z.2)
        (measurable_top.comp measurable_snd).aestronglyMeasurable
      unfold revenue
      rw [hσ, m, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun v => htop v)
    have hx : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), xq unif t = t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine le_antisymm ((xq_le_iff h0 ht _).2 ?_) ?_
      · rw [cdf_eq_real, unif_le ht.1.le, min_eq_left ht.2.le]
      · have a := (xq_le_iff h0 ht (xq unif t)).1 le_rfl
        rw [cdf_eq_real, unif_le (xq_nonneg t)] at a
        exact a.trans (min_le_left _ _)
    have hY : ∫ v, top v ∂π = N / (N + 1) := by
      rw [hπ, expect_top h0 hint]
      have : ∫ t in Ioo (0:ℝ) 1, xq unif t * ((N:ℝ) * t ^ (N - 1))
          = ∫ t in Ioo (0:ℝ) 1, (N:ℝ) * t ^ N := by
        refine integral_congr_ae ?_
        filter_upwards [hx] with t ht
        have : t * t ^ (N - 1) = t ^ N := by
          rw [← pow_succ', show N - 1 + 1 = N by omega]
        rw [ht, ← this]; ring
      rw [this, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul, integral_pow]
      rw [one_pow, zero_pow (Nat.succ_ne_zero N), sub_zero]
      ring
    have hNn : (N:ℝ) ≠ 0 := by linarith
    have hN1 : (N:ℝ) + 1 ≠ 0 := by linarith
    rw [e, hY, hc]
    field_simp

end Example

end B65
