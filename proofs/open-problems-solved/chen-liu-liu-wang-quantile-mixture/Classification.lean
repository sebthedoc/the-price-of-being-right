/-
Classification of the doubly stochastic matrices `Λ` for which the quantile-mixture
inclusion `Dₙ(F) ⊆ Dₙ(Λ ⊗ F)` of Chen, Liu, Liu and Wang (arXiv:2007.12338v2) holds
for all tuples `F` of laws with monotone densities: exactly the permutation matrices.
-/
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology

namespace QuantileClassification

variable {n : ℕ}

/-! ### The objects of the paper -/

/-- The aggregation set: laws of `X₁ + ⋯ + Xₙ` over all couplings with `Xᵢ ∼ F i`. -/
def D (F : Fin n → Measure ℝ) : Set (Measure ℝ) :=
  {ν | ∃ π : Measure (Fin n → ℝ), IsProbabilityMeasure π ∧
    (∀ i, π.map (fun x => x i) = F i) ∧ π.map (fun x => ∑ i, x i) = ν}

/-- Left quantile function, `F⁻¹(p) = inf {x | p ≤ F x}`. -/
noncomputable def quantile (μ : Measure ℝ) (p : ℝ) : ℝ := sInf {x | p ≤ μ.real (Iic x)}

/-- The uniform law on `(0, 1)`. -/
noncomputable def unif01 : Measure ℝ := volume.restrict (Ioo 0 1)

/-- `Λ ⊗ F`: the `i`-th component has quantile function `∑ j, Λ i j * F_j⁻¹`. -/
noncomputable def quantileMix (Λ : Matrix (Fin n) (Fin n) ℝ) (F : Fin n → Measure ℝ)
    (i : Fin n) : Measure ℝ :=
  unif01.map (fun p => ∑ j, Λ i j * quantile (F j) p)

/-- `μ` has a density that is strictly decreasing on its support, an interval `[l, r]`. -/
def StrictDecDensity (μ : Measure ℝ) : Prop :=
  ∃ l r : ℝ, l < r ∧ ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ μ = volume.withDensity f ∧
    StrictAntiOn f (Icc l r) ∧ ∀ x ∉ Icc l r, f x = 0

/-- `μ` has a non-increasing density on its support (the class `M_D` of the paper). -/
def DecDensity (μ : Measure ℝ) : Prop :=
  ∃ l r : ℝ, l < r ∧ ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ μ = volume.withDensity f ∧
    AntitoneOn f (Icc l r) ∧ ∀ x ∉ Icc l r, f x = 0

/-- `μ` has a strictly increasing density on its support. -/
def StrictIncDensity (μ : Measure ℝ) : Prop :=
  ∃ l r : ℝ, l < r ∧ ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ μ = volume.withDensity f ∧
    StrictMonoOn f (Icc l r) ∧ ∀ x ∉ Icc l r, f x = 0

/-- `μ` has a non-decreasing density on its support (the class `M_I` of the paper). -/
def IncDensity (μ : Measure ℝ) : Prop :=
  ∃ l r : ℝ, l < r ∧ ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ μ = volume.withDensity f ∧
    MonotoneOn f (Icc l r) ∧ ∀ x ∉ Icc l r, f x = 0

lemma StrictDecDensity.dec {μ : Measure ℝ} (h : StrictDecDensity μ) : DecDensity μ := by
  obtain ⟨l, r, hlr, f, hf, hμ, hm, h0⟩ := h
  exact ⟨l, r, hlr, f, hf, hμ, hm.antitoneOn, h0⟩

lemma StrictIncDensity.inc {μ : Measure ℝ} (h : StrictIncDensity μ) : IncDensity μ := by
  obtain ⟨l, r, hlr, f, hf, hμ, hm, h0⟩ := h
  exact ⟨l, r, hlr, f, hf, hμ, hm.monotoneOn, h0⟩

/-! ### Quantile functions -/

lemma quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (x : ℝ) : quantile μ p ≤ x ↔ p ≤ μ.real (Iic x) := by
  set S : Set ℝ := {y | p ≤ μ.real (Iic y)} with hS
  have hc : ∀ y, μ.real (Iic y) = cdf μ y := fun y => (cdf_eq_real μ y).symm
  have hne : S.Nonempty := by
    have := (tendsto_cdf_atTop μ).eventually (eventually_gt_nhds hp.2)
    obtain ⟨y, hy⟩ := this.exists
    exact ⟨y, by simp only [hS, mem_ofPred_eq, hc]; exact hy.le⟩
  have hbdd : BddBelow S := by
    have := (tendsto_cdf_atBot μ).eventually (eventually_lt_nhds hp.1)
    obtain ⟨y, hy⟩ := this.exists
    refine ⟨y, fun z hz => ?_⟩
    by_contra h
    push Not at h
    have h1 := monotone_cdf μ h.le
    simp only [hS, mem_ofPred_eq, hc] at hz
    linarith
  have hup : ∀ y ∈ S, ∀ z, y ≤ z → z ∈ S := by
    intro y hy z hyz
    simp only [hS, mem_ofPred_eq, hc] at hy ⊢
    exact hy.trans (monotone_cdf μ hyz)
  have hmem : sInf S ∈ S := by
    have h1 : ∀ z ∈ Ioi (sInf S), p ≤ cdf μ z := by
      intro z hz
      obtain ⟨y, hy, hyz⟩ := exists_lt_of_csInf_lt hne hz
      have := hup y hy z hyz.le
      simpa only [hS, mem_ofPred_eq, hc] using this
    have h2 : Tendsto (cdf μ) (𝓝[>] (sInf S)) (𝓝 (cdf μ (sInf S))) :=
      ((cdf μ).right_continuous (sInf S)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have h3 : p ≤ cdf μ (sInf S) :=
      ge_of_tendsto h2 (eventually_nhdsWithin_of_forall h1)
    simp only [hS, mem_ofPred_eq, hc]
    simpa only [hS, hc] using h3
  constructor
  · intro h
    exact hup _ hmem x h
  · intro h
    exact csInf_le hbdd h

lemma quantile_monotoneOn (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MonotoneOn (quantile μ) (Ioo 0 1) := by
  intro p hp q hq hpq
  rw [quantile_le_iff μ hp]
  exact hpq.trans ((quantile_le_iff μ hq _).1 le_rfl)

lemma quantile_aemeasurable (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    AEMeasurable (quantile μ) unif01 :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (quantile_monotoneOn μ)

instance : IsProbabilityMeasure unif01 := by
  constructor
  simp [unif01]

/-- The quantile transform. -/
lemma map_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] : unif01.map (quantile μ) = μ := by
  have : IsProbabilityMeasure (unif01.map (quantile μ)) :=
    (Measure.isProbabilityMeasure_map_iff (quantile_aemeasurable μ)).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply_of_aemeasurable (quantile_aemeasurable μ) measurableSet_Iic, unif01,
    Measure.restrict_apply' measurableSet_Ioo]
  have h0 : (0:ℝ) ≤ μ.real (Iic x) := measureReal_nonneg
  have h1 : μ.real (Iic x) ≤ 1 := measureReal_le_one
  have e : quantile μ ⁻¹' Iic x ∩ Ioo 0 1 = Ioo 0 1 ∩ Iic (μ.real (Iic x)) := by
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_Iic]
    constructor
    · rintro ⟨h, hp⟩; exact ⟨hp, (quantile_le_iff μ hp x).1 h⟩
    · rintro ⟨hp, h⟩; exact ⟨(quantile_le_iff μ hp x).2 h, hp⟩
  have e2 : volume (Ioo 0 1 ∩ Iic (μ.real (Iic x))) = ENNReal.ofReal (μ.real (Iic x)) := by
    refine le_antisymm ?_ ?_
    · refine le_trans (measure_mono (show _ ⊆ Ioc 0 (μ.real (Iic x)) from
        fun p hp => ⟨hp.1.1, hp.2⟩)) ?_
      simp
    · refine le_trans ?_ (measure_mono (show Ioo 0 (μ.real (Iic x)) ⊆ _ from
        fun p hp => ⟨⟨hp.1, lt_of_lt_of_le hp.2 h1⟩, hp.2.le⟩))
      simp
  rw [e, e2, ofReal_measureReal]

lemma quantile_scale (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) {p : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) : quantile (μ.map (fun u => c * u)) p = c * quantile μ p := by
  have hm : Measurable fun u : ℝ => c * u := by fun_prop
  have : IsProbabilityMeasure (μ.map (fun u => c * u)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine eq_of_forall_ge_iff fun x => ?_
  have e : (fun u => c * u) ⁻¹' Iic x = Iic (x / c) := by
    ext u
    simp only [mem_preimage, mem_Iic]
    rw [le_div_iff₀ hc, mul_comm]
  rw [quantile_le_iff _ hp, map_measureReal_apply hm measurableSet_Iic, e,
    ← quantile_le_iff μ hp, le_div_iff₀ hc, mul_comm]

/-- `Λ ⊗ (F^{a₁}, …, F^{aₙ}) = (F^{(Λa)₁}, …, F^{(Λa)ₙ})`. -/
lemma quantileMix_scale (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (Λ : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (ha : ∀ j, 0 < a j) :
    quantileMix Λ (fun j => μ.map (fun u => a j * u))
      = fun i => μ.map (fun u => (Λ *ᵥ a) i * u) := by
  funext i
  have hm : Measurable fun u : ℝ => (Λ *ᵥ a) i * u := by fun_prop
  have e : (fun p => ∑ j, Λ i j * quantile (μ.map (fun u => a j * u)) p)
      =ᵐ[unif01] (fun u => (Λ *ᵥ a) i * u) ∘ quantile μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    simp only [Function.comp, mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [quantile_scale μ (ha j) hp, mul_assoc]
  rw [quantileMix, Measure.map_congr e,
    ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (quantile_aemeasurable μ),
    map_quantile]

/-! ### The marginal law -/

/-- Uniform law on `[0, b]`. -/
noncomputable def U (b : ℝ) : Measure ℝ := (ENNReal.ofReal b)⁻¹ • volume.restrict (Icc 0 b)

/-- `(1 - 1/n) U[0, ε] + (1/n) U[0, 1]`. -/
noncomputable def F (n : ℕ) (ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - 1 / n) • U ε + ENNReal.ofReal (1 / n) • U 1

/-- The density `2 (1 - x)` on `[0, 1]`. -/
noncomputable def hdens : ℝ → ℝ≥0∞ :=
  (Icc 0 1).indicator (fun x => ENNReal.ofReal (2 * (1 - x)))

noncomputable def H : Measure ℝ := volume.withDensity hdens

/-- The strictly decreasing marginal `(1 - d) F + d H`. -/
noncomputable def G (n : ℕ) (ε d : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - d) • F n ε + ENNReal.ofReal d • H

lemma U_prob {b : ℝ} (hb : 0 < b) : IsProbabilityMeasure (U b) := by
  constructor
  simp only [U, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hb) ENNReal.ofReal_ne_top

lemma U_real_Ioi {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (htb : t ≤ b) :
    (U b).real (Ioi t) = 1 - t / b := by
  have h : Ioi t ∩ Icc 0 b = Ioc t b := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
  rw [Measure.real, U, smul_apply, Measure.restrict_apply measurableSet_Ioi, h,
    Real.volume_Ioc, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hb.le, ENNReal.toReal_ofReal (by linarith)]
  field_simp

lemma F_prob (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) : IsProbabilityMeasure (F n ε) := by
  have := U_prob hε
  have := U_prob one_pos
  have h1 : (1 : ℝ) / n ≤ 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_one (by linarith)]; exact this
  constructor
  rw [F, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) (by positivity)]
  norm_num

lemma mix_real (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (A : Set ℝ) :
    (ENNReal.ofReal s • μ + ENNReal.ofReal t • ν).real A = s * μ.real A + t * ν.real A := by
  have f1 : (ENNReal.ofReal s • μ) A ≠ ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have f2 : (ENNReal.ofReal t • ν) A ≠ ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [measureReal_add_apply f1 f2, measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal ht]

lemma F_real (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (s : Set ℝ) :
    (F n ε).real s = (1 - 1 / n) * (U ε).real s + (1 / n) * (U 1).real s := by
  have := U_prob hε
  have := U_prob one_pos
  have h1 : (1 : ℝ) / n ≤ 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_one (by linarith)]; exact this
  exact mix_real _ _ (by linarith) (by positivity) s

lemma H_prob : IsProbabilityMeasure H := by
  constructor
  rw [H, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hdens,
    lintegral_indicator measurableSet_Icc]
  have hi : IntegrableOn (fun x : ℝ => 2 * (1 - x)) (Icc 0 1) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg zero_le_two (by linarith [hx.2])

lemma G_prob (hn : 1 ≤ n) {ε d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    IsProbabilityMeasure (G n ε d) := by
  have := F_prob hn hε
  have := H_prob
  constructor
  rw [G, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) hd]
  norm_num

/-! ### `G` has a strictly decreasing density on `[0, 1]` -/

noncomputable def fdens (n : ℕ) (ε x : ℝ) : ℝ≥0∞ :=
  (Icc 0 ε).indicator (fun _ => ENNReal.ofReal (1 - 1 / n) * (ENNReal.ofReal ε)⁻¹) x
    + (Icc 0 1).indicator (fun _ => ENNReal.ofReal (1 / n)) x

lemma F_eq_withDensity (ε : ℝ) : F n ε = volume.withDensity (fdens n ε) := by
  have h : fdens n ε
      = (Icc 0 ε).indicator (fun _ => ENNReal.ofReal (1 - 1 / n) * (ENNReal.ofReal ε)⁻¹)
        + (Icc 0 1).indicator (fun _ => ENNReal.ofReal (1 / n)) := rfl
  rw [h, withDensity_add_left (measurable_const.indicator measurableSet_Icc),
    withDensity_indicator measurableSet_Icc, withDensity_indicator measurableSet_Icc,
    withDensity_const, withDensity_const, F, U, U, smul_smul]
  simp

lemma measurable_fdens (ε : ℝ) : Measurable (fdens n ε) :=
  (measurable_const.indicator measurableSet_Icc).add
    (measurable_const.indicator measurableSet_Icc)

lemma measurable_hdens : Measurable hdens :=
  Measurable.indicator (by fun_prop) measurableSet_Icc

noncomputable def gdens (n : ℕ) (ε d x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - d) * fdens n ε x + ENNReal.ofReal d * hdens x

lemma G_strictDec {ε d : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 < d) :
    StrictDecDensity (G n ε d) := by
  refine ⟨0, 1, one_pos, gdens n ε d, ?_, ?_, ?_, ?_⟩
  · exact ((measurable_fdens ε).const_mul _).add (measurable_hdens.const_mul _)
  · have e : gdens n ε d = ENNReal.ofReal (1 - d) • fdens n ε + ENNReal.ofReal d • hdens := rfl
    rw [e, withDensity_add_left ((measurable_fdens ε).const_smul _),
      withDensity_smul _ (measurable_fdens ε), withDensity_smul _ measurable_hdens,
      ← F_eq_withDensity, G, H]
  · intro x hx y hy hxy
    have hf : fdens n ε y ≤ fdens n ε x := by
      unfold fdens
      refine add_le_add ?_ ?_
      · by_cases h : y ∈ Icc 0 ε
        · have : x ∈ Icc 0 ε := ⟨hx.1, le_trans hxy.le h.2⟩
          rw [indicator_of_mem h, indicator_of_mem this]
        · rw [indicator_of_notMem h]; exact zero_le
      · rw [indicator_of_mem hx, indicator_of_mem hy]
    have hfin : ENNReal.ofReal (1 - d) * fdens n ε y ≠ ∞ := by
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      unfold fdens
      refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
      · refine ne_top_of_le_ne_top ?_ (indicator_le_self _ _ _)
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.inv_ne_top.2 (by simpa using hε))
      · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (indicator_le_self _ _ _)
    have hh : ENNReal.ofReal d * hdens y < ENNReal.ofReal d * hdens x := by
      refine ENNReal.mul_lt_mul_right (by simpa using hd) ENNReal.ofReal_ne_top ?_
      rw [hdens, indicator_of_mem hx, indicator_of_mem hy]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hy.2])).2 (by linarith)
    exact ENNReal.add_lt_add_of_le_of_lt hfin (mul_le_mul_right hf _) hh
  · intro x hx
    have h1 : x ∉ Icc 0 ε := fun h => hx ⟨h.1, le_trans h.2 hε1⟩
    simp [gdens, fdens, hdens, indicator_of_notMem h1, indicator_of_notMem hx]

/-! ### Upper bound: every coupling of the mixed marginals -/

lemma pointwise {A B ε : ℝ} {b : Fin n → ℝ} (hsum : ∑ i, b i = A)
    (hAB : A * ε < B) (x : Fin n → ℝ) :
    ({y : Fin n → ℝ | A * ε < ∑ i, y i}.indicator 1 x : ℝ)
      + {y : Fin n → ℝ | B < ∑ i, y i}.indicator 1 x
      ≤ ∑ i, ({y : Fin n → ℝ | b i * ε < y i}.indicator 1 x : ℝ)
        + ∑ i, ({y : Fin n → ℝ | B - ε * (A - b i) < y i}.indicator 1 x : ℝ) := by
  classical
  simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
  have nn : ∀ (p : Fin n → Prop) [DecidablePred p], (0:ℝ) ≤ ∑ i, (if p i then (1:ℝ) else 0) :=
    fun p _ => Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have one : ∀ (p : Fin n → Prop) [DecidablePred p] (i), p i →
      (1:ℝ) ≤ ∑ i, (if p i then (1:ℝ) else 0) := by
    intro p _ i hi
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => by split_ifs <;> norm_num)
      (Finset.mem_univ i))
    simp [hi]
  by_cases hA : A * ε < ∑ i, x i
  swap
  · have hB : ¬ B < ∑ i, x i := by linarith
    rw [ite_eq_right hA, ite_eq_right hB, add_zero]
    exact add_nonneg (nn _) (nn _)
  have : ∃ i, b i * ε < x i := by
    by_contra h
    push Not at h
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
    rw [← Finset.sum_mul, hsum] at this
    linarith
  obtain ⟨i, hi⟩ := this
  rw [ite_eq_left hA]
  by_cases hB : B < ∑ i, x i
  swap
  · rw [ite_eq_right hB, add_zero]
    exact le_add_of_le_of_nonneg (one _ i hi) (nn _)
  rw [ite_eq_left hB]
  by_cases hj : ∃ j, j ≠ i ∧ b j * ε < x j
  · obtain ⟨j, hji, hj⟩ := hj
    refine le_add_of_le_of_nonneg ?_ (nn _)
    have h2 : ∑ k ∈ ({i, j} : Finset (Fin n)), (if b k * ε < x k then (1:ℝ) else 0)
        ≤ ∑ k, (if b k * ε < x k then (1:ℝ) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by split_ifs <;> norm_num)
    rw [Finset.sum_pair hji.symm, ite_eq_left hi, ite_eq_left hj] at h2
    exact h2
  · push Not at hj
    have hbig : B - ε * (A - b i) < x i := by
      have h1 := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
      have h2 : ∑ k ∈ Finset.univ.erase i, x k ≤ ∑ k ∈ Finset.univ.erase i, b k * ε :=
        Finset.sum_le_sum fun k hk => hj k (Finset.ne_of_mem_erase hk)
      have h3 := Finset.sum_erase_add Finset.univ b (Finset.mem_univ i)
      rw [← Finset.sum_mul] at h2
      have h4 : ∑ k ∈ Finset.univ.erase i, b k = A - b i := by linarith
      rw [h4] at h2
      linarith
    exact add_le_add (one _ i hi) (one _ i hbig)

/-- Any coupling with marginals `μ^{bᵢ}`: only the two tail probabilities of `μ` enter. -/
lemma upper (μ : Measure ℝ) {A B ε : ℝ} {b : Fin n → ℝ} (hb : ∀ i, 0 < b i)
    (hsum : ∑ i, b i = A) (hAB : A * ε < B)
    (π : Measure (Fin n → ℝ)) [IsProbabilityMeasure π]
    (hm : ∀ i, π.map (fun x => x i) = μ.map (fun u => b i * u)) :
    π.real {x | A * ε < ∑ i, x i} + π.real {x | B < ∑ i, x i}
      ≤ ∑ _i : Fin n, μ.real (Ioi ε) + ∑ i, μ.real (Ioi ((B - ε * (A - b i)) / b i)) := by
  have hS : Measurable fun x : Fin n → ℝ => ∑ i, x i := by fun_prop
  have mS : ∀ t : ℝ, MeasurableSet {x : Fin n → ℝ | t < ∑ i, x i} :=
    fun t => measurableSet_lt measurable_const hS
  have mx : ∀ (t : ℝ) i, MeasurableSet {x : Fin n → ℝ | t < x i} :=
    fun t i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have int : ∀ s : Set (Fin n → ℝ), MeasurableSet s →
      Integrable (s.indicator (1 : (Fin n → ℝ) → ℝ)) π :=
    fun s hs => (integrable_const 1).indicator hs
  have key := integral_mono (μ := π)
    ((int _ (mS (A * ε))).add (int _ (mS B)))
    ((integrable_finsetSum Finset.univ fun i _ => int _ (mx (b i * ε) i)).add
      (integrable_finsetSum Finset.univ fun i _ => int _ (mx (B - ε * (A - b i)) i)))
    (fun x => pointwise hsum hAB x)
  simp only [Pi.add_apply] at key
  rw [integral_add (int _ (mS _)) (int _ (mS _)),
    integral_add (integrable_finsetSum Finset.univ fun i _ => int _ (mx _ i))
      (integrable_finsetSum Finset.univ fun i _ => int _ (mx _ i)),
    integral_finsetSum _ (fun i _ => int _ (mx _ i)),
    integral_finsetSum _ (fun i _ => int _ (mx _ i))] at key
  simp only [integral_indicator_one (mS _), integral_indicator_one (mx _ _)] at key
  have marg : ∀ (t : ℝ) i, π.real {x | t < x i} = μ.real (Ioi (t / b i)) := by
    intro t i
    have h1 : π.real {x | t < x i} = (π.map (fun x => x i)).real (Ioi t) := by
      rw [map_measureReal_apply (measurable_pi_apply i) measurableSet_Ioi]; rfl
    have h2 : (fun u => b i * u) ⁻¹' Ioi t = Ioi (t / b i) := by
      ext u
      simp only [mem_preimage, mem_Ioi]
      rw [div_lt_iff₀ (hb i), mul_comm]
    rw [h1, hm i, map_measureReal_apply (by fun_prop) measurableSet_Ioi, h2]
  simp only [marg] at key
  have e : ∀ i, b i * ε / b i = ε := fun i => mul_div_cancel_left₀ _ (hb i).ne'
  simp only [e] at key
  exact key

/-! ### The coupling with marginals `μ^{aᵢ}`: one randomly chosen large risk -/

noncomputable def comp (a : Fin n → ℝ) (ε : ℝ) (j i : Fin n) : Measure ℝ :=
  (if i = j then U 1 else U ε).map (fun u => a i * u)

noncomputable def coupling (a : Fin n → ℝ) (ε : ℝ) : Measure (Fin n → ℝ) :=
  ∑ j, ENNReal.ofReal (1 / n) • Measure.pi (comp a ε j)

lemma comp_prob (a : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) (j i : Fin n) :
    IsProbabilityMeasure (comp a ε j i) := by
  have := U_prob hε
  have := U_prob one_pos
  have : IsProbabilityMeasure (if i = j then U 1 else U ε) := by split_ifs <;> infer_instance
  have hf : AEMeasurable (fun u : ℝ => a i * u) (if i = j then U 1 else U ε) :=
    Measurable.aemeasurable (by fun_prop)
  exact (Measure.isProbabilityMeasure_map_iff hf).2 this

lemma sum_weights (hn : 1 ≤ n) : ∑ _j : Fin n, ENNReal.ofReal (1 / n) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  have : (n:ℝ) ≠ 0 := by positivity
  simp [this]

lemma coupling_prob (hn : 1 ≤ n) (a : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (coupling a ε) := by
  have := comp_prob a hε
  constructor
  simp only [coupling, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  exact sum_weights hn

lemma coupling_marginal (hn : 1 ≤ n) (a : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) (i : Fin n) :
    (coupling a ε).map (fun x => x i) = (F n ε).map (fun u => a i * u) := by
  classical
  have := comp_prob a hε
  have := U_prob hε
  have := U_prob one_pos
  have hm : Measurable fun u : ℝ => a i * u := by fun_prop
  refine Measure.ext fun s hs => ?_
  have hL : ∀ j, Measure.pi (comp a ε j) ((fun x => x i) ⁻¹' s) = comp a ε j i s := by
    intro j
    rw [← Measure.map_apply (measurable_pi_apply i) hs]
    exact congrFun (congrArg _ (measurePreserving_eval (comp a ε j) i).map_eq) s
  have hc : ∀ j, comp a ε j i s
      = if i = j then U 1 ((fun u => a i * u) ⁻¹' s) else U ε ((fun u => a i * u) ⁻¹' s) := by
    intro j
    rw [comp, Measure.map_apply hm hs]
    split_ifs <;> rfl
  rw [Measure.map_apply (measurable_pi_apply i) hs, Measure.map_apply hm hs]
  simp only [coupling, F, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    add_apply, smul_eq_mul, hL, hc]
  set p := U 1 ((fun u => a i * u) ⁻¹' s)
  set q := U ε ((fun u => a i * u) ⁻¹' s)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ite_eq_left rfl]
  have : ∑ x ∈ Finset.univ.erase i, ENNReal.ofReal (1 / n) * (if i = x then p else q)
      = ∑ x ∈ Finset.univ.erase i, ENNReal.ofReal (1 / n) * q :=
    Finset.sum_congr rfl fun x hx => by rw [ite_eq_right (Finset.ne_of_mem_erase hx).symm]
  rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc' : ((n - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (n - 1) := by
    rw [← ENNReal.ofReal_natCast, Nat.cast_sub hn, Nat.cast_one]
  have hw : ((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / n) = ENNReal.ofReal (1 - 1 / n) := by
    rw [hc', ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    have : (n:ℝ) ≠ 0 := by positivity
    field_simp
  rw [← mul_assoc, hw]

lemma coupling_real (a : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) (s : Set (Fin n → ℝ)) :
    (coupling a ε).real s = ∑ j, (1 / n) * (Measure.pi (comp a ε j)).real s := by
  have := comp_prob a hε
  have hfin : ∀ j, (ENNReal.ofReal (1 / n) • Measure.pi (comp a ε j)) s ≠ ∞ := by
    intro j
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [Measure.real, coupling, FunLike.coe_sum, Finset.sum_apply,
    ENNReal.toReal_sum (fun j _ => hfin j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- Under the `j`-th component all risks are nonnegative and the `j`-th one is large. -/
lemma comp_lower (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) {ε : ℝ} (hε : 0 < ε) (j : Fin n)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - t / a j ≤ (Measure.pi (comp a ε j)).real {x | t < ∑ i, x i} := by
  have := comp_prob a hε
  have := U_prob hε
  have := U_prob one_pos
  by_cases hta : t ≤ a j
  swap
  · have : 1 ≤ t / a j := by rw [one_le_div (ha j)]; linarith
    exact le_trans (by linarith) measureReal_nonneg
  have hpos : ∀ᵐ x ∂(Measure.pi (comp a ε j)), ∀ i, 0 ≤ x i := by
    rw [ae_all_iff]
    intro i
    have h0 : ∀ b : ℝ, ∀ᵐ u ∂(U b), 0 ≤ a i * u := by
      intro b
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact mul_nonneg (ha i).le hu.1
    have h1 : ∀ᵐ y ∂(comp a ε j i), 0 ≤ y := by
      have hf : ∀ μ : Measure ℝ, AEMeasurable (fun u : ℝ => a i * u) μ :=
        fun μ => Measurable.aemeasurable (by fun_prop)
      have hs : MeasurableSet {y : ℝ | 0 ≤ y} := measurableSet_Ici
      rw [comp, ae_map_iff (hf _) hs]
      split_ifs <;> exact h0 _
    exact (measurePreserving_eval (comp a ε j) i).quasiMeasurePreserving.ae h1
  have hj : (Measure.pi (comp a ε j)).real {x | t < x j} = 1 - t / a j := by
    have h1 : (Measure.pi (comp a ε j)).real {x | t < x j} = (comp a ε j j).real (Ioi t) := by
      rw [← (measurePreserving_eval (comp a ε j) j).map_eq,
        map_measureReal_apply (measurable_pi_apply j) measurableSet_Ioi]
      rfl
    have h2 : (fun u => a j * u) ⁻¹' Ioi t = Ioi (t / a j) := by
      ext u
      simp only [mem_preimage, mem_Ioi]
      rw [div_lt_iff₀ (ha j), mul_comm]
    rw [h1, comp, ite_eq_left rfl, map_measureReal_apply (by fun_prop) measurableSet_Ioi, h2,
      U_real_Ioi one_pos (div_nonneg ht (ha j).le) ((div_le_one (ha j)).2 hta), div_one]
  rw [← hj]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hpos] with x hx h
  exact lt_of_lt_of_le (show t < x j from h)
    (Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ j))

/-! ### The coupling with marginals `G^{aᵢ}` -/

noncomputable def gcoupling (a : Fin n → ℝ) (ε d : ℝ) : Measure (Fin n → ℝ) :=
  ENNReal.ofReal (1 - d) • coupling a ε
    + ENNReal.ofReal d • Measure.pi (fun i => H.map (fun u => a i * u))

lemma Hmap_prob (c : ℝ) : IsProbabilityMeasure (H.map (fun u => c * u)) := by
  have := H_prob
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2
    inferInstance

lemma gcoupling_prob (hn : 1 ≤ n) (a : Fin n → ℝ) {ε d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d)
    (hd1 : d ≤ 1) : IsProbabilityMeasure (gcoupling a ε d) := by
  have := coupling_prob hn a hε
  have := fun i => Hmap_prob (a i)
  constructor
  rw [gcoupling, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) hd]
  norm_num

lemma gcoupling_marginal (hn : 1 ≤ n) (a : Fin n → ℝ) {ε d : ℝ} (hε : 0 < ε) (i : Fin n) :
    (gcoupling a ε d).map (fun x => x i) = (G n ε d).map (fun u => a i * u) := by
  have := fun i => Hmap_prob (a i)
  have hx : Measurable fun x : Fin n → ℝ => x i := measurable_pi_apply i
  have hm : Measurable fun u : ℝ => a i * u := by fun_prop
  rw [gcoupling, G, Measure.map_add _ _ hx, Measure.map_add _ _ hm, Measure.map_smul,
    Measure.map_smul, Measure.map_smul, Measure.map_smul, coupling_marginal hn a hε,
    (measurePreserving_eval (fun i => H.map (fun u => a i * u)) i).map_eq]
  all_goals first | exact hm.aemeasurable | exact hx.aemeasurable

lemma gcoupling_lower (hn : 1 ≤ n) (a : Fin n → ℝ) {ε d : ℝ} (hε : 0 < ε) (hd1 : d ≤ 1)
    (s : Set (Fin n → ℝ)) : (1 - d) * (coupling a ε).real s ≤ (gcoupling a ε d).real s := by
  have := coupling_prob hn a hε
  have := fun i => Hmap_prob (a i)
  have h : (ENNReal.ofReal (1 - d) • coupling a ε) s ≤ gcoupling a ε d s := by
    rw [gcoupling, add_apply]; exact le_self_add
  have hfin : gcoupling a ε d s ≠ ∞ := by
    rw [gcoupling, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
  have := ENNReal.toReal_mono hfin h
  rwa [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this

/-! ### The separation for the scales `a = 1 + eⱼ` -/

/-- Explicit separation. `m < 1` bounds the `j`-th column of `Λ` and `ε = (1 - m) / (16 n²)`. -/
theorem separation (hn : 2 ≤ n) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hΛ : Λ ∈ doublyStochastic ℝ (Fin n)) (j : Fin n) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hm : ∀ i, Λ i j ≤ m) {ε : ℝ} (hε : ε = (1 - m) / (16 * n ^ 2)) :
    let a : Fin n → ℝ := fun i => 1 + (Pi.single j 1 : Fin n → ℝ) i
    ¬ D (fun i => (G n ε ε).map (fun u => a i * u))
        ⊆ D (fun i => (G n ε ε).map (fun u => (Λ *ᵥ a) i * u)) := by
  intro a hsub
  have hn1 : 1 ≤ n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  set g : ℝ := (1 - m) / (2 * n) with hg
  have hg0 : 0 < g := div_pos (by linarith) (by linarith)
  have hg4 : g ≤ 1 / 4 := by
    rw [hg, div_le_iff₀ (by linarith)]; linarith
  have hε8 : ε = g / (8 * n) := by rw [hε, hg]; field_simp; ring
  have hε0 : 0 < ε := by rw [hε8]; exact div_pos hg0 (by linarith)
  have h8 : 8 * n * ε = g := by rw [hε8]; field_simp
  have hnε : (n + 1) * ε < 1 := by nlinarith
  have hε1 : ε ≤ 1 := by nlinarith
  set A : ℝ := n + 1 with hA
  set b : Fin n → ℝ := Λ *ᵥ a with hbdef
  set B : ℝ := 1 + m with hB
  -- facts about `a` and `b`
  have ha1 : ∀ i, 1 ≤ a i := by
    intro i
    simp only [a, Pi.single_apply]
    split_ifs <;> norm_num
  have ha : ∀ i, 0 < a i := fun i => lt_of_lt_of_le one_pos (ha1 i)
  have haj : a j = 2 := by simp [a]; norm_num
  have hbi : ∀ i, b i = 1 + Λ i j := by
    intro i
    have e : a = 1 + Pi.single j 1 := rfl
    rw [hbdef, e, mulVec_add, mulVec_one_of_mem_doublyStochastic hΛ, mulVec_single_one]
    rfl
  have hb1 : ∀ i, 1 ≤ b i := fun i => by
    rw [hbi]; linarith [nonneg_of_mem_doublyStochastic hΛ (i := i) (j := j)]
  have hb : ∀ i, 0 < b i := fun i => lt_of_lt_of_le one_pos (hb1 i)
  have hbB : ∀ i, b i ≤ B := fun i => by rw [hbi]; linarith [hm i]
  have hbsum : ∑ i, b i = A := by
    simp only [hbi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sum_col_of_mem_doublyStochastic hΛ, hA]
  have hAB : A * ε < B := by rw [hB]; linarith
  have := G_prob hn1 hε0 hε0.le hε1
  -- the coupling of the original marginals and its competitor
  have := gcoupling_prob hn1 a hε0 hε0.le hε1
  have hS : Measurable fun x : Fin n → ℝ => ∑ i, x i := by fun_prop
  obtain ⟨π, hπ, hmarg, hlaw⟩ := hsub ⟨gcoupling a ε ε, this,
    gcoupling_marginal hn1 a hε0, rfl⟩
  have law : ∀ t : ℝ, π.real {x | t < ∑ i, x i} = (gcoupling a ε ε).real {x | t < ∑ i, x i} := by
    intro t
    have := congrArg (fun μ : Measure ℝ => μ.real (Ioi t)) hlaw
    rw [map_measureReal_apply hS measurableSet_Ioi,
      map_measureReal_apply hS measurableSet_Ioi] at this
    exact this
  -- upper bound
  have up := upper (G n ε ε) hb hbsum hAB π hmarg
  have := F_prob hn1 hε0
  have := H_prob
  have hG : ∀ s : Set ℝ, (G n ε ε).real s = (1 - ε) * (F n ε).real s + ε * H.real s :=
    fun s => mix_real _ _ (by linarith) hε0.le s
  have hGle : ∀ (s : Set ℝ) (c : ℝ), (F n ε).real s ≤ c → (G n ε ε).real s ≤ c + ε := by
    intro s c h
    rw [hG]
    have h1 : (1 - ε) * (F n ε).real s ≤ (F n ε).real s :=
      mul_le_of_le_one_left measureReal_nonneg (by linarith)
    have h2 : ε * H.real s ≤ ε := mul_le_of_le_one_right hε0.le measureReal_le_one
    linarith
  have hF : ∀ u : ℝ, ε ≤ u → u ≤ 1 → (F n ε).real (Ioi u) = (1 / n) * (1 - u) := by
    intro u h1 h2
    have hU : (U ε).real (Ioi u) = 0 := by
      have : Ioi u ∩ Icc 0 ε = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨c, _, e⟩; linarith
      rw [Measure.real, U, smul_apply, Measure.restrict_apply measurableSet_Ioi, this]
      simp
    rw [F_real hn1 hε0, hU, U_real_Ioi one_pos (by linarith) h2]
    ring
  have t1 : (G n ε ε).real (Ioi ε) ≤ 1 / n * (1 - ε) + ε := hGle _ _ (hF ε le_rfl hε1).le
  have t2 : ∀ i, (G n ε ε).real (Ioi ((B - ε * (A - b i)) / b i)) ≤ ε + ε := by
    intro i
    set u : ℝ := 1 - ε * (A - b i) / b i with hu
    have hbiA : b i ≤ A := by
      rw [← hbsum]
      exact Finset.single_le_sum (fun k _ => (hb k).le) (Finset.mem_univ i)
    have hr0 : 0 ≤ (A - b i) / b i := div_nonneg (by linarith) (hb i).le
    have hrn : (A - b i) / b i ≤ n := by
      rw [div_le_iff₀ (hb i)]
      have := mul_le_mul_of_nonneg_left (hb1 i) (show (0:ℝ) ≤ n by positivity)
      linarith [hb1 i]
    have hu' : u = 1 - ε * ((A - b i) / b i) := by rw [hu]; ring
    have hur : ε * ((A - b i) / b i) ≤ ε * n := mul_le_mul_of_nonneg_left hrn hε0.le
    have hu0 : 0 ≤ ε * ((A - b i) / b i) := mul_nonneg hε0.le hr0
    have huε : ε ≤ u := by rw [hu']; nlinarith
    have hu1 : u ≤ 1 := by rw [hu']; linarith
    have hle : u ≤ (B - ε * (A - b i)) / b i := by
      rw [le_div_iff₀ (hb i), hu, sub_mul, one_mul, div_mul_cancel₀ _ (hb i).ne']
      linarith [hbB i]
    have hFu : (F n ε).real (Ioi u) ≤ ε := by
      rw [hF u huε hu1, hu']
      have : 1 / (n:ℝ) * (ε * n) = ε := by field_simp
      calc 1 / (n:ℝ) * (1 - (1 - ε * ((A - b i) / b i)))
          = 1 / n * (ε * ((A - b i) / b i)) := by ring
        _ ≤ 1 / n * (ε * n) := mul_le_mul_of_nonneg_left hur (by positivity)
        _ = ε := this
    exact le_trans (measureReal_mono (Ioi_subset_Ioi hle)) (hGle _ _ hFu)
  have up' : π.real {x | A * ε < ∑ i, x i} + π.real {x | B < ∑ i, x i}
      ≤ 1 - ε + n * ε + 2 * n * ε := by
    refine le_trans up ?_
    have s1 := Finset.sum_le_sum (s := Finset.univ) fun (_ : Fin n) _ => t1
    have s2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => t2 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s1 s2 ⊢
    have : (n:ℝ) * (1 / n * (1 - ε) + ε) = 1 - ε + n * ε := by field_simp
    linarith
  rw [law, law] at up'
  -- lower bound
  have low1 : 1 - A * ε ≤ (coupling a ε).real {x | A * ε < ∑ i, x i} := by
    rw [coupling_real a hε0]
    have e : 1 - A * ε = ∑ _j : Fin n, (1 / (n:ℝ)) * (1 - A * ε) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [e]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h0 : (0:ℝ) ≤ A * ε := mul_nonneg (by positivity) hε0.le
    refine le_trans ?_ (comp_lower a ha hε0 k h0)
    have : A * ε / a k ≤ A * ε := div_le_self h0 (ha1 k)
    linarith
  have low2 : g ≤ (coupling a ε).real {x | B < ∑ i, x i} := by
    rw [coupling_real a hε0]
    refine le_trans ?_ (Finset.single_le_sum
      (fun k _ => mul_nonneg (by positivity) measureReal_nonneg) (Finset.mem_univ j))
    have h1 := comp_lower a ha hε0 j (show (0:ℝ) ≤ B by rw [hB]; linarith)
    rw [haj] at h1
    have e : g = 1 / n * (1 - B / 2) := by rw [hg, hB]; field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have l1 := gcoupling_lower hn1 a hε0 hε1 {x | A * ε < ∑ i, x i}
  have l2 := gcoupling_lower hn1 a hε0 hε1 {x | B < ∑ i, x i}
  have m1 := mul_le_mul_of_nonneg_left (add_le_add low1 low2) (show 0 ≤ 1 - ε by linarith)
  have key : (1 - ε) * (1 - A * ε + g) ≤ 1 - ε + n * ε + 2 * n * ε := by linarith
  have hεg : ε * g ≤ ε := mul_le_of_le_one_right hε0.le (by linarith)
  have hsq : 0 ≤ A * (ε * ε) := mul_nonneg (by positivity) (mul_nonneg hε0.le hε0.le)
  have hnε2 : 2 * ε ≤ n * ε := mul_le_mul_of_nonneg_right hn' hε0.le
  rw [hA] at key hsq
  nlinarith

lemma permMatrix_entry (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (σ.permMatrix ℝ) i j = if σ i = j then (1:ℝ) else 0 := by
  show (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ) i j = _
  rw [PEquiv.toMatrix_apply]
  simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]

/-! ### Which matrices have a column with all entries below one -/

lemma exists_column_lt_one (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hΛ : Λ ∈ doublyStochastic ℝ (Fin n)) (hnp : ∀ σ : Equiv.Perm (Fin n), Λ ≠ σ.permMatrix ℝ) :
    ∃ j, ∀ i, Λ i j < 1 := by
  classical
  by_contra h
  push Not at h
  choose s hs using h
  have h1 : ∀ j, Λ (s j) j = 1 := fun j =>
    le_antisymm (le_one_of_mem_doublyStochastic hΛ) (hs j)
  have inj : Function.Injective s := by
    intro j k hjk
    by_contra hne
    have h2 : ∑ l ∈ ({j, k} : Finset (Fin n)), Λ (s j) l ≤ ∑ l, Λ (s j) l :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => nonneg_of_mem_doublyStochastic hΛ)
    rw [Finset.sum_pair hne, sum_row_of_mem_doublyStochastic hΛ, h1 j, hjk, h1 k] at h2
    norm_num at h2
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 inj)
  refine hnp e.symm ?_
  ext i k
  have hzero : ∀ l, l ≠ s k → Λ l k = 0 := by
    intro l hl
    have h2 : ∑ x ∈ ({l, s k} : Finset (Fin n)), Λ x k ≤ ∑ x, Λ x k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => nonneg_of_mem_doublyStochastic hΛ)
    rw [Finset.sum_pair hl, sum_col_of_mem_doublyStochastic hΛ, h1 k] at h2
    exact le_antisymm (by linarith) (nonneg_of_mem_doublyStochastic hΛ)
  have hiff : e.symm i = k ↔ i = s k := by
    rw [Equiv.symm_apply_eq]; rfl
  simp only [permMatrix_entry, hiff]
  split_ifs with h
  · rw [h, h1]
  · exact hzero i h

/-! ### Reflection -/

/-- The law of `1 - X`. -/
noncomputable def refl (μ : Measure ℝ) : Measure ℝ := μ.map (fun u => 1 - u)

lemma D_reflect (μ : Measure ℝ) {a b : Fin n → ℝ} (hab : ∑ i, a i = ∑ i, b i)
    (h : D (fun i => (refl μ).map (fun u => a i * u))
      ⊆ D (fun i => (refl μ).map (fun u => b i * u))) :
    D (fun i => μ.map (fun u => a i * u)) ⊆ D (fun i => μ.map (fun u => b i * u)) := by
  have hr : Measurable fun u : ℝ => 1 - u := by fun_prop
  have hS : Measurable fun x : Fin n → ℝ => ∑ i, x i := by fun_prop
  -- reflecting each coordinate of a coupling exchanges `μ` and `refl μ`
  have flip : ∀ (c : Fin n → ℝ) (ρ : Measure ℝ) (π : Measure (Fin n → ℝ)),
      (∀ i, π.map (fun x => x i) = ρ.map (fun u => c i * u)) →
      ∀ i, (π.map (fun (x : Fin n → ℝ) i => c i - x i)).map (fun x => x i)
        = (refl ρ).map (fun u => c i * u) := by
    intro c ρ π hm i
    have h1 : Measurable fun x : Fin n → ℝ => fun i => c i - x i := by fun_prop
    have h2 : Measurable fun u : ℝ => c i - u := by fun_prop
    have h3 : Measurable fun u : ℝ => c i * u := by fun_prop
    have e : (fun x : Fin n → ℝ => x i) ∘ (fun (x : Fin n → ℝ) i => c i - x i)
        = (fun u => c i - u) ∘ (fun x => x i) := rfl
    rw [Measure.map_map (measurable_pi_apply i) h1, e,
      ← Measure.map_map h2 (measurable_pi_apply i), hm i, Measure.map_map h2 h3, refl,
      Measure.map_map h3 hr]
    congr 1
    funext u
    simp only [Function.comp]
    ring
  have rr : ∀ ρ : Measure ℝ, refl (refl ρ) = ρ := by
    intro ρ
    rw [refl, refl, Measure.map_map hr hr]
    have : (fun u : ℝ => 1 - u) ∘ (fun u => 1 - u) = id := by funext u; simp
    rw [this, Measure.map_id]
  have sumlaw : ∀ (c : Fin n → ℝ) (π : Measure (Fin n → ℝ)),
      (π.map (fun (x : Fin n → ℝ) i => c i - x i)).map (fun x => ∑ i, x i)
        = (π.map (fun x => ∑ i, x i)).map (fun s => ∑ i, c i - s) := by
    intro c π
    have h1 : Measurable fun x : Fin n → ℝ => fun i => c i - x i := by fun_prop
    have h2 : Measurable fun s : ℝ => ∑ i, c i - s := by fun_prop
    rw [Measure.map_map hS h1, Measure.map_map h2 hS]
    congr 1
    funext x
    simp [Function.comp, Finset.sum_sub_distrib]
  rintro ν ⟨π, hπ, hm, rfl⟩
  have h1 : Measurable fun x : Fin n → ℝ => fun i => a i - x i := by fun_prop
  have hπ' : IsProbabilityMeasure (π.map (fun x i => a i - x i)) :=
    (Measure.isProbabilityMeasure_map_iff h1.aemeasurable).2 hπ
  obtain ⟨σ, hσ, hmσ, hlaw⟩ := h ⟨_, hπ', flip a μ π hm, rfl⟩
  have h2 : Measurable fun x : Fin n → ℝ => fun i => b i - x i := by fun_prop
  refine ⟨σ.map (fun x i => b i - x i),
    (Measure.isProbabilityMeasure_map_iff h2.aemeasurable).2 hσ, ?_, ?_⟩
  · have := flip b (refl μ) σ hmσ
    rwa [rr] at this
  · rw [sumlaw, hlaw, sumlaw, ← hab]
    have h3 : Measurable fun s : ℝ => ∑ i, a i - s := by fun_prop
    rw [Measure.map_map h3 h3]
    have : (fun s : ℝ => ∑ i, a i - s) ∘ (fun s => ∑ i, a i - s) = id := by funext u; simp
    rw [this, Measure.map_id]

lemma refl_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (refl μ) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance

lemma refl_strictInc {μ : Measure ℝ} (h : StrictDecDensity μ) : StrictIncDensity (refl μ) := by
  obtain ⟨l, r, hlr, f, hf, hμ, hm, h0⟩ := h
  have hr : Measurable fun u : ℝ => 1 - u := by fun_prop
  have mp : MeasurePreserving (fun u : ℝ => 1 - u) volume volume :=
    Measure.measurePreserving_sub_left volume 1
  refine ⟨1 - r, 1 - l, by linarith, fun x => f (1 - x), hf.comp hr, ?_, ?_, ?_⟩
  · refine Measure.ext fun s hs => ?_
    rw [refl, Measure.map_apply hr hs, hμ, withDensity_apply _ (hr hs), withDensity_apply _ hs]
    have h1 : ∀ x : ℝ, f x = (f ∘ fun u => 1 - u) (1 - x) := fun x => by simp
    rw [setLIntegral_congr_fun (hr hs) (fun x _ => h1 x)]
    exact mp.setLIntegral_comp_preimage hs (hf.comp hr)
  · intro x hx y hy hxy
    exact hm ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (by linarith)
  · intro x hx
    refine h0 _ fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩

/-! ### The classification -/

/-- A matrix that is not a permutation matrix destroys the inclusion, already on a scale family
`(μ^{a₁}, …, μ^{aₙ})`, both for a strictly decreasing and for a strictly increasing density. -/
theorem counterexample (hn : 2 ≤ n) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hΛ : Λ ∈ doublyStochastic ℝ (Fin n)) (hnp : ∀ σ : Equiv.Perm (Fin n), Λ ≠ σ.permMatrix ℝ) :
    ∃ (a : Fin n → ℝ) (μ ν : Measure ℝ),
      (∀ i, 0 < a i) ∧
      IsProbabilityMeasure μ ∧ StrictDecDensity μ ∧
      IsProbabilityMeasure ν ∧ StrictIncDensity ν ∧
      ¬ D (fun i => μ.map (fun u => a i * u))
          ⊆ D (quantileMix Λ (fun i => μ.map (fun u => a i * u))) ∧
      ¬ D (fun i => ν.map (fun u => a i * u))
          ⊆ D (quantileMix Λ (fun i => ν.map (fun u => a i * u))) := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨j, hj⟩ := exists_column_lt_one Λ hΛ hnp
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => Λ i j)
    ⟨j, Finset.mem_univ j⟩
  set m := Λ i0 j with hm
  have hm0 : 0 ≤ m := nonneg_of_mem_doublyStochastic hΛ
  have hm1 : m < 1 := hj i0
  set ε : ℝ := (1 - m) / (16 * n ^ 2) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]; nlinarith
  have hsep := separation hn Λ hΛ j hm0 hm1 (fun i => hi0 i (Finset.mem_univ i)) hε
  set a : Fin n → ℝ := fun i => 1 + (Pi.single j 1 : Fin n → ℝ) i with ha_def
  have ha : ∀ i, 0 < a i := by
    intro i
    simp only [ha_def, Pi.single_apply]
    split_ifs <;> norm_num
  have hGp := G_prob hn1 hε0 hε0.le hε1
  have hsd : StrictDecDensity (G n ε ε) := G_strictDec hε0 hε1 hε0
  have hνp := refl_prob (G n ε ε)
  refine ⟨a, G n ε ε, refl (G n ε ε), ha, hGp, hsd, hνp, refl_strictInc hsd, ?_, ?_⟩
  · rw [quantileMix_scale _ _ _ ha]; exact hsep
  · rw [quantileMix_scale _ _ _ ha]
    intro h
    refine hsep (D_reflect (G n ε ε) ?_ h)
    have := sum_mulVec_of_mem_doublyStochastic (x := a) hΛ
    exact this.symm

lemma D_perm (σ : Equiv.Perm (Fin n)) (F : Fin n → Measure ℝ) : D F ⊆ D (fun i => F (σ i)) := by
  rintro ν ⟨π, hπ, hm, rfl⟩
  have h1 : Measurable fun x : Fin n → ℝ => fun i => x (σ i) := by fun_prop
  have hS : Measurable fun x : Fin n → ℝ => ∑ i, x i := by fun_prop
  refine ⟨π.map (fun x i => x (σ i)),
    (Measure.isProbabilityMeasure_map_iff h1.aemeasurable).2 hπ, fun i => ?_, ?_⟩
  · rw [Measure.map_map (measurable_pi_apply i) h1]; exact hm (σ i)
  · rw [Measure.map_map hS h1]
    congr 1
    funext x
    exact Equiv.sum_comp σ x

lemma quantileMix_perm (σ : Equiv.Perm (Fin n)) (F : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] : quantileMix (σ.permMatrix ℝ) F = fun i => F (σ i) := by
  funext i
  have e : (fun p => ∑ j, (σ.permMatrix ℝ) i j * quantile (F j) p) = quantile (F (σ i)) := by
    funext p
    simp
  rw [quantileMix, e, map_quantile]

lemma permutation_inclusion (σ : Equiv.Perm (Fin n)) (F : Fin n → Measure ℝ)
    (h : ∀ i, IsProbabilityMeasure (F i)) : D F ⊆ D (quantileMix (σ.permMatrix ℝ) F) := by
  rw [quantileMix_perm]; exact D_perm σ F

/-- **Classification.** For any class `P` of laws containing the strictly decreasing ones, or
containing the strictly increasing ones, the inclusion holds for all tuples from `P` iff `Λ` is a
permutation matrix. -/
theorem classification_of (hn : 2 ≤ n) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hΛ : Λ ∈ doublyStochastic ℝ (Fin n)) (P : Measure ℝ → Prop)
    (hP : (∀ μ a, IsProbabilityMeasure μ → StrictDecDensity μ → 0 < a →
            P (μ.map (fun u => a * u))) ∨
          (∀ μ a, IsProbabilityMeasure μ → StrictIncDensity μ → 0 < a →
            P (μ.map (fun u => a * u)))) :
    (∀ F : Fin n → Measure ℝ, (∀ i, IsProbabilityMeasure (F i) ∧ P (F i)) →
        D F ⊆ D (quantileMix Λ F)) ↔ ∃ σ : Equiv.Perm (Fin n), Λ = σ.permMatrix ℝ := by
  constructor
  · intro h
    by_contra hnp
    push Not at hnp
    obtain ⟨a, μ, ν, ha, hμ, hμd, hν, hνi, h1, h2⟩ := counterexample hn Λ hΛ hnp
    have prob : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (c : ℝ),
        IsProbabilityMeasure (ρ.map (fun u => c * u)) := fun ρ _ c =>
      (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2
        inferInstance
    rcases hP with hP | hP
    · exact h1 (h _ fun i => ⟨prob μ (a i), hP μ (a i) hμ hμd (ha i)⟩)
    · exact h2 (h _ fun i => ⟨prob ν (a i), hP ν (a i) hν hνi (ha i)⟩)
  · rintro ⟨σ, rfl⟩ F hF
    exact permutation_inclusion σ F fun i => (hF i).1

/-! ### Scaling preserves the density classes -/

lemma scale_withDensity {f : ℝ → ℝ≥0∞} (hf : Measurable f) {c : ℝ} (hc : 0 < c) :
    (volume.withDensity f).map (fun u => c * u)
      = volume.withDensity (fun x => ENNReal.ofReal c⁻¹ * f (x / c)) := by
  have hm : Measurable fun u : ℝ => c * u := by fun_prop
  have hg : Measurable fun x : ℝ => f (x / c) := hf.comp (by fun_prop)
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    lintegral_const_mul _ hg]
  have h1 : ∫⁻ x in s, f (x / c) ∂(Measure.map (fun u => c * u) volume)
      = ∫⁻ u in (fun u => c * u) ⁻¹' s, f (c * u / c) :=
    setLIntegral_map hs hg hm
  have h2 : Measure.map (fun u => c * u) (volume : Measure ℝ) = ENNReal.ofReal c⁻¹ • volume := by
    have := Real.map_volume_mul_left hc.ne'
    rwa [abs_of_pos (inv_pos.2 hc)] at this
  rw [h2, Measure.restrict_smul, lintegral_smul_measure] at h1
  have h3 : ∀ u : ℝ, c * u / c = u := fun u => mul_div_cancel_left₀ _ hc.ne'
  simp only [h3, smul_eq_mul] at h1
  exact h1.symm

lemma strictDec_scale {μ : Measure ℝ} (h : StrictDecDensity μ) {c : ℝ} (hc : 0 < c) :
    StrictDecDensity (μ.map (fun u => c * u)) := by
  obtain ⟨l, r, hlr, f, hf, hμ, hm, h0⟩ := h
  have hmem : ∀ x, x ∈ Icc (c * l) (c * r) → x / c ∈ Icc l r := by
    intro x hx
    exact ⟨by rw [le_div_iff₀ hc, mul_comm]; exact hx.1,
      by rw [div_le_iff₀ hc, mul_comm]; exact hx.2⟩
  refine ⟨c * l, c * r, mul_lt_mul_of_pos_left hlr hc,
    fun x => ENNReal.ofReal c⁻¹ * f (x / c), (hf.comp (by fun_prop)).const_mul _, ?_, ?_, ?_⟩
  · rw [hμ, scale_withDensity hf hc]
  · intro x hx y hy hxy
    refine ENNReal.mul_lt_mul_right (by simpa using hc) ENNReal.ofReal_ne_top ?_
    exact hm (hmem x hx) (hmem y hy) (div_lt_div_of_pos_right hxy hc)
  · intro x hx
    have : x / c ∉ Icc l r := fun h => hx
      ⟨by have := h.1; rwa [le_div_iff₀ hc, mul_comm] at this,
       by have := h.2; rwa [div_le_iff₀ hc, mul_comm] at this⟩
    simp [h0 _ this]

lemma strictInc_scale {μ : Measure ℝ} (h : StrictIncDensity μ) {c : ℝ} (hc : 0 < c) :
    StrictIncDensity (μ.map (fun u => c * u)) := by
  obtain ⟨l, r, hlr, f, hf, hμ, hm, h0⟩ := h
  have hmem : ∀ x, x ∈ Icc (c * l) (c * r) → x / c ∈ Icc l r := by
    intro x hx
    exact ⟨by rw [le_div_iff₀ hc, mul_comm]; exact hx.1,
      by rw [div_le_iff₀ hc, mul_comm]; exact hx.2⟩
  refine ⟨c * l, c * r, mul_lt_mul_of_pos_left hlr hc,
    fun x => ENNReal.ofReal c⁻¹ * f (x / c), (hf.comp (by fun_prop)).const_mul _, ?_, ?_, ?_⟩
  · rw [hμ, scale_withDensity hf hc]
  · intro x hx y hy hxy
    refine ENNReal.mul_lt_mul_right (by simpa using hc) ENNReal.ofReal_ne_top ?_
    exact hm (hmem x hx) (hmem y hy) (div_lt_div_of_pos_right hxy hc)
  · intro x hx
    have : x / c ∉ Icc l r := fun h => hx
      ⟨by have := h.1; rwa [le_div_iff₀ hc, mul_comm] at this,
       by have := h.2; rwa [div_le_iff₀ hc, mul_comm] at this⟩
    simp [h0 _ this]

/-- The classification for the class `M_D` of the paper (non-increasing densities). -/
theorem classification_decreasing (hn : 2 ≤ n) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hΛ : Λ ∈ doublyStochastic ℝ (Fin n)) :
    (∀ F : Fin n → Measure ℝ, (∀ i, IsProbabilityMeasure (F i) ∧ DecDensity (F i)) →
        D F ⊆ D (quantileMix Λ F)) ↔ ∃ σ : Equiv.Perm (Fin n), Λ = σ.permMatrix ℝ :=
  classification_of hn Λ hΛ _ (Or.inl fun _ _ _ h ha => (strictDec_scale h ha).dec)

/-- The same for strictly decreasing densities. -/
theorem classification_strictly_decreasing (hn : 2 ≤ n) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hΛ : Λ ∈ doublyStochastic ℝ (Fin n)) :
    (∀ F : Fin n → Measure ℝ, (∀ i, IsProbabilityMeasure (F i) ∧ StrictDecDensity (F i)) →
        D F ⊆ D (quantileMix Λ F)) ↔ ∃ σ : Equiv.Perm (Fin n), Λ = σ.permMatrix ℝ :=
  classification_of hn Λ hΛ _ (Or.inl fun _ _ _ h ha => strictDec_scale h ha)

/-- The classification for the class `M_I` of the paper (non-decreasing densities). -/
theorem classification_increasing (hn : 2 ≤ n) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hΛ : Λ ∈ doublyStochastic ℝ (Fin n)) :
    (∀ F : Fin n → Measure ℝ, (∀ i, IsProbabilityMeasure (F i) ∧ IncDensity (F i)) →
        D F ⊆ D (quantileMix Λ F)) ↔ ∃ σ : Equiv.Perm (Fin n), Λ = σ.permMatrix ℝ :=
  classification_of hn Λ hΛ _ (Or.inr fun _ _ _ h ha => (strictInc_scale h ha).inc)

/-! ### Non-vacuity -/

/-- `n = 2` and the matrix with all entries `1/2`: a doubly stochastic non-permutation. -/
noncomputable def half : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1 / 2

lemma half_ds : half ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> simp [half]

lemma half_not_perm (σ : Equiv.Perm (Fin 2)) : half ≠ σ.permMatrix ℝ := by
  intro h
  have := congrFun (congrFun h 0) (σ 0)
  rw [permMatrix_entry] at this
  simp [half] at this

example : ¬ ∀ F : Fin 2 → Measure ℝ,
    (∀ i, IsProbabilityMeasure (F i) ∧ StrictDecDensity (F i)) →
      D F ⊆ D (quantileMix half F) := by
  rw [classification_strictly_decreasing le_rfl half half_ds]
  rintro ⟨σ, h⟩
  exact half_not_perm σ h

/-- The explicit instance: column bound `m = 1/2`, `ε = 1/128`, `a = (2, 1)`. -/
example : ¬ D (fun i : Fin 2 => (G 2 (1/128) (1/128)).map
      (fun u => (1 + (Pi.single 0 1 : Fin 2 → ℝ) i) * u))
    ⊆ D (fun i => (G 2 (1/128) (1/128)).map
      (fun u => (half *ᵥ fun i => 1 + (Pi.single 0 1 : Fin 2 → ℝ) i) i * u)) :=
  separation le_rfl half half_ds 0 (m := 1/2) (by norm_num) (by norm_num)
    (fun i => by simp [half]) (by norm_num)

/-- The left aggregation set of that instance is nonempty. -/
example : (D (fun i : Fin 2 => (G 2 (1/128) (1/128)).map
    (fun u => (1 + (Pi.single 0 1 : Fin 2 → ℝ) i) * u))).Nonempty :=
  ⟨_, gcoupling _ (1/128) (1/128),
    gcoupling_prob (by norm_num) _ (by norm_num) (by norm_num) (by norm_num),
    gcoupling_marginal (by norm_num) _ (by norm_num), rfl⟩

example : IsProbabilityMeasure (G 2 (1/128) (1/128)) :=
  G_prob (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end QuantileClassification

#print axioms QuantileClassification.counterexample
#print axioms QuantileClassification.classification_of
#print axioms QuantileClassification.classification_decreasing
#print axioms QuantileClassification.classification_strictly_decreasing
#print axioms QuantileClassification.classification_increasing
