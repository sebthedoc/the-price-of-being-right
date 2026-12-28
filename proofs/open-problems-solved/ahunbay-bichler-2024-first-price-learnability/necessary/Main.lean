import Mathlib

/-! # Theorem 2 in Lean 4 (first-price auction, `N = k+1` identical bidders)

This file is self-contained: it holds the model and the results of B73/B81 (namespaces `B73`,
`B81N`) followed by the new part (namespace `B88`, from the heading "Theorem 2" on).
Main results: `B88.theorem_two`, `B88.theorem_two_C1`, `B88.corollary`. -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace B73
/-- Law of a type: uniform on (0,1). -/
noncomputable def τ : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure τ := ⟨by simp [τ]⟩

lemma τ_Iic {y : ℝ} (hy : 0 < y) : τ (Iic y) = ENNReal.ofReal (min y 1) := by
  unfold τ
  rw [Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge y 1 with h | h
  · have : Iic y ∩ Ioo (0:ℝ) 1 = Ioc 0 y := by
      ext a; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_le_of_lt h2 h⟩
    rw [this, Real.volume_Ioc, min_eq_left h.le, sub_zero]
  · have : Iic y ∩ Ioo (0:ℝ) 1 = Ioo 0 1 := by
      ext a; simp only [mem_inter_iff, mem_Iic, mem_Ioo]
      constructor
      · rintro ⟨_, h2⟩; exact h2
      · intro h2; exact ⟨le_trans h2.2.le h, h2⟩
    rw [this, Real.volume_Ioo, min_eq_right h, sub_zero]

lemma τ_ae_mem : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo



variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]

/-- Common-signal play with an arbitrary tie rule.  `B i (s, type, own randomness)` is the bid. -/
structure Play (k : ℕ) (S R : Type*) [MeasurableSpace S] [MeasurableSpace R] where
  B : Fin (k+1) → S × (ℝ × R) → ℝ
  hBm : ∀ i, Measurable (B i)
  hB0 : ∀ i y, 0 ≤ B i y
  q : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → ℝ
  hqm : ∀ i, Measurable (q i)
  hq0 : ∀ i ω, 0 ≤ q i ω
  hq1 : ∀ ω, ∑ i, q i ω = 1
  hqw : ∀ i ω, q i ω ≠ 0 → ∀ j, B j (ω.1, ω.2 j) ≤ B i (ω.1, ω.2 i)

variable (G : Play k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- Law of (type, own randomness) of one bidder. -/
noncomputable def ν : Measure (ℝ × R) := τ.prod ρ
instance : IsProbabilityMeasure (ν ρ) := by unfold ν; infer_instance
noncomputable def π (k : ℕ) : Measure (Fin (k+1) → ℝ × R) := Measure.pi fun _ => ν ρ
instance : IsProbabilityMeasure (π ρ k) := by unfold π; infer_instance
noncomputable def μ (k : ℕ) : Measure (S × (Fin (k+1) → ℝ × R)) := σ.prod (π ρ k)
instance : IsProbabilityMeasure (μ σ ρ k) := by unfold μ; infer_instance

namespace Play

def b (i : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)) : ℝ := G.B i (ω.1, ω.2 i)
/-- Highest bid. -/
noncomputable def p (ω : S × (Fin (k+1) → ℝ × R)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => G.b i ω)

lemma others_nonempty (hk : 1 ≤ k) (i : Fin (k+1)) : (Finset.univ.erase i).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega

/-- Highest bid of the others. -/
noncomputable def M (hk : 1 ≤ k) (i : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)) : ℝ :=
  (Finset.univ.erase i).sup' (others_nonempty hk i) (fun j => G.b j ω)

noncomputable def H (hk : 1 ≤ k) (i : Fin (k+1)) (d : ℝ) : ℝ :=
  (μ σ ρ k).real {ω | G.M hk i ω < d}

lemma bm (i) : Measurable (G.b i) :=
  (G.hBm i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
lemma b0 (i ω) : 0 ≤ G.b i ω := G.hB0 _ _
lemma b_le_p (i ω) : G.b i ω ≤ G.p ω := Finset.le_sup' (fun i => G.b i ω) (Finset.mem_univ i)
lemma p0 (ω) : 0 ≤ G.p ω := (G.b0 0 ω).trans (G.b_le_p 0 ω)
lemma pm : Measurable G.p := by
  have := Finset.measurable_sup' (s := Finset.univ) Finset.univ_nonempty (f := fun i => G.b i)
    (fun i _ => G.bm i)
  unfold p; convert this using 1; funext ω; rw [Finset.sup'_apply]
lemma Mm (hk : 1 ≤ k) (i) : Measurable (G.M hk i) := by
  have := Finset.measurable_sup' (others_nonempty hk i) (f := fun j => G.b j) (fun j _ => G.bm j)
  unfold M; convert this using 1; funext ω; rw [Finset.sup'_apply]
lemma M0 (hk : 1 ≤ k) (i ω) : 0 ≤ G.M hk i ω := by
  obtain ⟨j, hj⟩ := others_nonempty hk i
  exact (G.b0 j ω).trans (Finset.le_sup' (fun j => G.b j ω) hj)
lemma M_le_p (hk : 1 ≤ k) (i ω) : G.M hk i ω ≤ G.p ω :=
  Finset.sup'_le _ _ (fun j _ => G.b_le_p j ω)
lemma q_le_one (i ω) : G.q i ω ≤ 1 :=
  G.hq1 ω ▸ Finset.single_le_sum (fun j _ => G.hq0 j ω) (Finset.mem_univ i)
lemma q_b (i ω) : G.q i ω * G.b i ω = G.q i ω * G.p ω := by
  by_cases h : G.q i ω = 0
  · simp [h]
  · have : G.p ω = G.b i ω :=
      le_antisymm (Finset.sup'_le _ _ (fun j _ => G.hqw i ω h j)) (G.b_le_p i ω)
    rw [this]

end Play

/-! ### Largest type -/

/-- Largest type in a non-empty group `J`. -/
noncomputable def tm {J : Finset (Fin (k+1))} (hJ : J.Nonempty) (x : Fin (k+1) → ℝ × R) : ℝ :=
  J.sup' hJ (fun j => (x j).1)

lemma tm_meas {J : Finset (Fin (k+1))} (hJ : J.Nonempty) :
    Measurable (tm hJ : (Fin (k+1) → ℝ × R) → ℝ) := by
  have := Finset.measurable_sup' (δ := Fin (k+1) → ℝ × R) hJ (f := fun j x => (x j).1)
    (fun j _ => measurable_fst.comp (measurable_pi_apply j))
  unfold tm; convert this using 1; funext x; rw [Finset.sup'_apply]

lemma types_ae : ∀ᵐ x ∂(π ρ k), ∀ i, (x i).1 ∈ Ioo (0:ℝ) 1 := by
  rw [ae_all_iff]; intro i
  have h1 : ∀ᵐ y ∂(ν ρ), y.1 ∈ Ioo (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := ρ)).ae τ_ae_mem
  exact (measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) i).quasiMeasurePreserving.ae h1

lemma ν_fst_le {y : ℝ} (hy : 0 < y) : ν ρ {z | z.1 ≤ y} = ENNReal.ofReal (min y 1) := by
  have : {z : ℝ × R | z.1 ≤ y} = Iic y ×ˢ univ := by ext z; simp
  rw [this, ν, Measure.prod_prod, measure_univ, mul_one, τ_Iic hy]


variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
variable (hk : 1 ≤ k)

lemma layer (m : S × (Fin (k+1) → ℝ × R) → ℝ) (hm : Measurable m)
    (w : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞) (hw : Measurable w) :
    Measurable (fun sz : S × ℝ => ∫⁻ x, {x | sz.2 ≤ m (sz.1, x)}.indicator
      (fun x => w (sz.1, x)) x ∂(π ρ k)) ∧
    ∫⁻ sz, (∫⁻ x, {x | sz.2 ≤ m (sz.1, x)}.indicator (fun x => w (sz.1, x)) x ∂(π ρ k))
        ∂(σ.prod (volume.restrict (Ioi 0)))
      = ∫⁻ ω, w ω * ENNReal.ofReal (m ω) ∂(μ σ ρ k) := by
  have hF : Measurable (fun a : (S × ℝ) × (Fin (k+1) → ℝ × R) =>
      {x | a.1.2 ≤ m (a.1.1, x)}.indicator (fun x => w (a.1.1, x)) a.2) := by
    have e : (fun a : (S × ℝ) × (Fin (k+1) → ℝ × R) =>
        {x | a.1.2 ≤ m (a.1.1, x)}.indicator (fun x => w (a.1.1, x)) a.2)
        = {a : (S × ℝ) × (Fin (k+1) → ℝ × R) | a.1.2 ≤ m (a.1.1, a.2)}.indicator
            (fun a => w (a.1.1, a.2)) := by
      funext a; rfl
    rw [e]
    have h1 : Measurable (fun a : (S × ℝ) × (Fin (k+1) → ℝ × R) => (a.1.1, a.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact (hw.comp h1).indicator
      (measurableSet_le (measurable_snd.comp measurable_fst) (hm.comp h1))
  have h1 := Measurable.lintegral_prod_right' (ν := π ρ k) hF
  refine ⟨h1, ?_⟩
  rw [lintegral_prod _ h1.aemeasurable, μ, lintegral_prod _ (hw.fun_mul hm.ennreal_ofReal).aemeasurable]
  refine lintegral_congr (fun s => ?_)
  have h2 : Measurable (Function.uncurry fun (z : ℝ) (x : Fin (k+1) → ℝ × R) =>
      {x | z ≤ m (s, x)}.indicator (fun x => w (s, x)) x) :=
    hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap h2.aemeasurable]
  refine lintegral_congr (fun x => ?_)
  have e : ∀ z, {x | z ≤ m (s, x)}.indicator (fun x => w (s, x)) x
      = (Iic (m (s, x))).indicator (fun _ => w (s, x)) z := by
    intro z
    by_cases h : z ≤ m (s, x)
    · rw [indicator_of_mem (show x ∈ {x | z ≤ m (s, x)} from h),
        indicator_of_mem (show z ∈ Iic (m (s, x)) from h)]
    · rw [indicator_of_notMem (show x ∉ {x | z ≤ m (s, x)} from h),
        indicator_of_notMem (show z ∉ Iic (m (s, x)) from h)]
  simp only [e]
  have e2 : Iic (m (s, x)) ∩ Ioi 0 = Ioc 0 (m (s, x)) := by
    rw [inter_comm, Ioi_inter_Iic]
  rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, e2,
    Real.volume_Ioc, sub_zero]


def upd (i : Fin (k+1)) (t : ℝ) (ω : S × (Fin (k+1) → ℝ × R)) : S × (Fin (k+1) → ℝ × R) :=
  (ω.1, Function.update ω.2 i (t, (ω.2 i).2))

lemma upd_meas (i : Fin (k+1)) :
    Measurable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) => upd i w.1 w.2) := by
  refine (measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval (fun j => ?_))
  have hx : ∀ j, Measurable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) => w.2.2 j) :=
    fun j => (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  by_cases h : j = i
  · subst h
    simp only [Function.update_self]
    exact measurable_fst.prodMk (measurable_snd.comp (hx j))
  · simp only [Function.update_of_ne h]; exact hx j

lemma pi_resample (i : Fin (k+1)) :
    MeasurePreserving (fun w : ℝ × (Fin (k+1) → ℝ × R) =>
      Function.update w.2 i (w.1, (w.2 i).2)) (τ.prod (π ρ k)) (π ρ k) := by
  have hm : Measurable (fun w : ℝ × (Fin (k+1) → ℝ × R) =>
      Function.update w.2 i (w.1, (w.2 i).2)) := by
    refine Measurable.of_eval (fun j => ?_)
    have hx : ∀ j, Measurable (fun w : ℝ × (Fin (k+1) → ℝ × R) => w.2 j) :=
      fun j => (measurable_pi_apply j).comp measurable_snd
    by_cases h : j = i
    · subst h
      simp only [Function.update_self]
      exact measurable_fst.prodMk (measurable_snd.comp (hx j))
    · simp only [Function.update_of_ne h]; exact hx j
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq (μ := fun _ : Fin (k+1) => ν ρ) (fun A hA => ?_)).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA), Measure.prod_apply
    (hm (MeasurableSet.univ_pi hA))]
  have hsec : ∀ t : ℝ, Prod.mk t ⁻¹' ((fun w : ℝ × (Fin (k+1) → ℝ × R) =>
      Function.update w.2 i (w.1, (w.2 i).2)) ⁻¹' univ.pi A)
      = univ.pi (Function.update A i {y | (t, y.2) ∈ A i}) := by
    intro t; ext x
    simp only [mem_preimage, mem_univ_pi]
    refine forall_congr' (fun j => ?_)
    by_cases h : j = i
    · subst h; simp only [Function.update_self]; rfl
    · simp only [Function.update_of_ne h]
  have hval : ∀ t : ℝ, π ρ k (univ.pi (Function.update A i {y | (t, y.2) ∈ A i}))
      = ρ (Prod.mk t ⁻¹' A i) * ∏ j ∈ Finset.univ.erase i, ν ρ (A j) := by
    intro t
    rw [π, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · have : {y : ℝ × R | (t, y.2) ∈ A i} = univ ×ˢ (Prod.mk t ⁻¹' A i) := by
        ext y; simp
      rw [Function.update_self, this, ν, Measure.prod_prod, measure_univ, one_mul]
    · exact Finset.prod_congr rfl (fun j hj => by
        rw [Function.update_of_ne (Finset.mem_erase.1 hj).1])
  simp only [hsec, hval]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left (hA i)),
    ← Measure.prod_apply (hA i), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rfl

lemma fubini_type (i : Fin (k+1)) (f : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞) (hf : Measurable f)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, f ω * g ((ω.2 i).1) ∂(μ σ ρ k) = ∫⁻ t, g t * (∫⁻ ω, f (upd i t ω) ∂(μ σ ρ k)) ∂τ := by
  set F : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun ω => f ω * g ((ω.2 i).1) with hF
  have hFm : Measurable F :=
    hf.mul (hg.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))
  have hFu : Measurable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) => F (upd i w.1 w.2)) :=
    hFm.comp (upd_meas i)
  have key : ∫⁻ t, ∫⁻ ω, F (upd i t ω) ∂(μ σ ρ k) ∂τ = ∫⁻ ω, F ω ∂(μ σ ρ k) := by
    have h1 : ∀ t, ∫⁻ ω, F (upd i t ω) ∂(μ σ ρ k)
        = ∫⁻ s, ∫⁻ x, F (s, Function.update x i (t, (x i).2)) ∂(π ρ k) ∂σ := by
      intro t
      rw [μ, lintegral_prod (fun ω => F (upd i t ω))
        (hFu.comp (measurable_prodMk_left (x := t))).aemeasurable]
      rfl
    have hsw : Measurable (Function.uncurry fun (t : ℝ) (s : S) =>
        ∫⁻ x, F (s, Function.update x i (t, (x i).2)) ∂(π ρ k)) := by
      have : Measurable (fun a : (ℝ × S) × (Fin (k+1) → ℝ × R) =>
          F (upd i a.1.1 (a.1.2, a.2))) :=
        hFu.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact this.lintegral_prod_right'
    simp only [h1]
    rw [lintegral_lintegral_swap hsw.aemeasurable, μ, lintegral_prod F hFm.aemeasurable]
    refine lintegral_congr (fun s => ?_)
    have hs : Measurable (fun x => F (s, x)) := hFm.comp measurable_prodMk_left
    have h2 := (pi_resample ρ i).lintegral_comp hs
    rw [lintegral_prod (fun w : ℝ × (Fin (k+1) → ℝ × R) =>
      F (s, Function.update w.2 i (w.1, (w.2 i).2)))
      (hs.comp (pi_resample ρ i).measurable).aemeasurable] at h2
    exact h2
  rw [← key]
  refine lintegral_congr (fun t => ?_)
  have hm : Measurable (fun ω => f (upd i t ω)) :=
    hf.comp ((upd_meas i).comp (measurable_prodMk_left (x := t)))
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr (fun ω => ?_)
  simp only [hF, upd, Function.update_self, mul_comm]

/-! ### Law of the largest type in a group -/

lemma tm_law {J : Finset (Fin (k+1))} (hJ : J.Nonempty) :
    Measure.map (tm hJ) (π ρ k)
      = τ.withDensity (fun t => ENNReal.ofReal ((J.card:ℝ) * t^(J.card-1))) := by
  have hn : J.card - 1 + 1 = J.card := Nat.sub_add_cancel hJ.card_pos
  have : IsProbabilityMeasure (Measure.map (tm hJ) (π ρ k)) :=
    ⟨by rw [Measure.map_apply (tm_meas hJ) .univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ (fun y => ?_)
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal ((J.card:ℝ) * t^(J.card-1))) :=
    ((measurable_id.pow_const _).const_mul _).ennreal_ofReal
  have hL : Measure.map (tm hJ) (π ρ k) (Iic y) = ν ρ {z | z.1 ≤ y} ^ J.card := by
    rw [Measure.map_apply (tm_meas hJ) measurableSet_Iic]
    have : tm hJ ⁻¹' Iic y = univ.pi (fun j => if j ∈ J then {z : ℝ × R | z.1 ≤ y} else univ) := by
      ext x
      simp only [mem_preimage, mem_Iic, tm, Finset.sup'_le_iff, mem_univ_pi]
      constructor
      · intro h j; split
        · exact h j ‹_›
        · trivial
      · intro h j hj; have := h j; rwa [if_pos hj] at this
    rw [this, π, Measure.pi_pi,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ J),
      Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_eq_one (s := Finset.univ.filter (· ∉ J)), mul_one, ← Finset.prod_const]
    · exact Finset.prod_congr rfl (fun j hj => by rw [if_pos hj])
    · intro j hj
      rw [if_neg (Finset.mem_filter.1 hj).2, measure_univ]
  rw [hL, withDensity_apply _ measurableSet_Iic, τ, Measure.restrict_restrict measurableSet_Iic]
  rcases le_or_gt y 0 with hy | hy
  · have h1 : Iic y ∩ Ioo (0:ℝ) 1 = ∅ := by
      ext a; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro h h'; exact absurd h' (not_lt.2 (h.trans hy))
    have h2 : ν ρ {z | z.1 ≤ y} = 0 := by
      have : {z : ℝ × R | z.1 ≤ y} = Iic y ×ˢ univ := by ext z; simp
      rw [this, ν, Measure.prod_prod, τ, Measure.restrict_apply measurableSet_Iic, h1,
        measure_empty, zero_mul]
    rw [h1, h2, zero_pow hJ.card_pos.ne', Measure.restrict_empty, lintegral_zero_measure]
  · have h1 : volume.restrict (Iic y ∩ Ioo (0:ℝ) 1) = volume.restrict (Ioc 0 (min y 1)) := by
      have e : Iic y ∩ Ioc (0:ℝ) 1 = Ioc 0 (min y 1) := by
        ext a; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
      rw [← e, ← Measure.restrict_restrict measurableSet_Iic, restrict_Ioo_eq_restrict_Ioc,
        Measure.restrict_restrict measurableSet_Iic]
    have h0 : 0 ≤ min y 1 := le_min hy.le zero_le_one
    have hc : Continuous (fun t : ℝ => (J.card:ℝ) * t^(J.card-1)) := by fun_prop
    rw [h1, ν_fst_le ρ hy, ← ofReal_integral_eq_lintegral_ofReal
      hc.integrableOn_Ioc ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall
        (fun t ht => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _)))),
      ← intervalIntegral.integral_of_le h0, intervalIntegral.integral_const_mul, integral_pow, hn,
      zero_pow hJ.card_pos.ne', sub_zero, ← ENNReal.ofReal_pow h0]
    congr 1
    have e : ((J.card - 1 : ℕ):ℝ) + 1 = (J.card:ℝ) := by exact_mod_cast hn
    rw [e, mul_div_cancel₀]
    exact_mod_cast hJ.card_pos.ne'

/-! ## 5. The value function and the usual equilibrium bid -/

/-- Hypotheses on the quantile function of the values.  No continuity is assumed. -/
structure Value (v : ℝ → ℝ) : Prop where
  meas : Measurable v
  nonneg : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ v t
  ratio : MonotoneOn (fun t => v t / t) (Ioo 0 1)
  int : IntegrableOn v (Ioo 0 1)
  nontriv : ∃ t ∈ Ioo (0:ℝ) 1, 0 < v t

/-- `t0 = sup {t : v t = 0}` (0 if there is no such type). -/
noncomputable def t0 (v : ℝ → ℝ) : ℝ := sSup (insert 0 {t | t ∈ Ioo (0:ℝ) 1 ∧ v t = 0})

noncomputable def beta (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  k / t^k * ∫ r in Ioo 0 t, r^(k-1) * v r

/-- `beta'`. -/
noncomputable def gg (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := k / t * (v t - beta v k t)

namespace Value
variable {v : ℝ → ℝ} (hv : Value v)
include hv

lemma mono : MonotoneOn v (Ioo 0 1) := by
  intro a ha b hb hab
  have h := hv.ratio ha hb hab
  simp only at h
  have h1 : v a / a * b ≤ v b := (le_div_iff₀ hb.1).1 h
  refine le_trans ?_ h1
  have := div_nonneg (hv.nonneg a ha) ha.1.le
  calc v a = v a / a * a := by rw [div_mul_cancel₀ _ ha.1.ne']
    _ ≤ v a / a * b := mul_le_mul_of_nonneg_left hab this

lemma t0_bdd : BddAbove (insert 0 {t | t ∈ Ioo (0:ℝ) 1 ∧ v t = 0}) :=
  BddAbove.insert 0 ⟨1, fun _ h => h.1.2.le⟩

lemma t0_nonneg : 0 ≤ t0 v := le_csSup hv.t0_bdd (mem_insert _ _)

lemma t0_lt_one : t0 v < 1 := by
  obtain ⟨c, hc, hvc⟩ := hv.nontriv
  refine lt_of_le_of_lt (csSup_le (insert_nonempty _ _) ?_) hc.2
  rintro x (rfl | ⟨hx, hvx⟩)
  · exact hc.1.le
  · refine le_of_not_gt fun h => ?_
    have := hv.mono hc hx h.le
    linarith

lemma pos_above {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h : t0 v < t) : 0 < v t := by
  refine lt_of_le_of_ne (hv.nonneg t ht) fun e => ?_
  exact absurd (le_csSup hv.t0_bdd (mem_insert_of_mem _ ⟨ht, e.symm⟩)) (not_le.2 h)

lemma zero_below {t : ℝ} (ht : 0 < t) (h : t < t0 v) : v t = 0 := by
  obtain ⟨x, hx, htx⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) h
  rcases hx with rfl | ⟨hx, hvx⟩
  · exact absurd htx (not_lt.2 ht.le)
  have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ht, htx.trans hx.2⟩
  exact le_antisymm (hvx ▸ hv.mono htI hx htx.le) (hv.nonneg t htI)

lemma strict : StrictMonoOn v (Ioo (t0 v) 1) := by
  intro a ha b hb hab
  have haI : a ∈ Ioo (0:ℝ) 1 := ⟨hv.t0_nonneg.trans_lt ha.1, ha.2⟩
  have hbI : b ∈ Ioo (0:ℝ) 1 := ⟨hv.t0_nonneg.trans_lt hb.1, hb.2⟩
  have h := hv.ratio haI hbI hab.le
  simp only at h
  have h1 : v a / a * b ≤ v b := (le_div_iff₀ hbI.1).1 h
  refine lt_of_lt_of_le ?_ h1
  have := div_pos (hv.pos_above haI ha.1) haI.1
  calc v a = v a / a * a := by rw [div_mul_cancel₀ _ haI.1.ne']
    _ < v a / a * b := mul_lt_mul_of_pos_left hab this

lemma divint : IntegrableOn (fun t => v t / t) (Ioo 0 1) := by
  have h12 : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hb : IntegrableOn (fun t => 2 * v (1/2) + 2 * v t) (Ioo 0 1) :=
    (integrableOn_const (by simp)).add (hv.int.const_mul 2)
  refine Integrable.mono' hb (hv.meas.div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall (fun t ht => ?_))
  have hvt := hv.nonneg t ht
  have hvh := hv.nonneg _ h12
  rw [Real.norm_of_nonneg (div_nonneg hvt ht.1.le)]
  rcases le_total t (1/2) with h | h
  · have := hv.ratio ht h12 h
    simp only at this
    have e : v (1/2) / (1/2) = 2 * v (1/2) := by ring
    linarith
  · have : v t / t ≤ 2 * v t := by
      rw [div_le_iff₀ ht.1]; nlinarith
    linarith

lemma wint {k : ℕ} : IntegrableOn (fun r => r^(k-1) * v r) (Ioo 0 1) := by
  refine Integrable.mono' hv.int
    ((measurable_id.pow_const _).mul hv.meas).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall (fun t ht => ?_))
  have hvt := hv.nonneg t ht
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) hvt)]
  exact mul_le_of_le_one_left hvt (pow_le_one₀ ht.1.le ht.2.le)

end Value

lemma integral_Ioo_pow {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a ≤ b) :
    ∫ r in Ioo a b, (k:ℝ) * r^(k-1) = b^k - a^k := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, integral_pow]
  have h : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have e : ((k - 1 : ℕ):ℝ) + 1 = (k:ℝ) := by exact_mod_cast h
  rw [h, e, mul_div_cancel₀]
  have : (0:ℝ) < k := by exact_mod_cast hk
  exact this.ne'

namespace Value
variable {v : ℝ → ℝ} (hv : Value v)
include hv hk

lemma integrableOn_w {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    IntegrableOn (fun r => r^(k-1) * v r) (Ioo a b) :=
  hv.wint.mono_set (Ioo_subset_Ioo ha hb)

/-- Bounds for `k ∫_a^b r^(k-1) v`. -/
lemma block {a b lo hi : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hlo : ∀ r ∈ Ioo a b, lo ≤ v r) (hhi : ∀ r ∈ Ioo a b, v r ≤ hi) :
    lo * (b^k - a^k) ≤ (k:ℝ) * ∫ r in Ioo a b, r^(k-1) * v r ∧
    (k:ℝ) * ∫ r in Ioo a b, r^(k-1) * v r ≤ hi * (b^k - a^k) := by
  have hi1 := hv.integrableOn_w hk ha hb
  have hc : ∀ c : ℝ, IntegrableOn (fun r : ℝ => (k:ℝ) * r^(k-1) * c) (Ioo a b) := fun c => by
    have : Continuous (fun r : ℝ => (k:ℝ) * r^(k-1) * c) := by fun_prop
    exact this.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have e : ∀ c : ℝ, c * (b^k - a^k) = ∫ r in Ioo a b, (k:ℝ) * r^(k-1) * c := by
    intro c
    rw [integral_mul_const, integral_Ioo_pow hk hab, mul_comm]
  rw [← integral_const_mul, e, e]
  constructor
  · refine setIntegral_mono_on (hc lo) (hi1.const_mul _) measurableSet_Ioo (fun r hr => ?_)
    have h0 : 0 ≤ (k:ℝ) * r^(k-1) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (lt_of_le_of_lt ha hr.1).le _)
    rw [mul_assoc (k:ℝ)]
    have := mul_le_mul_of_nonneg_left (hlo r hr) (pow_nonneg (lt_of_le_of_lt ha hr.1).le (k-1))
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  · refine setIntegral_mono_on (hi1.const_mul _) (hc hi) measurableSet_Ioo (fun r hr => ?_)
    rw [mul_assoc (k:ℝ)]
    have := mul_le_mul_of_nonneg_left (hhi r hr) (pow_nonneg (lt_of_le_of_lt ha hr.1).le (k-1))
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

lemma beta_mul {t : ℝ} (ht : 0 < t) :
    t^k * beta v k t = (k:ℝ) * ∫ r in Ioo 0 t, r^(k-1) * v r := by
  unfold beta; field_simp

lemma beta_nonneg {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ beta v k t := by
  refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _))
    (setIntegral_nonneg measurableSet_Ioo (fun r hr => ?_))
  exact mul_nonneg (pow_nonneg hr.1.le _) (hv.nonneg r ⟨hr.1, lt_of_lt_of_le hr.2 ht1⟩)

lemma beta_le {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : beta v k t ≤ v t := by
  have htk : 0 < t^k := pow_pos ht.1 _
  have h := (hv.block hk (a := 0) (b := t) (lo := 0) (hi := v t) le_rfl ht.1.le ht.2.le
    (fun r hr => hv.nonneg r ⟨hr.1, hr.2.trans ht.2⟩)
    (fun r hr => hv.mono ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2.le)).2
  rw [zero_pow (by omega : k ≠ 0), sub_zero, ← hv.beta_mul hk ht.1, mul_comm (v t)] at h
  exact le_of_mul_le_mul_left h htk

lemma beta_lt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h0 : t0 v < t) : beta v k t < v t := by
  have htk : 0 < t^k := pow_pos ht.1 _
  set m := (t0 v + t)/2 with hm
  have hm0t : t0 v < m := by rw [hm]; linarith
  have hm0 : 0 < m := hv.t0_nonneg.trans_lt hm0t
  have hmt : m < t := by rw [hm]; linarith
  have hmI : m ∈ Ioo (0:ℝ) 1 := ⟨hm0, hmt.trans ht.2⟩
  have h1 := (hv.block hk (a := 0) (b := m) (lo := 0) (hi := v m) le_rfl hm0.le (by
    exact hmI.2.le) (fun r hr => hv.nonneg r ⟨hr.1, hr.2.trans hmI.2⟩)
    (fun r hr => hv.mono ⟨hr.1, hr.2.trans hmI.2⟩ hmI hr.2.le)).2
  have h2 := (hv.block hk (a := m) (b := t) (lo := 0) (hi := v t) hm0.le hmt.le ht.2.le
    (fun r hr => hv.nonneg r ⟨hm0.trans hr.1, hr.2.trans ht.2⟩)
    (fun r hr => hv.mono ⟨hm0.trans hr.1, hr.2.trans ht.2⟩ ht hr.2.le)).2
  have hsplit : ∫ r in Ioo 0 t, r^(k-1) * v r
      = (∫ r in Ioo 0 m, r^(k-1) * v r) + ∫ r in Ioo m t, r^(k-1) * v r := by
    have i1 := hv.integrableOn_w hk (a := 0) (b := m) le_rfl hmI.2.le
    have i2 := hv.integrableOn_w hk (a := m) (b := t) hm0.le ht.2.le
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo (x := 0) (y := m),
      ← integral_Ioc_eq_integral_Ioo (x := m), ← Ioc_union_Ioc_eq_Ioc hm0.le hmt.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((integrableOn_Ioc_iff_integrableOn_Ioo).2 i1)
        ((integrableOn_Ioc_iff_integrableOn_Ioo).2 i2)]
  have hlt : v m * (m^k - 0^k) < v t * (m^k - 0^k) := by
    rw [zero_pow (by omega : k ≠ 0), sub_zero]
    exact mul_lt_mul_of_pos_right (hv.strict ⟨hm0t, hmI.2⟩ ⟨h0, ht.2⟩ hmt) (pow_pos hm0 _)
  have h3 : t^k * beta v k t < t^k * v t := by
    rw [hv.beta_mul hk ht.1, hsplit, mul_add]
    have : (0:ℝ)^k = 0 := zero_pow (by omega)
    rw [this] at h1 hlt
    nlinarith
  exact lt_of_mul_lt_mul_left h3 htk.le

lemma gg_nonneg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ gg v k t :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) ht.1.le) (sub_nonneg.2 (hv.beta_le hk ht))

lemma gg_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h0 : t0 v < t) : 0 < gg v k t := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : beta v k t < v t := hv.beta_lt hk ht h0
  have h2 : 0 < v t - beta v k t := sub_pos.2 h1
  show 0 < (k:ℝ) / t * (v t - beta v k t)
  exact mul_pos (div_pos this ht.1) h2

lemma beta_below {t : ℝ} (ht1 : t ≤ 1) (h : t ≤ t0 v) : beta v k t = 0 := by
  have : ∫ r in Ioo 0 t, r^(k-1) * v r = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    rw [hv.zero_below hr.1 (hr.2.trans_le h), mul_zero]
  unfold beta; rw [this, mul_zero]

/-- `∫_r^t k s^(-(k+1)) ds = r^(-k) - t^(-k)`. -/
lemma lint_tail {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    ∫⁻ s in Ioo r t, ENNReal.ofReal ((k:ℝ) / s^(k+1)) = ENNReal.ofReal ((r^k)⁻¹ - (t^k)⁻¹) := by
  have hcont : ContinuousOn (fun s : ℝ => (k:ℝ) / s^(k+1)) (Icc r t) := by
    refine ContinuousOn.div continuousOn_const ((continuous_pow (k+1)).continuousOn) (fun s hs => ?_)
    have h0 : (0:ℝ) < s := lt_of_lt_of_le hr hs.1
    have h1 : (0:ℝ) < s^(k+1) := pow_pos h0 (k+1)
    exact ne_of_gt h1
  have hint : IntegrableOn (fun s : ℝ => (k:ℝ) / s^(k+1)) (Ioo r t) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h0 : ∀ᵐ s ∂(volume.restrict (Ioo r t)), 0 ≤ (k:ℝ) / s^(k+1) :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall (fun s hs =>
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hr.trans hs.1).le _)))
  rw [← ofReal_integral_eq_lintegral_ofReal hint h0, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hrt]
  congr 1
  have hd : ∀ s ∈ uIcc r t, HasDerivAt (fun s : ℝ => -(s^k)⁻¹) ((k:ℝ) / s^(k+1)) s := by
    intro s hs
    rw [uIcc_of_le hrt] at hs
    have hs0 : 0 < s := lt_of_lt_of_le hr hs.1
    have := ((hasDerivAt_pow k s).inv (pow_pos hs0 k).ne').neg
    refine this.congr_deriv ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
    have := hs0.ne'
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((uIcc_of_le hrt ▸ hcont).intervalIntegrable)]
  ring

/-- `∫_0^t beta' = beta t`. -/
lemma integral_gg {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    IntegrableOn (gg v k) (Ioo 0 t) ∧ ∫ s in Ioo 0 t, gg v k s = beta v k t := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hsub : Ioo (0:ℝ) t ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl ht1
  set X : ℝ → ℝ := fun s => k * (v s / s) with hX
  set Y : ℝ → ℝ := fun s => k / s * beta v k s with hY
  have hXi : IntegrableOn X (Ioo 0 t) := (hv.divint.mono_set hsub).const_mul _
  have hX0 : ∀ s ∈ Ioo (0:ℝ) t, 0 ≤ X s := fun s hs =>
    mul_nonneg hk0.le (div_nonneg (hv.nonneg s (hsub hs)) hs.1.le)
  have hY0 : ∀ s ∈ Ioo (0:ℝ) t, 0 ≤ Y s := fun s hs =>
    mul_nonneg (div_nonneg hk0.le hs.1.le) (hv.beta_nonneg hk hs.1.le (hs.2.le.trans ht1))
  have hYm : Measurable Y := by
    have h1 : Measurable (fun s : ℝ => ∫ r in Ioo 0 s, r^(k-1) * v r) := by
      have : StronglyMeasurable (fun s : ℝ => ∫ r, ({w : ℝ × ℝ | 0 < w.2 ∧ w.2 < w.1}).indicator
          (fun w => w.2^(k-1) * v w.2) (s, r)) := by
        have hS : MeasurableSet {w : ℝ × ℝ | 0 < w.2 ∧ w.2 < w.1} :=
          (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
            (measurableSet_lt (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)) measurable_fst)
        have hf : Measurable (fun w : ℝ × ℝ => w.2^(k-1) * v w.2) :=
          (measurable_snd.pow_const _).mul (hv.meas.comp measurable_snd)
        exact StronglyMeasurable.integral_prod_right' (ν := volume)
          (hf.stronglyMeasurable.indicator hS)
      have e : (fun s : ℝ => ∫ r in Ioo 0 s, r^(k-1) * v r)
          = fun s => ∫ r, ({w : ℝ × ℝ | 0 < w.2 ∧ w.2 < w.1}).indicator
              (fun w => w.2^(k-1) * v w.2) (s, r) := by
        funext s
        rw [← integral_indicator measurableSet_Ioo]; rfl
      rw [e]; exact this.measurable
    have h2 : Measurable (fun s => beta v k s) := by
      unfold beta
      exact (measurable_const.div (measurable_id.pow_const k)).mul h1
    exact (measurable_const.div measurable_id).mul h2
  have hZ : ∀ r ∈ Ioo (0:ℝ) t, 0 ≤ (k:ℝ) * r^(k-1) * v r := fun r hr =>
    mul_nonneg (mul_nonneg hk0.le (pow_nonneg hr.1.le _)) (hv.nonneg r (hsub hr))
  -- Tonelli
  have hT : ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Y s)
      = ∫⁻ r in Ioo 0 t, ENNReal.ofReal (X r - (k:ℝ) * r^(k-1) * v r / t^k) := by
    set K : ℝ → ℝ → ℝ≥0∞ := fun s r => (Iio s).indicator
      (fun r => ENNReal.ofReal ((k:ℝ) * r^(k-1) * v r) * ENNReal.ofReal ((k:ℝ) / s^(k+1))) r with hK
    have hKm : Measurable (Function.uncurry K) := by
      have e : Function.uncurry K = ({w : ℝ × ℝ | w.2 < w.1}).indicator
          (fun w => ENNReal.ofReal ((k:ℝ) * w.2^(k-1) * v w.2)
            * ENNReal.ofReal ((k:ℝ) / w.1^(k+1))) := by
        funext w; rfl
      rw [e]
      refine Measurable.indicator ?_ (measurableSet_lt measurable_snd measurable_fst)
      exact (((measurable_snd.pow_const _).const_mul _).mul
        (hv.meas.comp measurable_snd)).ennreal_ofReal.mul
        ((measurable_const.div (measurable_fst.pow_const _)).ennreal_ofReal)
    have h1 : ∀ s ∈ Ioo (0:ℝ) t, ENNReal.ofReal (Y s) = ∫⁻ r in Ioo 0 t, K s r := by
      intro s hs
      have hs1 : s ≤ 1 := hs.2.le.trans ht1
      have e1 : ∫⁻ r in Ioo 0 t, K s r = ∫⁻ r in Ioo 0 s,
          ENNReal.ofReal ((k:ℝ) * r^(k-1) * v r) * ENNReal.ofReal ((k:ℝ) / s^(k+1)) := by
        simp only [hK]
        rw [setLIntegral_indicator measurableSet_Iio, inter_comm, Ioo_inter_Iio,
          min_eq_right hs.2.le]
      have i1 : IntegrableOn (fun r => (k:ℝ) * r^(k-1) * v r) (Ioo 0 s) := by
        simp only [mul_assoc]
        exact (hv.integrableOn_w hk le_rfl hs1).const_mul _
      rw [e1, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal i1 ((ae_restrict_iff' measurableSet_Ioo).2
          (Eventually.of_forall (fun r hr => hZ r ⟨hr.1, hr.2.trans hs.2⟩))),
        ← ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Ioo
          (fun r hr => hZ r ⟨hr.1, hr.2.trans hs.2⟩))]
      congr 1
      simp only [mul_assoc, integral_const_mul, hY, beta]
      have := hs.1.ne'
      rw [pow_succ]; field_simp
    rw [setLIntegral_congr_fun measurableSet_Ioo h1,
      lintegral_lintegral_swap hKm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
    have e2 : ∀ s, K s r = (Ioi r).indicator (fun s => ENNReal.ofReal ((k:ℝ) * r^(k-1) * v r)
        * ENNReal.ofReal ((k:ℝ) / s^(k+1))) s := by
      intro s
      by_cases h : r < s
      · simp only [hK]
        rw [indicator_of_mem (show r ∈ Iio s from h), indicator_of_mem (show s ∈ Ioi r from h)]
      · simp only [hK]
        rw [indicator_of_notMem (show r ∉ Iio s from h),
          indicator_of_notMem (show s ∉ Ioi r from h)]
    simp only [e2]
    have e3 : Ioi r ∩ Ioo 0 t = Ioo r t := by
      ext a; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hr.1.trans h.1, h.2⟩⟩
    rw [setLIntegral_indicator measurableSet_Ioi, e3,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hv.lint_tail hk hr.1 hr.2.le,
      ← ENNReal.ofReal_mul (hZ r hr)]
    congr 1
    obtain ⟨m, hm⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
    have hr0 := hr.1.ne'
    have ht0 := ht.ne'
    have e4 : r^k = r^(k-1) * r := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have e5 : r^(k-1) ≠ 0 := pow_ne_zero _ hr0
    simp only [hX]
    rw [e4]; field_simp
  have hZi : IntegrableOn (fun r => (k:ℝ) * r^(k-1) * v r / t^k) (Ioo 0 t) := by
    simp only [mul_assoc]
    exact ((hv.integrableOn_w hk le_rfl ht1).const_mul _).div_const _
  have hW0 : ∀ r ∈ Ioo (0:ℝ) t, 0 ≤ X r - (k:ℝ) * r^(k-1) * v r / t^k := by
    intro r hr
    have hvr := hv.nonneg r (hsub hr)
    have e : X r - (k:ℝ) * r^(k-1) * v r / t^k = (k:ℝ) * v r * (1/r - r^(k-1)/t^k) := by
      simp only [hX]; ring
    rw [e]
    refine mul_nonneg (mul_nonneg hk0.le hvr) (sub_nonneg.2 ?_)
    rw [div_le_div_iff₀ (pow_pos ht _) hr.1, one_mul, ← pow_succ, Nat.sub_add_cancel hk]
    exact pow_le_pow_left₀ hr.1.le hr.2.le _
  have hWi : IntegrableOn (fun r => X r - (k:ℝ) * r^(k-1) * v r / t^k) (Ioo 0 t) := hXi.sub hZi
  have hW0' : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] fun r => X r - (k:ℝ) * r^(k-1) * v r / t^k :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hW0)
  have hY0' : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] Y :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hY0)
  have hYi : IntegrableOn Y (Ioo 0 t) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hYm.aestronglyMeasurable hY0').1 ?_
    rw [hT, ← ofReal_integral_eq_lintegral_ofReal hWi hW0']
    exact ENNReal.ofReal_ne_top
  have hYv : ∫ s in Ioo 0 t, Y s = (∫ r in Ioo 0 t, X r) - beta v k t := by
    have h := hT
    rw [← ofReal_integral_eq_lintegral_ofReal hWi hW0',
      ← ofReal_integral_eq_lintegral_ofReal hYi hY0'] at h
    have h' := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hY0')
      (integral_nonneg_of_ae hW0')).1 h
    rw [h', integral_sub hXi hZi]
    congr 1
    simp only [mul_assoc, integral_div, integral_const_mul, beta]
    ring
  have hg : gg v k = fun s => X s - Y s := by
    funext s; simp only [gg, hX, hY]; ring
  rw [hg]
  refine ⟨hXi.sub hYi, ?_⟩
  rw [integral_sub hXi hYi, hYv]; ring

lemma beta_zero : beta v k 0 = 0 := by simp [beta]

lemma beta_interval {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ∫ s in (0:ℝ)..t, gg v k s = beta v k t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, intervalIntegral.integral_same, hv.beta_zero hk]
  · rw [intervalIntegral.integral_of_le h.le, integral_Ioc_eq_integral_Ioo,
      (hv.integral_gg hk h ht.2).2]

lemma gg_ii {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (gg v k) volume a b := by
  have h1 : IntervalIntegrable (gg v k) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (hv.integral_gg hk one_pos le_rfl).1
  refine h1.mono_set ?_
  rw [uIcc_of_le zero_le_one]
  exact uIcc_subset_Icc ha hb

lemma beta_cont : ContinuousOn (beta v k) (Icc 0 1) := by
  have h1 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h2 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have := intervalIntegral.continuousOn_primitive_interval' (hv.gg_ii hk h1 h2)
    (left_mem_uIcc (a := (0:ℝ)) (b := 1))
  rw [uIcc_of_le zero_le_one] at this
  exact this.congr (fun t ht => (hv.beta_interval hk ht).symm)

lemma beta_mono : MonotoneOn (beta v k) (Icc 0 1) := by
  intro a ha b hb hab
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h := intervalIntegral.integral_interval_sub_left (hv.gg_ii hk h0 hb) (hv.gg_ii hk h0 ha)
  rw [hv.beta_interval hk hb, hv.beta_interval hk ha] at h
  have hp : 0 ≤ ∫ x in a..b, gg v k x := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx =>
      hv.gg_nonneg hk ⟨ha.1.trans_lt hx.1, hx.2.trans_le hb.2⟩
  linarith

lemma beta_strict : StrictMonoOn (beta v k) (Icc (t0 v) 1) := by
  intro a ha b hb hab
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨hv.t0_nonneg.trans ha.1, ha.2⟩
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨hv.t0_nonneg.trans hb.1, hb.2⟩
  have h := intervalIntegral.integral_interval_sub_left (hv.gg_ii hk h0 hb') (hv.gg_ii hk h0 ha')
  rw [hv.beta_interval hk hb', hv.beta_interval hk ha'] at h
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on (hv.gg_ii hk ha' hb')
    (fun x hx => hv.gg_pos hk ⟨lt_of_le_of_lt ha'.1 hx.1, lt_of_lt_of_le hx.2 hb.2⟩
      (ha.1.trans_lt hx.1)) hab
  linarith

/-- `β a < β t ↔ a < t` when `t` is above `t0`. -/
lemma beta_lt_iff {a t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (h0 : t0 v < t) :
    beta v k a < beta v k t ↔ a < t := by
  constructor
  · intro h
    by_contra hc
    exact absurd (hv.beta_mono hk ht ha (not_lt.1 hc)) (not_le.2 h)
  · intro h
    have hm : max a (t0 v) ∈ Icc (0:ℝ) 1 :=
      ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hv.t0_lt_one.le⟩
    refine (hv.beta_mono hk ha hm (le_max_left _ _)).trans_lt ?_
    exact hv.beta_strict hk ⟨le_max_right _ _, hm.2⟩ ⟨h0.le, ht.2⟩ (max_lt h h0)

lemma beta_pos {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h0 : t0 v < t) : 0 < beta v k t := by
  have h := (hv.beta_lt_iff hk (a := 0) ⟨le_rfl, zero_le_one⟩ ht h0).2 (hv.t0_nonneg.trans_lt h0)
  rwa [hv.beta_zero hk] at h

end Value
/-! ## 6. No regret and the chain (1) to (3) -/


namespace Play
variable (G : Play k S R)

/-- Probability (under the tie rule) that bidder `i` with type `t` wins. -/
noncomputable def W (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω)) ∂(μ σ ρ k)
/-- Expected payment of bidder `i` with type `t`. -/
noncomputable def Pay (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω) * G.b i (upd i t ω)) ∂(μ σ ρ k)

/-- No regret value by value against fixed bids `0 ≤ d < v t`. -/
def NoRegret (v : ℝ → ℝ) : Prop :=
  ∀ i, ∀ᵐ t ∂τ, G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) * G.W σ ρ i t ∧
    ∀ d : ℝ, 0 ≤ d → d < v t →
      ENNReal.ofReal ((v t - d) * G.H σ ρ hk i d) + G.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.W σ ρ i t

lemma qu_meas (i : Fin (k+1)) :
    Measurable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) => G.q i (upd i w.1 w.2)) :=
  (G.hqm i).comp (upd_meas i)
lemma bu_meas (i : Fin (k+1)) :
    Measurable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) => G.b i (upd i w.1 w.2)) :=
  (G.bm i).comp (upd_meas i)
lemma W_meas (i) : Measurable (G.W σ ρ i) := by
  have : Measurable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) =>
      ENNReal.ofReal (G.q i (upd i w.1 w.2))) := (G.qu_meas i).ennreal_ofReal
  exact this.lintegral_prod_right'
lemma Pay_meas (i) : Measurable (G.Pay σ ρ i) := by
  have : Measurable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) =>
      ENNReal.ofReal (G.q i (upd i w.1 w.2) * G.b i (upd i w.1 w.2))) :=
    ((G.qu_meas i).mul (G.bu_meas i)).ennreal_ofReal
  exact this.lintegral_prod_right'
lemma W_le_one (i t) : G.W σ ρ i t ≤ 1 := by
  refine (lintegral_mono (g := fun _ => 1) (fun ω => ?_)).trans (by simp)
  exact ENNReal.ofReal_le_one.2 (G.q_le_one i _)

variable {v : ℝ → ℝ} (hv : Value v) (hR : G.NoRegret σ ρ hk v)

include hv hR in
/-- Real form of no regret, a.e. type. -/
lemma regret_real (i : Fin (k+1)) :
    ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1 ∧ (G.Pay σ ρ i t).toReal ≤ v t * (G.W σ ρ i t).toReal ∧
      ∀ d : ℝ, 0 ≤ d → d < v t → (v t - d) * G.H σ ρ hk i d
        ≤ v t * (G.W σ ρ i t).toReal - (G.Pay σ ρ i t).toReal := by
  filter_upwards [hR i, τ_ae_mem] with t ht hI
  have hvt := hv.nonneg t hI
  have hW : G.W σ ρ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t)
  have hvW : ENNReal.ofReal (v t) * G.W σ ρ i t ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
  have hP : G.Pay σ ρ i t ≠ ∞ := ne_top_of_le_ne_top hvW ht.1
  have h0 := ENNReal.toReal_mono hvW ht.1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hvt] at h0
  refine ⟨hI, h0, fun d hd hdv => ?_⟩
  have h := ht.2 d hd hdv
  have h0' : 0 ≤ (v t - d) * G.H σ ρ hk i d :=
    mul_nonneg (sub_nonneg.2 hdv.le) measureReal_nonneg
  have := ENNReal.toReal_mono hvW h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hP, ENNReal.toReal_ofReal h0',
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hvt] at this
  linarith

include hR in
lemma Pay_ae_fin (i : Fin (k+1)) : ∀ᵐ t ∂τ, G.Pay σ ρ i t ≠ ∞ := by
  filter_upwards [hR i] with t ht
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t))) ht.1

end Play


/-- The play in which everybody bids `β(type)` and ties are split evenly. -/
noncomputable def usualB (v : ℝ → ℝ) (k : ℕ) (y : S × (ℝ × R)) : ℝ :=
  beta v k (max 0 (min y.2.1 1))

open Classical in
noncomputable def evenTie (B : Fin (k+1) → S × (ℝ × R) → ℝ) (i : Fin (k+1))
    (ω : S × (Fin (k+1) → ℝ × R)) : ℝ :=
  let top := Finset.univ.filter (fun i => ∀ j, B j (ω.1, ω.2 j) ≤ B i (ω.1, ω.2 i))
  if i ∈ top then (top.card : ℝ)⁻¹ else 0

/-- Any measurable non-negative bids with ties split evenly. -/
noncomputable def mkPlay (B : Fin (k+1) → S × (ℝ × R) → ℝ) (hBm : ∀ i, Measurable (B i))
    (hB0 : ∀ i y, 0 ≤ B i y) : Play k S R where
  B := B
  hBm := hBm
  hB0 := hB0
  q := evenTie B
  hqm i := by
    classical
    have hb : ∀ j, Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => B j (ω.1, ω.2 j)) := fun j =>
      (hBm j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
    have hm : ∀ i : Fin (k+1), MeasurableSet
        {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, B j (ω.1, ω.2 j) ≤ B i (ω.1, ω.2 i)} := by
      intro i
      simp only [setOf_forall]
      exact MeasurableSet.iInter (fun j => measurableSet_le (hb j) (hb i))
    have e : evenTie B i = fun ω => if (∀ j, B j (ω.1, ω.2 j) ≤ B i (ω.1, ω.2 i))
        then (∑ l, if (∀ j, B j (ω.1, ω.2 j) ≤ B l (ω.1, ω.2 l)) then (1:ℝ) else 0)⁻¹ else 0 := by
      funext ω
      simp only [evenTie, Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_boole]
    rw [e]
    have hs : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => ∑ l,
        if (∀ j, B j (ω.1, ω.2 j) ≤ B l (ω.1, ω.2 l)) then (1:ℝ) else 0) :=
      Finset.measurable_fun_sum _ (fun l _ => Measurable.ite (hm l) measurable_const
        measurable_const)
    exact Measurable.ite (hm i) (measurable_inv.comp hs) measurable_const
  hq0 i ω := by
    unfold evenTie; dsimp only; split
    · positivity
    · exact le_rfl
  hq1 ω := by
    classical
    unfold evenTie; dsimp only
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    refine mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ?_))
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => B i (ω.1, ω.2 i))
      Finset.univ_nonempty
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => hi j (Finset.mem_univ _)⟩⟩
  hqw i ω h j := by
    unfold evenTie at h; dsimp only at h
    split at h
    · rename_i hm
      exact (Finset.mem_filter.1 hm).2 j
    · exact absurd rfl h

lemma ν_fst_le' {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ν ρ {z | z.1 ≤ r} = ENNReal.ofReal r := by
  rcases eq_or_lt_of_le h0 with h | h
  · have : {z : ℝ × R | z.1 ≤ r} = Iic r ×ˢ univ := by ext z; simp
    have e : Iic r ∩ Ioo (0:ℝ) 1 = ∅ := by
      ext a; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro ha hb; linarith
    rw [this, ν, Measure.prod_prod, τ, Measure.restrict_apply measurableSet_Iic, e, measure_empty,
      zero_mul, ← h, ENNReal.ofReal_zero]
  · rw [ν_fst_le ρ h, min_eq_left h1]

lemma others_le (i : Fin (k+1)) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    μ σ ρ k {ω | ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ r} = ENNReal.ofReal (r^k) := by
  have : {ω : S × (Fin (k+1) → ℝ × R) | ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ r}
      = univ ×ˢ univ.pi (fun j => if j = i then univ else {z : ℝ × R | z.1 ≤ r}) := by
    ext ω
    simp only [mem_setOf_eq, mem_prod, mem_univ, true_and, mem_univ_pi, Finset.mem_erase,
      Finset.mem_univ, and_true]
    refine forall_congr' (fun j => ?_)
    by_cases h : j = i <;> simp [h]
  rw [this, μ, Measure.prod_prod, measure_univ, one_mul, π, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, measure_univ, one_mul,
    Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal r) (fun j hj => by
      rw [if_neg (Finset.mem_erase.1 hj).1, ν_fst_le' ρ h0 h1]),
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
    Nat.add_sub_cancel, ENNReal.ofReal_pow h0]

lemma types_ae_μ : ∀ᵐ ω ∂(μ σ ρ k), ∀ i, (ω.2 i).1 ∈ Ioo (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := π ρ k)).ae (types_ae (k := k) ρ)

lemma types_ne (i j : Fin (k+1)) (h : j ≠ i) (t : ℝ) :
    ∀ᵐ ω ∂(μ σ ρ k), (ω.2 j).1 ≠ t := by
  have h1 : ∀ᵐ y ∂(ν ρ), y.1 ≠ t :=
    (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := ρ)).ae
      (show ∀ᵐ x ∂τ, x ≠ t from by unfold τ; exact ae_restrict_of_ae (Measure.ae_ne volume t))
  exact (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := π ρ k)).ae
    ((measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) j).quasiMeasurePreserving.ae h1)

/-- **Non-vacuity.**  The usual equilibrium satisfies the hypotheses, for every admissible `v`. -/
theorem usual_noRegret (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Value v) :
    ∃ G : Play k S R, (∀ i y, G.B i y = usualB v k y) ∧
      G.q = evenTie (fun _ => usualB v k) ∧ G.NoRegret σ ρ hk v := by
  have hbc : Continuous (fun x : ℝ => beta v k (max 0 (min x 1))) :=
    (hv.beta_cont hk).comp_continuous (by fun_prop)
      (fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)
  have hm : Measurable (usualB v k : S × (ℝ × R) → ℝ) :=
    hbc.measurable.comp (measurable_fst.comp measurable_snd)
  have h0 : ∀ y : S × (ℝ × R), 0 ≤ usualB v k y := fun y =>
    hv.beta_nonneg hk (le_max_left _ _) (max_le zero_le_one (min_le_right _ _))
  set G : Play k S R := mkPlay (fun _ => usualB v k) (fun _ => hm) (fun _ => h0) with hG
  refine ⟨G, fun _ _ => rfl, rfl, fun i => ?_⟩
  filter_upwards [τ_ae_mem, (show ∀ᵐ x ∂τ, x ≠ t0 v from by
    unfold τ; exact ae_restrict_of_ae (Measure.ae_ne volume _))] with t ht htn
  have hmono := hv.beta_mono hk
  have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hcl : ∀ x ∈ Ioo (0:ℝ) 1, max 0 (min x 1) = x := fun x hx => by
    rw [min_eq_left hx.2.le, max_eq_right hx.1.le]
  have hbI : ∀ (j : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)), (ω.2 j).1 ∈ Ioo (0:ℝ) 1 →
      G.b j ω = beta v k (ω.2 j).1 := fun j ω h => by
    show beta v k (max 0 (min (ω.2 j).1 1)) = _
    rw [hcl _ h]
  have hb0 : 0 ≤ beta v k t := hv.beta_nonneg hk ht.1.le ht.2.le
  -- winner and payment
  have key0 : t0 v < t → G.W σ ρ i t = ENNReal.ofReal (t^k) ∧
      G.Pay σ ρ i t = ENNReal.ofReal (beta v k t * t^k) := by
    intro h0t
    have hwin : ∀ᵐ ω ∂(μ σ ρ k), G.q i (upd i t ω)
        = ({ω : S × (Fin (k+1) → ℝ × R) | ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ t}).indicator
            (fun _ => (1:ℝ)) ω ∧
        G.q i (upd i t ω) * G.b i (upd i t ω) = G.q i (upd i t ω) * beta v k t := by
      have hne : ∀ᵐ ω ∂(μ σ ρ k), ∀ j, j ≠ i → (ω.2 j).1 ≠ t := by
        rw [ae_all_iff]; intro j
        by_cases h : j = i
        · exact Eventually.of_forall (fun _ h' => absurd h h')
        · filter_upwards [types_ne σ ρ i j h t] with ω hω _ using hω
      filter_upwards [types_ae_μ σ ρ, hne] with ω hty hn
      have hself : ((upd i t ω).2 i).1 = t := by simp [upd]
      have hoth : ∀ j, j ≠ i → (upd i t ω).2 j = ω.2 j := fun j hj => by
        simp [upd, Function.update_of_ne hj]
      have hbi : G.b i (upd i t ω) = beta v k t := by
        rw [hbI i _ (by rw [hself]; exact ht), hself]
      have hbj : ∀ j, j ≠ i → G.b j (upd i t ω) = beta v k (ω.2 j).1 := fun j hj => by
        rw [hbI j _ (by rw [hoth j hj]; exact hty j), hoth j hj]
      have hjI : ∀ j, (ω.2 j).1 ∈ Icc (0:ℝ) 1 := fun j => ⟨(hty j).1.le, (hty j).2.le⟩
      refine ⟨?_, by rw [hbi]⟩
      by_cases hc : ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ t
      · rw [indicator_of_mem (show ω ∈ {ω : S × (Fin (k+1) → ℝ × R) |
          ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ t} from hc)]
        have hz : ∀ j, j ≠ i → G.q j (upd i t ω) = 0 := by
          intro j hj
          by_contra hq
          have h1 : G.b i (upd i t ω) ≤ G.b j (upd i t ω) := G.hqw j _ hq i
          rw [hbi, hbj j hj] at h1
          have hlt : (ω.2 j).1 < t :=
            lt_of_le_of_ne (hc j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)) (hn j hj)
          exact absurd h1 (not_le.2 ((hv.beta_lt_iff hk (hjI j) tI h0t).2 hlt))
        rw [← G.hq1 (upd i t ω)]
        exact (Finset.sum_eq_single i (fun j _ hj => hz j hj)
          (fun h => absurd (Finset.mem_univ i) h)).symm
      · rw [indicator_of_notMem (show ω ∉ {ω : S × (Fin (k+1) → ℝ × R) |
          ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ t} from hc)]
        push Not at hc
        obtain ⟨j, hj, hjt⟩ := hc
        have hji := (Finset.mem_erase.1 hj).1
        by_contra hq
        have h1 : G.b j (upd i t ω) ≤ G.b i (upd i t ω) := G.hqw i _ hq j
        rw [hbi, hbj j hji] at h1
        exact absurd h1 (not_le.2 ((hv.beta_lt_iff hk tI (hjI j) (h0t.trans hjt)).2 hjt))
    have hset : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) |
        ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ t} := by
      have e : {ω : S × (Fin (k+1) → ℝ × R) | ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ t}
          = ⋂ j ∈ Finset.univ.erase i, {ω | (ω.2 j).1 ≤ t} := by
        ext ω; simp only [mem_setOf_eq, mem_iInter]
      rw [e]
      exact Finset.measurableSet_biInter _ (fun j _ => measurableSet_le
        (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)) measurable_const)
    have hW : G.W σ ρ i t = ENNReal.ofReal (t^k) := by
      rw [Play.W, ← others_le σ ρ i ht.1.le ht.2.le, ← lintegral_indicator_one hset]
      refine lintegral_congr_ae ?_
      filter_upwards [hwin] with ω h
      rw [h.1]
      by_cases hc : ω ∈ {ω : S × (Fin (k+1) → ℝ × R) | ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ t}
      · rw [indicator_of_mem hc, indicator_of_mem hc, Pi.one_apply, ENNReal.ofReal_one]
      · rw [indicator_of_notMem hc, indicator_of_notMem hc, ENNReal.ofReal_zero]
    refine ⟨hW, ?_⟩
    have : G.Pay σ ρ i t = ENNReal.ofReal (beta v k t) * G.W σ ρ i t := by
      rw [Play.Pay, Play.W, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hwin] with ω h
      rw [h.2, mul_comm, ENNReal.ofReal_mul hb0]
    rw [this, hW, ENNReal.ofReal_mul hb0]
  -- types below `t0` pay nothing
  have pay0 : t < t0 v → G.Pay σ ρ i t = 0 := by
    intro h
    have hbt : beta v k t = 0 := hv.beta_below hk ht.2.le h.le
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards with ω
    have : G.b i (upd i t ω) = 0 := by
      have hs : ((upd i t ω).2 i).1 = t := by simp [upd]
      rw [hbI i _ (by rw [hs]; exact ht), hs, hbt]
    simp [this]
  have hvt := hv.nonneg t ht
  have hu : G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) * G.W σ ρ i t := by
    rcases lt_or_gt_of_ne htn with h | h
    · rw [pay0 h]; exact zero_le
    · obtain ⟨hW, hP⟩ := key0 h
      rw [hW, hP, ← ENNReal.ofReal_mul hvt]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hv.beta_le hk ht) (pow_nonneg ht.1.le _))
  refine ⟨hu, fun d hd hdv => ?_⟩
  have h0t : t0 v < t := by
    refine (lt_or_gt_of_ne htn).resolve_left fun h => ?_
    rw [hv.zero_below ht.1 h] at hdv; linarith
  obtain ⟨hW, hP⟩ := key0 h0t
  -- a cut-off r for the deviation d
  obtain ⟨r, hr0, hr1, hrd, hHr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ beta v k r ≤ d ∧
      G.H σ ρ hk i d ≤ r^k := by
    rcases lt_or_ge d (beta v k 1) with h | h
    swap
    · refine ⟨1, zero_le_one, le_rfl, h, ?_⟩
      rw [one_pow]; exact measureReal_le_one
    have hiv : d ∈ Icc (beta v k 0) (beta v k 1) := by rw [hv.beta_zero hk]; exact ⟨hd, h.le⟩
    obtain ⟨c, hc, hcd⟩ := intermediate_value_Icc zero_le_one (hv.beta_cont hk) hiv
    set E : Set ℝ := Icc 0 1 ∩ beta v k ⁻¹' Iic d with hE
    have Ec : IsClosed E :=
      (hv.beta_cont hk).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have bdd : BddAbove E := ⟨1, fun x hx => hx.1.2⟩
    have rE : sSup E ∈ E := Ec.csSup_mem ⟨c, hc, hcd.le⟩ bdd
    set r := sSup E with hrE
    refine ⟨r, rE.1.1, rE.1.2, rE.2, ?_⟩
    have hle : μ σ ρ k {ω | G.M hk i ω < d}
        ≤ μ σ ρ k {ω | ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ r} := by
      refine measure_mono_ae ?_
      filter_upwards [types_ae_μ σ ρ] with ω hty
      intro (hM : G.M hk i ω < d)
      show ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ r
      intro j hj
      have h1 : G.b j ω < d := lt_of_le_of_lt (Finset.le_sup' (fun j => G.b j ω) hj) hM
      rw [hbI j ω (hty j)] at h1
      exact le_csSup bdd ⟨⟨(hty j).1.le, (hty j).2.le⟩, h1.le⟩
    rw [others_le σ ρ i rE.1.1 rE.1.2] at hle
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (pow_nonneg rE.1.1 _)] at this
  have key : (v t - d) * G.H σ ρ hk i d + beta v k t * t^k ≤ v t * t^k := by
    have h1 : (v t - d) * G.H σ ρ hk i d ≤ (v t - beta v k r) * r^k :=
      mul_le_mul (by linarith) hHr measureReal_nonneg (by linarith)
    have hbm : ∀ x : ℝ, 0 ≤ x → x^k * beta v k x = (k:ℝ) * ∫ s in Ioo 0 x, s^(k-1) * v s := by
      intro x hx
      rcases eq_or_lt_of_le hx with h | h
      · rw [← h, zero_pow (by omega), zero_mul, Ioo_self, setIntegral_empty, mul_zero]
      · exact hv.beta_mul hk h
    have hsplit : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (∫ s in Ioo 0 b, s^(k-1) * v s)
        = (∫ s in Ioo 0 a, s^(k-1) * v s) + ∫ s in Ioo a b, s^(k-1) * v s := by
      intro a b ha hab hb
      have i1 := hv.integrableOn_w hk (a := 0) (b := a) le_rfl (hab.trans hb)
      have i2 := hv.integrableOn_w hk (a := a) (b := b) ha hb
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo (x := 0) (y := a),
        ← integral_Ioc_eq_integral_Ioo (x := a), ← Ioc_union_Ioc_eq_Ioc ha hab,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((integrableOn_Ioc_iff_integrableOn_Ioo).2 i1)
          ((integrableOn_Ioc_iff_integrableOn_Ioo).2 i2)]
    have h2 : (v t - beta v k r) * r^k ≤ (v t - beta v k t) * t^k := by
      have er := hbm r hr0
      have et := hbm t ht.1.le
      rcases le_total r t with h | h
      · have hb := (hv.block hk (a := r) (b := t) (lo := 0) (hi := v t) hr0 h ht.2.le
          (fun s hs => hv.nonneg s ⟨lt_of_le_of_lt hr0 hs.1, hs.2.trans ht.2⟩)
          (fun s hs => hv.mono ⟨lt_of_le_of_lt hr0 hs.1, hs.2.trans ht.2⟩ ht hs.2.le)).2
        have := hsplit r t hr0 h ht.2.le
        rw [this, mul_add] at et
        nlinarith
      · have hlo : v t * (r^k - t^k) ≤ (k:ℝ) * ∫ s in Ioo t r, s^(k-1) * v s := by
          have hi1 := hv.integrableOn_w hk (a := t) (b := r) ht.1.le hr1
          have hc : IntegrableOn (fun s : ℝ => (k:ℝ) * s^(k-1) * v t) (Ioo t r) := by
            have : Continuous (fun s : ℝ => (k:ℝ) * s^(k-1) * v t) := by fun_prop
            exact this.integrableOn_Icc.mono_set Ioo_subset_Icc_self
          rw [← integral_Ioo_pow hk h, mul_comm, ← integral_mul_const, ← integral_const_mul]
          refine setIntegral_mono_on hc (hi1.const_mul _) measurableSet_Ioo (fun s hs => ?_)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hv.mono ht ⟨ht.1.trans hs.1, lt_of_lt_of_le hs.2 hr1⟩ hs.1.le)
            (pow_nonneg (ht.1.trans hs.1).le _)) (Nat.cast_nonneg _)
        have := hsplit t r ht.1.le h hr1
        rw [this, mul_add] at er
        nlinarith
    nlinarith
  have hH0 : 0 ≤ G.H σ ρ hk i d := measureReal_nonneg
  rw [hP, hW, ← ENNReal.ofReal_add (mul_nonneg (by linarith) hH0)
    (mul_nonneg hb0 (pow_nonneg ht.1.le _)), ← ENNReal.ofReal_mul hvt]
  exact ENNReal.ofReal_le_ofReal key

/-- The uniform law is admissible. -/
lemma value_uniform : Value (fun t : ℝ => t) where
  meas := measurable_id
  nonneg t ht := ht.1.le
  ratio a ha b hb _ := by simp only; rw [div_self ha.1.ne', div_self hb.1.ne']
  int := (continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
  nontriv := ⟨1/2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

end B73

/-! # General number of bidders, `N = k + 1` -/

namespace B81N
open B73
variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
variable (hk : 1 ≤ k)

/-! ## 1. One pointwise inequality for Lemmas 1, 2 and consequence (M) -/

lemma ν_lt {r : ℝ} (h1 : r ≤ 1) : ν ρ {z | z.1 < r} = ENNReal.ofReal r := by
  have : {z : ℝ × R | z.1 < r} = Iio r ×ˢ univ := by ext z; simp
  rw [this, ν, Measure.prod_prod, measure_univ, mul_one, τ, Measure.restrict_apply measurableSet_Iio]
  have e : Iio r ∩ Ioo (0:ℝ) 1 = Ioo 0 r := by
    ext a; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le h1⟩⟩
  rw [e, Real.volume_Ioo, sub_zero]

lemma ν_mem : ∀ᵐ y ∂(ν ρ), y.1 ∈ Ioo (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := ρ)).ae τ_ae_mem

/-- One coordinate singled out in a product integral over a "rectangle" depending on its type. -/
lemma split (m : Fin (k+1)) (φ : ℝ × R → ℝ≥0∞) (hφ : Measurable φ)
    (A : Fin (k+1) → ℝ → Set (ℝ × R))
    (hA : ∀ j, MeasurableSet {q : (ℝ × R) × (ℝ × R) | q.2 ∈ A j q.1.1}) :
    ∫⁻ x, {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ m → x j ∈ A j (x m).1}.indicator
        (fun x => φ (x m)) x ∂(π ρ k)
      = ∫⁻ y, φ y * ∏ j ∈ Finset.univ.erase m, ν ρ (A j y.1) ∂(ν ρ) := by
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν ρ) m
  set E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ × R) m
  set g : (ℝ × R) × (Fin k → ℝ × R) → ℝ≥0∞ := fun p =>
    {p : (ℝ × R) × (Fin k → ℝ × R) | ∀ j', p.2 j' ∈ A (m.succAbove j') p.1.1}.indicator
      (fun p => φ p.1) p with hg
  have ms : MeasurableSet {p : (ℝ × R) × (Fin k → ℝ × R) | ∀ j', p.2 j' ∈ A (m.succAbove j') p.1.1} := by
    simp only [setOf_forall]
    refine MeasurableSet.iInter (fun j' => ?_)
    have h : Measurable (fun p : (ℝ × R) × (Fin k → ℝ × R) => (p.1, p.2 j')) :=
      measurable_fst.prodMk ((measurable_pi_apply j').comp measurable_snd)
    exact h (hA (m.succAbove j'))
  have gm : Measurable g := (hφ.comp measurable_fst).indicator ms
  have e1 : ∀ x : Fin (k+1) → ℝ × R, {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ m → x j ∈ A j (x m).1}.indicator
      (fun x => φ (x m)) x = g (E x) := by
    intro x
    have e2 : E x = (x m, fun j' => x (m.succAbove j')) := rfl
    have iff : (∀ j, j ≠ m → x j ∈ A j (x m).1) ↔ ∀ j', x (m.succAbove j') ∈ A (m.succAbove j') (x m).1 := by
      constructor
      · intro h j'; exact h _ (m.succAbove_ne j')
      · intro h j hj
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        exact h j'
    rw [e2]
    simp only [hg]
    classical
    rw [Set.indicator_apply, Set.indicator_apply]
    exact if_congr iff rfl rfl
  simp only [e1]
  rw [π, mp.lintegral_comp gm, lintegral_prod _ gm.aemeasurable]
  refine lintegral_congr (fun y => ?_)
  have e3 : (fun z : Fin k → ℝ × R => g (y, z))
      = (univ.pi (fun j' => A (m.succAbove j') y.1)).indicator (fun _ => φ y) := by
    funext z
    by_cases h : ∀ j', z j' ∈ A (m.succAbove j') y.1
    · rw [indicator_of_mem (show z ∈ univ.pi (fun j' => A (m.succAbove j') y.1) from
        fun j' _ => h j')]
      exact indicator_of_mem (show (y, z) ∈ {p : (ℝ × R) × (Fin k → ℝ × R) |
        ∀ j', p.2 j' ∈ A (m.succAbove j') p.1.1} from h) _
    · rw [indicator_of_notMem (show z ∉ univ.pi (fun j' => A (m.succAbove j') y.1) from
        fun h' => h (fun j' => h' j' trivial))]
      exact indicator_of_notMem (show (y, z) ∉ {p : (ℝ × R) × (Fin k → ℝ × R) |
        ∀ j', p.2 j' ∈ A (m.succAbove j') p.1.1} from h) _
  have ms' : MeasurableSet (univ.pi (fun j' => A (m.succAbove j') y.1)) :=
    MeasurableSet.univ_pi (fun j' => measurable_prodMk_left (x := y) (hA (m.succAbove j')))
  have pe : ∏ j ∈ Finset.univ.erase m, ν ρ (A j y.1) = ∏ j', ν ρ (A (m.succAbove j') y.1) := by
    have h := Fin.prod_univ_succAbove (fun j => if j = m then (1:ℝ≥0∞) else ν ρ (A j y.1)) m
    rw [if_pos rfl, one_mul] at h
    rw [show (∏ j', ν ρ (A (m.succAbove j') y.1))
        = ∏ j', (if m.succAbove j' = m then (1:ℝ≥0∞) else ν ρ (A (m.succAbove j') y.1)) from
      Finset.prod_congr rfl (fun j' _ => (if_neg (m.succAbove_ne j')).symm), ← h]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), if_pos rfl, one_mul]
    exact Finset.prod_congr rfl (fun j hj => (if_neg (Finset.ne_of_mem_erase hj)).symm)
  rw [e3, lintegral_indicator_const ms', Measure.pi_pi, pe]

lemma types_distinct : ∀ᵐ x ∂(π ρ k), ∀ i j : Fin (k+1), i ≠ j → (x i).1 ≠ (x j).1 := by
  rw [ae_all_iff]; intro m
  set A : Fin (k+1) → ℝ → Set (ℝ × R) := fun _ a => {z | z.1 ≠ a} with hAd
  have hA : ∀ j, MeasurableSet {q : (ℝ × R) × (ℝ × R) | q.2 ∈ A j q.1.1} := fun j =>
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
      (measurable_fst.comp measurable_fst)).compl
  have h := split (k := k) ρ m (fun _ => 1) measurable_const A hA
  have one : ∀ a : ℝ, ν ρ (A m a) = 1 := by
    intro a
    refine (prob_compl_eq_one_iff (measurableSet_eq_fun measurable_fst measurable_const)).2 ?_
    have : {z : ℝ × R | z.1 = a} = {a} ×ˢ univ := by ext z; simp
    rw [this, ν, Measure.prod_prod, τ, Measure.restrict_apply (measurableSet_singleton a)]
    have : volume ({a} ∩ Ioo (0:ℝ) 1) = 0 :=
      measure_mono_null inter_subset_left Real.volume_singleton
    rw [this, zero_mul]
  have val : ∀ y : ℝ × R, (1:ℝ≥0∞) * ∏ j ∈ Finset.univ.erase m, ν ρ (A j y.1) = 1 := by
    intro y
    rw [one_mul]
    exact Finset.prod_eq_one (fun j _ => one y.1)
  simp only [val] at h
  rw [lintegral_one, measure_univ] at h
  set E := {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ m → x j ∈ A j (x m).1} with hE
  have mE : MeasurableSet E := by
    simp only [hE, setOf_forall]
    refine MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => ?_))
    have h : Measurable (fun x : Fin (k+1) → ℝ × R => (x m, x j)) :=
      (measurable_pi_apply m).prodMk (measurable_pi_apply j)
    exact h (hA j)
  rw [show (E.indicator fun _ => (1:ℝ≥0∞)) = E.indicator 1 from rfl, lintegral_indicator_one mE] at h
  have : ∀ᵐ x ∂(π ρ k), x ∈ E := (mem_ae_iff_prob_eq_one mE).2 h
  filter_upwards [this] with x hx j hj
  exact fun e => hx j (Ne.symm hj) e.symm

/-- **(M)** at fixed bid sets: `k E[w(t_max) ∏ c_j] ≤ Σ_i E[t w(T_i) ∏_{j≠i} c_j]` for every
`w ≥ 0`. -/
lemma pairing (w : ℝ → ℝ≥0∞) (hw : Measurable w) (Lo : Fin (k+1) → Set (ℝ × R))
    (Lm : ∀ j, MeasurableSet (Lo j)) :
    (k:ℝ≥0∞) * ∫⁻ x, {x : Fin (k+1) → ℝ × R | ∀ j, x j ∈ Lo j}.indicator
        (fun x => w (tm (Finset.univ_nonempty (α := Fin (k+1))) x)) x ∂(π ρ k)
      ≤ ∑ i : Fin (k+1), ∫⁻ x, {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → x j ∈ Lo j}.indicator
          (fun x => ENNReal.ofReal (tm (Play.others_nonempty hk i) x)
            * w (tm (Play.others_nonempty hk i) x)) x ∂(π ρ k) := by
  set C : Fin (k+1) → ℝ → Set (ℝ × R) := fun j a => Lo j ∩ {z | z.1 < a} with hC
  have hCm : ∀ j, MeasurableSet {q : (ℝ × R) × (ℝ × R) | q.2 ∈ C j q.1.1} := fun j =>
    (measurable_snd (Lm j)).inter (measurableSet_lt (measurable_fst.comp measurable_snd)
      (measurable_fst.comp measurable_fst))
  set g : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal a * w a with hg
  have gm : Measurable g := ENNReal.measurable_ofReal.mul hw
  set V : Fin (k+1) → (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun m x =>
    {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ m → x j ∈ C j (x m).1}.indicator
      (fun x => (Lo m).indicator (fun y => w y.1) (x m)) x with hV
  have Am : ∀ (B : Fin (k+1) → ℝ → Set (ℝ × R)), (∀ j, MeasurableSet
      {q : (ℝ × R) × (ℝ × R) | q.2 ∈ B j q.1.1}) → ∀ m : Fin (k+1),
      MeasurableSet {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ m → x j ∈ B j (x m).1} := by
    intro B hB m
    simp only [setOf_forall]
    refine MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => ?_))
    have h : Measurable (fun x : Fin (k+1) → ℝ × R => (x m, x j)) :=
      (measurable_pi_apply m).prodMk (measurable_pi_apply j)
    exact h (hB j)
  have φm : ∀ (u : ℝ → ℝ≥0∞), Measurable u → ∀ m : Fin (k+1),
      Measurable (fun y : ℝ × R => (Lo m).indicator (fun y => u y.1) y) := fun u hu m =>
    (hu.comp measurable_fst).indicator (Lm m)
  have Vm : ∀ m, Measurable (V m) := fun m =>
    ((φm w hw m).comp (measurable_pi_apply m)).indicator (Am C hCm m)
  -- left side
  have L : ∫⁻ x, {x : Fin (k+1) → ℝ × R | ∀ j, x j ∈ Lo j}.indicator
        (fun x => w (tm (Finset.univ_nonempty (α := Fin (k+1))) x)) x ∂(π ρ k)
      ≤ ∑ m, ∫⁻ y, (Lo m).indicator (fun y => w y.1) y
          * ∏ j ∈ Finset.univ.erase m, ν ρ (C j y.1) ∂(ν ρ) := by
    calc _ ≤ ∫⁻ x, ∑ m, V m x ∂(π ρ k) := by
          refine lintegral_mono_ae ?_
          filter_upwards [types_distinct (k := k) ρ] with x hx
          by_cases h : ∀ j, x j ∈ Lo j
          swap
          · rw [indicator_of_notMem (show x ∉ {x : Fin (k+1) → ℝ × R | ∀ j, x j ∈ Lo j} from h)]
            exact zero_le
          rw [indicator_of_mem (show x ∈ {x : Fin (k+1) → ℝ × R | ∀ j, x j ∈ Lo j} from h)]
          obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun j => (x j).1)
            Finset.univ_nonempty
          have e : tm (Finset.univ_nonempty (α := Fin (k+1))) x = (x m).1 :=
            le_antisymm (Finset.sup'_le _ _ (fun j _ => hm j (Finset.mem_univ j)))
              (Finset.le_sup' (fun j => (x j).1) (Finset.mem_univ m))
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ m))
          have mem : x ∈ {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ m → x j ∈ C j (x m).1} :=
            fun j hj => ⟨h j, lt_of_le_of_ne (hm j (Finset.mem_univ j)) (hx j m hj)⟩
          simp only [hV]
          rw [indicator_of_mem mem, indicator_of_mem (h m), e]
      _ = _ := by
          rw [lintegral_finsetSum _ (fun m _ => Vm m)]
          exact Finset.sum_congr rfl (fun m _ => split ρ m _ (φm w hw m) C hCm)
  -- right side
  have Rt : ∀ i : Fin (k+1), ∑ m ∈ Finset.univ.erase i, ∫⁻ y, (Lo m).indicator (fun y => g y.1) y
          * ∏ j ∈ (Finset.univ.erase m).erase i, ν ρ (C j y.1) ∂(ν ρ)
      ≤ ∫⁻ x, {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → x j ∈ Lo j}.indicator
          (fun x => g (tm (Play.others_nonempty hk i) x)) x ∂(π ρ k) := by
    intro i
    set D : Fin (k+1) → ℝ → Set (ℝ × R) := fun j a => if j = i then univ else C j a with hD
    have hDm : ∀ j, MeasurableSet {q : (ℝ × R) × (ℝ × R) | q.2 ∈ D j q.1.1} := by
      intro j
      by_cases h : j = i
      · simp only [hD, if_pos h, mem_univ]; exact MeasurableSet.univ
      · simp only [hD, if_neg h]; exact hCm j
    set U : Fin (k+1) → (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun m x =>
      {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ m → x j ∈ D j (x m).1}.indicator
        (fun x => (Lo m).indicator (fun y => g y.1) (x m)) x with hU
    have Um : ∀ m, Measurable (U m) := fun m =>
      ((φm g gm m).comp (measurable_pi_apply m)).indicator (Am D hDm m)
    have val : ∀ m ∈ Finset.univ.erase i, ∫⁻ x, U m x ∂(π ρ k)
        = ∫⁻ y, (Lo m).indicator (fun y => g y.1) y
          * ∏ j ∈ (Finset.univ.erase m).erase i, ν ρ (C j y.1) ∂(ν ρ) := by
      intro m hm
      refine (split ρ m _ (φm g gm m) D hDm).trans (lintegral_congr (fun y => ?_))
      have mi : i ∈ Finset.univ.erase m :=
        Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hm).symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ mi]
      simp only [hD, if_pos, measure_univ, one_mul]
      congr 1
      exact Finset.prod_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)])
    rw [← Finset.sum_congr rfl val, ← lintegral_finsetSum _ (fun m _ => Um m)]
    refine lintegral_mono (fun x => ?_)
    by_cases h : ∃ m ∈ Finset.univ.erase i, x ∈ {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ m → x j ∈ D j (x m).1}
        ∧ x m ∈ Lo m
    swap
    · refine le_trans (le_of_eq (Finset.sum_eq_zero (fun m hm => ?_))) zero_le
      simp only [hU]
      by_cases h1 : x ∈ {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ m → x j ∈ D j (x m).1}
      · rw [indicator_of_mem h1, indicator_of_notMem (fun h2 => h ⟨m, hm, h1, h2⟩)]
      · rw [indicator_of_notMem h1]
    obtain ⟨m, hm, h1, h2⟩ := h
    have mi : m ≠ i := Finset.ne_of_mem_erase hm
    have lt : ∀ j, j ≠ i → j ≠ m → x j ∈ Lo j ∧ (x j).1 < (x m).1 := by
      intro j hji hjm
      have := h1 j hjm
      simp only [hD, if_neg hji] at this
      exact this
    have other : ∀ m' ∈ Finset.univ.erase i, m' ≠ m → U m' x = 0 := by
      intro m' hm' ne
      simp only [hU]
      refine indicator_of_notMem (fun h' => ?_) _
      have m'i : m' ≠ i := Finset.ne_of_mem_erase hm'
      have := h' m ne.symm
      simp only [hD, if_neg mi] at this
      exact absurd (lt m' m'i ne).2 (not_lt.2 this.2.le)
    rw [Finset.sum_eq_single m other (fun h => absurd hm h)]
    have mem : x ∈ {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → x j ∈ Lo j} := by
      intro j hj
      by_cases hjm : j = m
      · exact hjm ▸ h2
      · exact (lt j hj hjm).1
    have e : tm (Play.others_nonempty hk i) x = (x m).1 := by
      refine le_antisymm (Finset.sup'_le _ _ (fun j hj => ?_))
        (Finset.le_sup' (fun j => (x j).1) hm)
      by_cases hjm : j = m
      · rw [hjm]
      · exact (lt j (Finset.ne_of_mem_erase hj) hjm).2.le
    simp only [hU]
    rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem mem, e]
  -- compare
  refine le_trans (mul_le_mul' le_rfl L) (le_trans ?_ (Finset.sum_le_sum (fun i _ => Rt i)))
  have swap : ∑ i : Fin (k+1), ∑ m ∈ Finset.univ.erase i, ∫⁻ y, (Lo m).indicator (fun y => g y.1) y
          * ∏ j ∈ (Finset.univ.erase m).erase i, ν ρ (C j y.1) ∂(ν ρ)
      = ∑ m : Fin (k+1), ∑ i ∈ Finset.univ.erase m, ∫⁻ y, (Lo m).indicator (fun y => g y.1) y
          * ∏ j ∈ (Finset.univ.erase m).erase i, ν ρ (C j y.1) ∂(ν ρ) := by
    refine Finset.sum_comm' (fun i m => ?_)
    simp only [Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ne_comm
  rw [swap, Finset.mul_sum]
  refine Finset.sum_le_sum (fun m _ => ?_)
  have meas : ∀ (u : ℝ → ℝ≥0∞), Measurable u → ∀ s : Finset (Fin (k+1)),
      Measurable (fun y : ℝ × R => (Lo m).indicator (fun y => u y.1) y * ∏ j ∈ s, ν ρ (C j y.1)) := by
    intro u hu s
    refine (φm u hu m).mul (Finset.measurable_prod _ (fun j _ => ?_))
    have : Measurable (fun a : ℝ => ν ρ (C j a)) := by
      have h : MeasurableSet {q : ℝ × (ℝ × R) | q.2 ∈ C j q.1} :=
        (measurable_snd (Lm j)).inter (measurableSet_lt (measurable_fst.comp measurable_snd)
          measurable_fst)
      exact measurable_measure_prodMk_left h
    exact this.comp measurable_fst
  rw [← lintegral_finsetSum _ (fun i _ => meas g gm _), ← lintegral_const_mul _ (meas w hw _)]
  refine lintegral_mono_ae ?_
  filter_upwards [ν_mem ρ] with y hy
  by_cases h : y ∈ Lo m
  swap
  · simp [indicator_of_notMem h]
  simp only [indicator_of_mem h]
  have le : ∀ i, ν ρ (C i y.1) ≤ ENNReal.ofReal y.1 := fun i =>
    (measure_mono inter_subset_right).trans (ν_lt ρ hy.2.le).le
  have each : ∀ i ∈ Finset.univ.erase m, w y.1 * ∏ j ∈ Finset.univ.erase m, ν ρ (C j y.1)
      ≤ g y.1 * ∏ j ∈ (Finset.univ.erase m).erase i, ν ρ (C j y.1) := by
    intro i hi
    rw [← Finset.mul_prod_erase _ _ hi, hg]
    calc w y.1 * (ν ρ (C i y.1) * ∏ j ∈ (Finset.univ.erase m).erase i, ν ρ (C j y.1))
        ≤ w y.1 * (ENNReal.ofReal y.1 * ∏ j ∈ (Finset.univ.erase m).erase i, ν ρ (C j y.1)) :=
          mul_le_mul' le_rfl (mul_le_mul' (le i) le_rfl)
      _ = _ := by ring
  have := Finset.sum_le_sum each
  rwa [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin,
    Nat.add_sub_cancel, nsmul_eq_mul] at this

/-! ## 2. Laws of `t_max` and of the largest rival type -/

variable (G : Play k S R)

noncomputable def tmx (ω : S × (Fin (k+1) → ℝ × R)) : ℝ :=
  tm (Finset.univ_nonempty (α := Fin (k+1))) ω.2
noncomputable def T (i : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)) : ℝ :=
  tm (Play.others_nonempty hk i) ω.2

lemma tmx_m : Measurable (tmx : S × (Fin (k+1) → ℝ × R) → ℝ) := (tm_meas _).comp measurable_snd
lemma T_m (i) : Measurable (T hk i : S × (Fin (k+1) → ℝ × R) → ℝ) := (tm_meas _).comp measurable_snd
lemma am (i : Fin (k+1)) : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) :=
  measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)

lemma lint_law {J : Finset (Fin (k+1))} (hJ : J.Nonempty) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (tm hJ x) ∂(π ρ k)
      = ∫⁻ t, ENNReal.ofReal ((J.card:ℝ) * t^(J.card-1)) * f t ∂τ := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal ((J.card:ℝ) * t^(J.card-1))) :=
    ((measurable_id.pow_const _).const_mul _).ennreal_ofReal
  rw [← lintegral_map hf (tm_meas hJ), tm_law ρ hJ]
  exact lintegral_withDensity_eq_lintegral_mul τ hm hf

lemma lint_law_μ {J : Finset (Fin (k+1))} (hJ : J.Nonempty) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (tm hJ ω.2) ∂(μ σ ρ k)
      = ∫⁻ t, ENNReal.ofReal ((J.card:ℝ) * t^(J.card-1)) * f t ∂τ := by
  have m : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => f (tm hJ ω.2)) :=
    hf.comp ((tm_meas hJ).comp measurable_snd)
  rw [μ, lintegral_prod (fun ω : S × (Fin (k+1) → ℝ × R) => f (tm hJ ω.2)) m.aemeasurable]
  show ∫⁻ _ : S, (∫⁻ y, f (tm hJ y) ∂(π ρ k)) ∂σ = _
  rw [lintegral_const, measure_univ, mul_one]
  exact lint_law ρ hJ f hf

lemma card_others (i : Fin (k+1)) : (Finset.univ.erase i).card = k := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.add_sub_cancel]

/-- `Σ_i E f(T_i)`. -/
lemma sum_law_T (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∑ i : Fin (k+1), ∫⁻ ω, f (T hk i ω) ∂(μ σ ρ k)
      = (k+1 : ℕ) * ∫⁻ t, ENNReal.ofReal ((k:ℝ) * t^(k-1)) * f t ∂τ := by
  have : ∀ i : Fin (k+1), ∫⁻ ω, f (T hk i ω) ∂(μ σ ρ k)
      = ∫⁻ t, ENNReal.ofReal ((k:ℝ) * t^(k-1)) * f t ∂τ := by
    intro i
    have h := lint_law_μ σ ρ (Play.others_nonempty hk i) f hf
    rw [card_others] at h
    exact h
  simp only [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

lemma lint_law_max (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (tmx ω) ∂(μ σ ρ k) = ∫⁻ t, ENNReal.ofReal (((k+1 : ℕ):ℝ) * t^k) * f t ∂τ := by
  have h := lint_law_μ σ ρ (Finset.univ_nonempty (α := Fin (k+1))) f hf
  rw [Finset.card_fin, Nat.add_sub_cancel] at h
  exact h

/-- `Σ_i E[M_i T_i w(T_i)] ≤ k E[p w(t_max)]`. -/
lemma key (w : ℝ → ℝ≥0∞) (hw : Measurable w) (hT : ∫⁻ t, ENNReal.ofReal (t^k) * w t ∂τ ≠ ∞) :
    ∑ i, ∫⁻ ω, (ENNReal.ofReal (T hk i ω) * w (T hk i ω)) * ENNReal.ofReal (G.M hk i ω) ∂(μ σ ρ k)
      ≤ (k:ℝ≥0∞) * ∫⁻ ω, w (tmx ω) * ENNReal.ofReal (G.p ω) ∂(μ σ ρ k) := by
  set g : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal a * w a with hg
  have gm : Measurable g := ENNReal.measurable_ofReal.mul hw
  have hwj : ∀ j : Fin (k+1), Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => g (T hk j ω)) :=
    fun j => gm.comp (T_m hk j)
  have hwm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => w (tmx ω)) := hw.comp tmx_m
  have htop := layer σ ρ G.p G.pm _ hwm
  have hbot := fun j => layer σ ρ (G.M hk j) (G.Mm hk j) _ (hwj j)
  change ∑ i, ∫⁻ ω, g (T hk i ω) * ENNReal.ofReal (G.M hk i ω) ∂(μ σ ρ k) ≤ _
  simp only [← (hbot _).2, ← htop.2]
  rw [← lintegral_finsetSum _ (fun j _ => (hbot j).1), ← lintegral_const_mul _ htop.1]
  refine lintegral_mono (fun sz => ?_)
  obtain ⟨s, z⟩ := sz
  simp only
  set Lo : Fin (k+1) → Set (ℝ × R) := fun j => {y | G.B j (s, y) < z} with hLo
  have Lm : ∀ j, MeasurableSet (Lo j) := fun j =>
    measurableSet_lt ((G.hBm j).comp measurable_prodMk_left) measurable_const
  set A := ∫⁻ x, w (tm (Finset.univ_nonempty (α := Fin (k+1))) x) ∂(π ρ k) with hA
  set Ti : Fin (k+1) → ℝ≥0∞ := fun i => ∫⁻ x, g (tm (Play.others_nonempty hk i) x) ∂(π ρ k) with hTi
  set E := ∫⁻ x, {x : Fin (k+1) → ℝ × R | ∀ j, x j ∈ Lo j}.indicator
    (fun x => w (tm (Finset.univ_nonempty (α := Fin (k+1))) x)) x ∂(π ρ k) with hE
  set F : Fin (k+1) → ℝ≥0∞ := fun i => ∫⁻ x, {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → x j ∈ Lo j}.indicator
    (fun x => g (tm (Play.others_nonempty hk i) x)) x ∂(π ρ k) with hF
  set D : Fin (k+1) → ℝ≥0∞ := fun i => ∫⁻ x, {x | z ≤ G.M hk i (s, x)}.indicator
    (fun x => g (T hk i (s, x))) x ∂(π ρ k) with hD
  set P := ∫⁻ x, {x | z ≤ G.p (s, x)}.indicator (fun x => w (tmx (s, x))) x ∂(π ρ k) with hP
  change ∑ i, D i ≤ (k:ℝ≥0∞) * P
  have tmm : Measurable (fun x : Fin (k+1) → ℝ × R => w (tm (Finset.univ_nonempty (α := Fin (k+1))) x)) :=
    hw.comp (tm_meas _)
  have tim : ∀ i : Fin (k+1), Measurable (fun x : Fin (k+1) → ℝ × R => g (tm (Play.others_nonempty hk i) x)) :=
    fun i => gm.comp (tm_meas _)
  have box : ∀ J : Finset (Fin (k+1)), MeasurableSet {x : Fin (k+1) → ℝ × R | ∀ j ∈ J, x j ∈ Lo j} := by
    intro J
    simp only [setOf_forall]
    exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => (measurable_pi_apply j) (Lm j)))
  have boxA : MeasurableSet {x : Fin (k+1) → ℝ × R | ∀ j, x j ∈ Lo j} := by
    simpa using box Finset.univ
  have boxE : ∀ i : Fin (k+1), MeasurableSet {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → x j ∈ Lo j} := by
    intro i
    simpa using box (Finset.univ.erase i)
  have Mlt : ∀ (i : Fin (k+1)) (x : Fin (k+1) → ℝ × R),
      z ≤ G.M hk i (s, x) ↔ ¬ ∀ j, j ≠ i → x j ∈ Lo j := by
    intro i x
    rw [← not_lt, Play.M, Finset.sup'_lt_iff]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rfl
  have plt : ∀ x : Fin (k+1) → ℝ × R, z ≤ G.p (s, x) ↔ ¬ ∀ j, x j ∈ Lo j := by
    intro x
    rw [← not_lt, Play.p, Finset.sup'_lt_iff]
    simp only [Finset.mem_univ, true_implies]
    rfl
  have DF : ∀ i, D i + F i = Ti i := by
    intro i
    simp only [hD, hF, hTi]
    rw [← lintegral_add_right _ ((tim i).indicator (boxE i))]
    refine lintegral_congr (fun x => ?_)
    by_cases h : ∀ j, j ≠ i → x j ∈ Lo j
    · rw [indicator_of_notMem (show x ∉ {x | z ≤ G.M hk i (s, x)} from fun h' => (Mlt i x).1 h' h),
        indicator_of_mem (show x ∈ {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → x j ∈ Lo j} from h), zero_add]
    · rw [indicator_of_mem (show x ∈ {x | z ≤ G.M hk i (s, x)} from (Mlt i x).2 h),
        indicator_of_notMem (show x ∉ {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → x j ∈ Lo j} from h), add_zero]
      rfl
  have PE : P + E = A := by
    simp only [hP, hE, hA]
    rw [← lintegral_add_right _ (tmm.indicator boxA)]
    refine lintegral_congr (fun x => ?_)
    by_cases h : ∀ j, x j ∈ Lo j
    · rw [indicator_of_notMem (show x ∉ {x | z ≤ G.p (s, x)} from fun h' => (plt x).1 h' h),
        indicator_of_mem (show x ∈ {x : Fin (k+1) → ℝ × R | ∀ j, x j ∈ Lo j} from h), zero_add]
    · rw [indicator_of_mem (show x ∈ {x | z ≤ G.p (s, x)} from (plt x).2 h),
        indicator_of_notMem (show x ∉ {x : Fin (k+1) → ℝ × R | ∀ j, x j ∈ Lo j} from h), add_zero]
      rfl
  have law : ∑ i, Ti i = (k:ℝ≥0∞) * A := by
    set Z := ∫⁻ t, ENNReal.ofReal (t^k) * w t ∂τ with hZ
    have a : A = ((k+1 : ℕ):ℝ≥0∞) * Z := by
      have h := lint_law ρ (Finset.univ_nonempty (α := Fin (k+1))) w hw
      rw [Finset.card_fin, Nat.add_sub_cancel] at h
      rw [hA, h, hZ, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
      refine lintegral_congr (fun t => ?_)
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
    have b : ∀ i, Ti i = (k:ℝ≥0∞) * Z := by
      intro i
      have h := lint_law ρ (Play.others_nonempty hk i) g gm
      rw [card_others] at h
      simp only [hTi]
      rw [h, hZ, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
      refine lintegral_congr_ae ?_
      filter_upwards [τ_ae_mem] with t ht
      have e : ENNReal.ofReal (t^k) = ENNReal.ofReal (t^(k-1)) * ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_mul (pow_nonneg ht.1.le _), ← pow_succ, Nat.sub_add_cancel hk]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, e, hg]
      ring
    simp only [b, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, a]
    ring
  have fin : (k:ℝ≥0∞) * E ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_top_of_le_ne_top ?_ (PE ▸ le_add_self))
    have h := lint_law ρ (Finset.univ_nonempty (α := Fin (k+1))) w hw
    rw [Finset.card_fin, Nat.add_sub_cancel] at h
    rw [hA, h]
    have : ∫⁻ t, ENNReal.ofReal (((k+1 : ℕ):ℝ) * t^k) * w t ∂τ
        = ((k+1 : ℕ):ℝ≥0∞) * ∫⁻ t, ENNReal.ofReal (t^k) * w t ∂τ := by
      rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
      refine lintegral_congr (fun t => ?_)
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
    rw [this]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hT
  have pr : (k:ℝ≥0∞) * E ≤ ∑ i, F i := pairing ρ hk w hw Lo Lm
  refine ENNReal.le_of_add_le_add_right fin ?_
  rw [← mul_add, PE, ← law]
  calc ∑ i, D i + (k:ℝ≥0∞) * E ≤ ∑ i, D i + ∑ i, F i := by gcongr
    _ = ∑ i, Ti i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => DF i)

end B81N

/-! ## 3. Values, the equilibrium bid and the distance -/

namespace B81N
open B73
variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
variable (hk : 1 ≤ k)

/-- Bounded values in the class: `v > 0`, `v ≤ vb`, `v(t)/t` nondecreasing. -/
structure Bdd (v : ℝ → ℝ) (vb : ℝ) : Prop where
  meas : Measurable v
  pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < v t
  le : ∀ t ∈ Ioo (0:ℝ) 1, v t ≤ vb
  ratio : MonotoneOn (fun t => v t / t) (Ioo 0 1)

/-- `β`, extended constantly outside `[0,1]`. -/
noncomputable def bb (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := beta v k (max 0 (min t 1))
/-- `β'` on `(0,1)`. -/
noncomputable def g (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := k / t * (v t - bb v k t)

variable {v : ℝ → ℝ} {vb : ℝ}

namespace Bdd
variable (h : Bdd v vb)
include h

lemma vb0 : 0 < vb :=
  lt_of_lt_of_le (h.pos (1/2) ⟨by norm_num, by norm_num⟩) (h.le _ ⟨by norm_num, by norm_num⟩)

lemma value : Value v where
  meas := h.meas
  nonneg t ht := (h.pos t ht).le
  ratio := h.ratio
  int := by
    refine Measure.integrableOn_of_bounded (M := vb) (by simp) h.meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (h.pos t ht).le]; exact h.le t ht
  nontriv := ⟨1/2, ⟨by norm_num, by norm_num⟩, h.pos _ ⟨by norm_num, by norm_num⟩⟩

lemma t00 : t0 v = 0 := by
  have : {t | t ∈ Ioo (0:ℝ) 1 ∧ v t = 0} = ∅ := by
    ext t; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun ht => (h.pos t ht).ne'
  rw [t0, this, insert_empty_eq, csSup_singleton]

lemma cl {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : bb v k t = beta v k t := by
  rw [bb, min_eq_left ht.2, max_eq_right ht.1]

lemma clI (t : ℝ) : max 0 (min t 1) ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

include hk

lemma bb_cont : Continuous (bb v k) :=
  (h.value.beta_cont hk).comp_continuous (by fun_prop) (fun t => h.clI t)
lemma bb_mono : Monotone (bb v k) := fun a b hab =>
  h.value.beta_mono hk (h.clI a) (h.clI b) (max_le_max le_rfl (min_le_min hab le_rfl))
lemma bb0 : bb v k 0 = 0 := by
  rw [h.cl ⟨le_rfl, zero_le_one⟩, h.value.beta_zero hk]
lemma bb_nonneg (t : ℝ) : 0 ≤ bb v k t :=
  h.value.beta_nonneg hk (h.clI t).1 (h.clI t).2
lemma bb_strict : StrictMonoOn (bb v k) (Icc 0 1) := by
  intro a ha b hb hab
  rw [h.cl ha, h.cl hb]
  have := h.value.beta_strict hk
  rw [h.t00] at this
  exact this ha hb hab

/-- `v - β ≥ v/N`. -/
lemma sub_beta {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : v t / (k+1) ≤ v t - bb v k t := by
  rw [h.cl (Ioo_subset_Icc_self ht)]
  have t0' := ht.1
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have htk : 0 < t^k := pow_pos t0' _
  have i1 := h.value.integrableOn_w hk (a := 0) (b := t) le_rfl ht.2.le
  have le : ∫ r in Ioo 0 t, r^(k-1) * v r ≤ ∫ r in Ioo 0 t, v t / t * r^k := by
    refine setIntegral_mono_on i1 ?_ measurableSet_Ioo (fun r hr => ?_)
    · exact (show Continuous fun r : ℝ => v t / t * r^k by fun_prop).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have rI : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1, hr.2.trans ht.2⟩
    have m := h.ratio rI ht hr.2.le
    simp only at m
    have e : r^(k-1) * v r = v r / r * r^k := by
      have : r^k = r^(k-1) * r := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have r0 := hr.1.ne'
      rw [this]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right m (pow_nonneg hr.1.le _)
  have ev : ∫ r in Ioo 0 t, v t / t * r^k = v t * t^k / (k+1) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le t0'.le,
      integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, pow_succ]
    have := t0'.ne'
    field_simp
  have m := h.value.beta_mul hk t0'
  have : t^k * beta v k t ≤ t^k * (k * v t / (k+1)) := by
    rw [m]
    refine (mul_le_mul_of_nonneg_left (le.trans_eq ev) k0.le).trans_eq ?_
    ring
  have := le_of_mul_le_mul_left this htk
  have e : v t - v t / (k+1) = k * v t / (k+1) := by field_simp; ring
  linarith

lemma ratio_le {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : v t / t ≤ vb := by
  have lim : Tendsto (fun s : ℝ => vb / s) (𝓝[<] 1) (𝓝 (vb / 1)) :=
    (tendsto_const_nhds.div tendsto_id one_ne_zero).mono_left nhdsWithin_le_nhds
  rw [div_one] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
  have sI : s ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hs.1, hs.2⟩
  exact (h.ratio ht sI hs.1.le).trans (div_le_div_of_nonneg_right (h.le s sI) sI.1.le)

lemma g_nonneg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ g v k t := by
  have := h.sub_beta hk ht
  have := (h.pos t ht).le
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) ht.1.le)
    (le_trans (div_nonneg this (by positivity)) (h.sub_beta hk ht))

lemma g_le {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : g v k t ≤ k * vb := by
  have t0' := ht.1
  have h1 : g v k t ≤ k / t * v t :=
    mul_le_mul_of_nonneg_left (by linarith [h.bb_nonneg hk t]) (div_nonneg (Nat.cast_nonneg _) t0'.le)
  have h2 : (k:ℝ) / t * v t = k * (v t / t) := by ring
  exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left (h.ratio_le hk ht) (Nat.cast_nonneg _))

lemma g_m : Measurable (g v k) :=
  (measurable_const.div measurable_id).mul (h.meas.sub (h.bb_cont hk).measurable)

lemma g_ae : ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 → gg v k t = g v k t :=
  Eventually.of_forall (fun t ht => by rw [gg, g, h.cl (Ioo_subset_Icc_self ht)])

lemma g_ii {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (g v k) volume a b := by
  refine (h.value.gg_ii hk ha hb).congr_ae ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
  filter_upwards [h.g_ae hk, Measure.ae_ne volume (1:ℝ)] with t e ne ht
  have := uIoc_subset_uIcc ht
  have h2 := uIcc_subset_Icc ha hb this
  have h0 : 0 < t := by
    rcases le_total a b with c | c
    · rw [uIoc_of_le c] at ht; exact lt_of_le_of_lt ha.1 ht.1
    · rw [uIoc_of_ge c] at ht; exact lt_of_le_of_lt hb.1 ht.1
  exact e ⟨h0, lt_of_le_of_ne h2.2 ne⟩

lemma int_g {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    ∫ t in a..b, g v k t = bb v k b - bb v k a := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have e : ∀ c ∈ Icc (0:ℝ) 1, ∫ t in (0:ℝ)..c, g v k t = bb v k c := by
    intro c hc
    rw [h.cl hc, ← h.value.beta_interval hk hc]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h.g_ae hk, Measure.ae_ne volume (1:ℝ)] with t e ne ht
    rw [uIoc_of_le hc.1] at ht
    exact (e ⟨ht.1, lt_of_le_of_ne (ht.2.trans hc.2) ne⟩).symm
  have := intervalIntegral.integral_interval_sub_left (h.g_ii hk h0 hb) (h.g_ii hk h0 ha)
  rw [e _ ha, e _ hb] at this
  linarith

lemma bb_le (t : ℝ) : bb v k t ≤ bb v k 1 := by
  have : bb v k t = bb v k (max 0 (min t 1)) := by
    rw [h.cl (h.clI t)]; rfl
  rw [this]; exact h.bb_mono hk (h.clI t).2

lemma bb1_le : bb v k 1 ≤ vb := by
  have lim : Tendsto (bb v k) (𝓝[<] 1) (𝓝 (bb v k 1)) :=
    (h.bb_cont hk).continuousAt.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with s hs
  have := h.sub_beta hk hs
  have p := (h.pos s hs).le
  have : 0 ≤ v s / (k+1) := div_nonneg p (by positivity)
  linarith [h.le s hs]

lemma bb_surj {m : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ bb v k 1) : ∃ s ∈ Icc (0:ℝ) 1, bb v k s = m := by
  have := intermediate_value_Icc (zero_le_one (α := ℝ)) (h.bb_cont hk).continuousOn
  rw [h.bb0 hk] at this
  exact this ⟨m0, m1⟩

/-- `∫ 1{m < β t} β'(t) dt = (β(1) - m)⁺`. -/
lemma gs_pt {m : ℝ} (m0 : 0 ≤ m) :
    ∫⁻ t, {t | m < bb v k t}.indicator (fun t => ENNReal.ofReal (g v k t)) t ∂τ
      = ENNReal.ofReal (bb v k 1 - m) := by
  rcases le_or_gt (bb v k 1) m with c | c
  · have : ∀ t, {t | m < bb v k t}.indicator (fun t => ENNReal.ofReal (g v k t)) t = 0 := fun t =>
      indicator_of_notMem (show t ∉ {t | m < bb v k t} from not_lt.2 ((h.bb_le hk t).trans c)) _
    rw [lintegral_congr this, lintegral_zero, ENNReal.ofReal_of_nonpos (by linarith)]
  obtain ⟨s, sI, hs⟩ := h.bb_surj hk m0 c.le
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [lintegral_indicator (measurableSet_lt measurable_const (h.bb_cont hk).measurable), τ,
    Measure.restrict_restrict (measurableSet_lt measurable_const (h.bb_cont hk).measurable)]
  have e : {t | m < bb v k t} ∩ Ioo (0:ℝ) 1 = Ioo s 1 := by
    ext t; simp only [mem_inter_iff, mem_setOf_eq, mem_Ioo]
    constructor
    · rintro ⟨a, b, c'⟩
      refine ⟨?_, c'⟩
      by_contra hc
      exact absurd (h.bb_mono hk (not_lt.1 hc)) (not_le.2 (hs.trans_lt a))
    · rintro ⟨a, b⟩
      have tI : t ∈ Icc (0:ℝ) 1 := ⟨sI.1.trans a.le, b.le⟩
      exact ⟨hs ▸ h.bb_strict hk sI tI a, lt_of_le_of_lt sI.1 a, b⟩
  rw [e, ← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le sI.2, h.int_g hk sI one, hs]
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le sI.2).1 (h.g_ii hk sI one)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact h.g_nonneg hk ⟨lt_of_le_of_lt sI.1 ht.1, ht.2⟩

end Bdd

/-- `∫_a^1 t β'`. -/
noncomputable def Jf (v : ℝ → ℝ) (k : ℕ) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, {t | a < t}.indicator (fun t => ENNReal.ofReal (t * g v k t)) t ∂τ
/-- `∫ 1{m < β t} t β'(t) dt`. -/
noncomputable def Φc (v : ℝ → ℝ) (k : ℕ) (m : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, {t | m < bb v k t}.indicator (fun t => ENNReal.ofReal (t * g v k t)) t ∂τ
/-- The Bregman distance `D(m, β a)` of the paper. -/
noncomputable def breg (v : ℝ → ℝ) (k : ℕ) (m a : ℝ) : ℝ :=
  a * bb v k a + (Jf v k a).toReal - (Φc v k m).toReal + max (m - bb v k 1) 0 - a * m

namespace Bdd
variable (h : Bdd v vb)
include h hk

lemma tg_le {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : t * g v k t ≤ k * vb :=
  (mul_le_of_le_one_left (h.g_nonneg hk ht) ht.2.le).trans (h.g_le hk ht)

lemma fin_ind (s : Set ℝ) :
    ∫⁻ t, s.indicator (fun t => ENNReal.ofReal (t * g v k t)) t ∂τ ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (k * vb)) ENNReal.ofReal_ne_top ?_
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (k * vb)) ?_).trans (by simp)
  filter_upwards [τ_ae_mem] with t ht
  exact (indicator_le_self' (fun _ _ => zero_le) t).trans (ENNReal.ofReal_le_ofReal (h.tg_le hk ht))

lemma Jf_m : Measurable (Jf v k) := by
  have m : Measurable (fun p : ℝ × ℝ => {p : ℝ × ℝ | p.1 < p.2}.indicator
      (fun p => ENNReal.ofReal (p.2 * g v k p.2)) p) :=
    (measurable_snd.mul ((h.g_m hk).comp measurable_snd)).ennreal_ofReal.indicator
      (measurableSet_lt measurable_fst measurable_snd)
  exact m.lintegral_prod_right'
lemma Φc_m : Measurable (Φc v k) := by
  have m : Measurable (fun p : ℝ × ℝ => {p : ℝ × ℝ | p.1 < bb v k p.2}.indicator
      (fun p => ENNReal.ofReal (p.2 * g v k p.2)) p) :=
    (measurable_snd.mul ((h.g_m hk).comp measurable_snd)).ennreal_ofReal.indicator
      (measurableSet_lt measurable_fst ((h.bb_cont hk).measurable.comp measurable_snd))
  exact m.lintegral_prod_right'

lemma Jf_int {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : (Jf v k a).toReal = ∫ t in a..1, t * g v k t := by
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e : {t : ℝ | a < t} ∩ Ioo (0:ℝ) 1 = Ioo a 1 := by
    ext t; simp only [mem_inter_iff, mem_setOf_eq, mem_Ioo]
    exact ⟨fun c => ⟨c.1, c.2.2⟩, fun c => ⟨c.1, lt_of_le_of_lt ha.1 c.1, c.2⟩⟩
  have ms : MeasurableSet {t : ℝ | a < t} := measurableSet_Ioi
  have ii : IntervalIntegrable (fun t => t * g v k t) volume a 1 :=
    (h.g_ii hk ha one).continuousOn_mul continuousOn_id
  have nn : ∀ᵐ t ∂(volume.restrict (Ioo a 1)), 0 ≤ t * g v k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have t0' : 0 < t := lt_of_le_of_lt ha.1 ht.1
    exact mul_nonneg t0'.le (h.g_nonneg hk ⟨t0', ht.2⟩)
  rw [Jf, lintegral_indicator ms, τ, Measure.restrict_restrict ms, e,
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.2).1 ii) nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae nn), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha.2]

lemma Φc_eq {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Φc v k (bb v k s) = Jf v k s := by
  refine lintegral_congr_ae ?_
  filter_upwards [τ_ae_mem] with t ht
  have tI := Ioo_subset_Icc_self ht
  have : bb v k s < bb v k t ↔ s < t := (h.bb_strict hk).lt_iff_lt hs tI
  by_cases c : s < t
  · rw [indicator_of_mem (show t ∈ {t | bb v k s < bb v k t} from this.2 c),
      indicator_of_mem (show t ∈ {t | s < t} from c)]
  · rw [indicator_of_notMem (show t ∉ {t | bb v k s < bb v k t} from fun c' => c (this.1 c')),
      indicator_of_notMem (show t ∉ {t | s < t} from c)]

/-- `(β s - β a)² ≤ 2 k vb ∫_a^s (t - a) β'`. -/
lemma sq_le {a s : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    (bb v k s - bb v k a)^2 ≤ 2 * (k * vb) * ∫ t in a..s, (t - a) * g v k t := by
  set L : ℝ := k * vb with hL
  have L0 : 0 < L := mul_pos (by exact_mod_cast hk) (h.vb0)
  set d := ∫ t in a..s, g v k t with hd
  have ed : bb v k s - bb v k a = d := (h.int_g hk ha hs).symm
  rw [ed]
  have gb : ∀ u w : ℝ, u ∈ Icc (0:ℝ) 1 → w ∈ Icc (0:ℝ) 1 → u ≤ w →
      0 ≤ ∫ t in u..w, g v k t ∧ ∫ t in u..w, g v k t ≤ L * (w - u) := by
    intro u w hu hw huw
    have ae : ∀ᵐ t ∂(volume.restrict (Icc u w)), t ∈ Ioo (0:ℝ) 1 := by
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      filter_upwards [Measure.ae_ne volume (0:ℝ), Measure.ae_ne volume (1:ℝ)] with t n0 n1 ht
      exact ⟨lt_of_le_of_ne (hu.1.trans ht.1) n0.symm, lt_of_le_of_ne (ht.2.trans hw.2) n1⟩
    constructor
    · refine intervalIntegral.integral_nonneg_of_ae_restrict huw ?_
      filter_upwards [ae] with t ht using h.g_nonneg hk ht
    · have := intervalIntegral.integral_mono_ae_restrict huw (h.g_ii hk hu hw)
        (intervalIntegrable_const (c := L)) (by
          filter_upwards [ae] with t ht using h.g_le hk ht)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
      exact this
  have wi : ∀ u w c : ℝ, u ∈ Icc (0:ℝ) 1 → w ∈ Icc (0:ℝ) 1 →
      IntervalIntegrable (fun t => (t - c) * g v k t) volume u w := fun u w c hu hw =>
    (h.g_ii hk hu hw).continuousOn_mul (continuousOn_id.sub continuousOn_const)
  have ci : ∀ u w c : ℝ, IntervalIntegrable (fun t => (t - c) * L) volume u w := fun u w c =>
    (show Continuous fun t : ℝ => (t - c) * L by fun_prop).intervalIntegrable _ _
  have ev : ∀ u w c : ℝ, ∫ t in u..w, (t - c) * L = L * ((w - c)^2 - (u - c)^2) / 2 := by
    intro u w c
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_right (fun t => t) c, integral_id]
    ring
  have mem : ∀ u w c t : ℝ, u ∈ Icc (0:ℝ) 1 → w ∈ Icc (0:ℝ) 1 → t ∈ Ioo u w → t ∈ Ioo (0:ℝ) 1 :=
    fun u w c t hu hw ht => ⟨lt_of_le_of_lt hu.1 ht.1, lt_of_lt_of_le ht.2 hw.2⟩
  -- split of the weighted integral at `c`
  have split : ∀ c ∈ Icc (0:ℝ) 1, ∫ t in a..s, (t - a) * g v k t
      = (∫ t in a..s, (t - c) * g v k t) + (c - a) * d := by
    intro c _
    rw [hd, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (wi a s c ha hs)
      ((h.g_ii hk ha hs).const_mul _)]
    congr 1; funext t; ring
  have key : d^2 / (2 * L) ≤ ∫ t in a..s, (t - a) * g v k t := by
    rcases le_total a s with as | sa
    · obtain ⟨d0, d1⟩ := gb a s ha hs as
      rw [← hd] at d0 d1
      set c := a + d / L with hc
      have q0 : 0 ≤ d / L := div_nonneg d0 L0.le
      have q1 : d / L ≤ s - a := by rw [div_le_iff₀ L0]; linarith
      have ac : a ≤ c := by linarith
      have cs : c ≤ s := by linarith
      have cI : c ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans ac, cs.trans hs.2⟩
      have p1 : ∫ t in a..c, (t - c) * L ≤ ∫ t in a..c, (t - c) * g v k t := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo ac (ci _ _ _) (wi a c c ha cI) (fun t ht => ?_)
        exact mul_le_mul_of_nonpos_left (h.g_le hk (mem a c c t ha cI ht)) (by linarith [ht.2])
      have p2 : 0 ≤ ∫ t in c..s, (t - c) * g v k t := by
        have := intervalIntegral.integral_mono_on_of_le_Ioo cs
          (intervalIntegrable_const (c := (0:ℝ))) (wi c s c cI hs) (fun t ht =>
            mul_nonneg (by linarith [ht.1]) (h.g_nonneg hk (mem c s c t cI hs ht)))
        simpa using this
      rw [ev] at p1
      rw [split c cI, ← intervalIntegral.integral_add_adjacent_intervals (wi a c c ha cI)
        (wi c s c cI hs)]
      have e1 : L * ((c - c)^2 - (a - c)^2) / 2 = -(d^2 / (2*L)) := by
        rw [hc]; field_simp; ring
      have e2 : (c - a) * d = 2 * (d^2 / (2*L)) := by
        rw [hc]; field_simp; ring
      linarith
    · obtain ⟨n0, n1⟩ := gb s a hs ha sa
      have sw : d = -∫ t in s..a, g v k t := by rw [hd, intervalIntegral.integral_symm]
      set n := ∫ t in s..a, g v k t with hn
      set c := a - n / L with hc
      have q0 : 0 ≤ n / L := div_nonneg n0 L0.le
      have q1 : n / L ≤ a - s := by rw [div_le_iff₀ L0]; linarith
      have sc : s ≤ c := by linarith
      have ca : c ≤ a := by linarith
      have cI : c ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans sc, ca.trans ha.2⟩
      have p1 : ∫ t in c..a, (t - c) * g v k t ≤ ∫ t in c..a, (t - c) * L := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo ca (wi c a c cI ha) (ci _ _ _) (fun t ht => ?_)
        exact mul_le_mul_of_nonneg_left (h.g_le hk (mem c a c t cI ha ht)) (by linarith [ht.1])
      have p2 : ∫ t in s..c, (t - c) * g v k t ≤ 0 := by
        have := intervalIntegral.integral_mono_on_of_le_Ioo sc (wi s c c hs cI)
          (intervalIntegrable_const (c := (0:ℝ))) (fun t ht =>
            mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (h.g_nonneg hk (mem s c c t hs cI ht)))
        simpa using this
      rw [ev] at p1
      rw [split c cI, intervalIntegral.integral_symm s a,
        ← intervalIntegral.integral_add_adjacent_intervals (wi s c c hs cI) (wi c a c cI ha), sw]
      have e1 : L * ((a - c)^2 - (c - c)^2) / 2 = n^2 / (2*L) := by
        rw [hc]; field_simp; ring
      have e2 : (c - a) * -n = 2 * (n^2 / (2*L)) := by
        rw [hc]; field_simp; ring
      have e3 : (-n)^2 = n^2 := by ring
      rw [e3]; linarith
  rw [div_le_iff₀ (by positivity)] at key
  linarith

/-- (0.1): `(min(m, β 1) - β a)² ≤ 2 k vb D(m, β a)`. -/
lemma breg_ge {m a : ℝ} (m0 : 0 ≤ m) (ha : a ∈ Icc (0:ℝ) 1) :
    (min m (bb v k 1) - bb v k a)^2 ≤ 2 * (k * vb) * breg v k m a := by
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have main : ∀ s ∈ Icc (0:ℝ) 1, breg v k (bb v k s) a = ∫ t in a..s, (t - a) * g v k t := by
    intro s hs
    have le : bb v k s ≤ bb v k 1 := h.bb_le hk s
    have iit : ∀ u w : ℝ, u ∈ Icc (0:ℝ) 1 → w ∈ Icc (0:ℝ) 1 →
        IntervalIntegrable (fun t => t * g v k t) volume u w := fun u w hu hw =>
      (h.g_ii hk hu hw).continuousOn_mul continuousOn_id
    rw [breg, h.Φc_eq hk hs, max_eq_right (by linarith), h.Jf_int hk ha, h.Jf_int hk hs,
      ← intervalIntegral.integral_add_adjacent_intervals (iit a s ha hs) (iit s 1 hs one)]
    have : ∫ t in a..s, (t - a) * g v k t
        = (∫ t in a..s, t * g v k t) - a * (bb v k s - bb v k a) := by
      rw [← h.int_g hk ha hs, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (iit a s ha hs) ((h.g_ii hk ha hs).const_mul _)]
      congr 1; funext t; ring
    rw [this]; ring
  have low : ∀ m', 0 ≤ m' → m' ≤ bb v k 1 →
      (m' - bb v k a)^2 ≤ 2 * (k * vb) * breg v k m' a := by
    intro m' m0' m1'
    obtain ⟨s, hs, e⟩ := h.bb_surj hk m0' m1'
    rw [← e, main s hs]
    exact h.sq_le hk ha hs
  rcases le_total m (bb v k 1) with c | c
  · rw [min_eq_left c]; exact low m m0 c
  · rw [min_eq_right c]
    refine (low _ (h.bb_nonneg hk 1) le_rfl).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    swap
    · exact mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) h.vb0.le)
    have z : ∀ m', bb v k 1 ≤ m' → Φc v k m' = 0 := by
      intro m' hm'
      have : ∀ t, {t | m' < bb v k t}.indicator (fun t => ENNReal.ofReal (t * g v k t)) t = 0 := fun t =>
        indicator_of_notMem (show t ∉ {t | m' < bb v k t} from not_lt.2 ((h.bb_le hk t).trans hm')) _
      rw [Φc, lintegral_congr this, lintegral_zero]
    unfold breg
    rw [z m c, z _ le_rfl, sub_self, max_self, max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 c)]

lemma breg_nonneg {m a : ℝ} (m0 : 0 ≤ m) (ha : a ∈ Icc (0:ℝ) 1) : 0 ≤ breg v k m a := by
  have h1 := (sq_nonneg _).trans (h.breg_ge hk m0 ha)
  have : 0 < 2 * ((k:ℝ) * vb) :=
    mul_pos two_pos (mul_pos (by exact_mod_cast hk) h.vb0)
  exact nonneg_of_mul_nonneg_right h1 this

/-- Pointwise form of the definition of `D`, all terms non-negative. -/
lemma breg_id {m a : ℝ} (m0 : 0 ≤ m) (ha : a ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal (breg v k m a) + ENNReal.ofReal (a * m) + Φc v k m
      = ENNReal.ofReal (a * bb v k a) + Jf v k a + ENNReal.ofReal (m - bb v k 1) := by
  have fP : Φc v k m ≠ ∞ := h.fin_ind hk _
  have fJ : Jf v k a ≠ ∞ := h.fin_ind hk _
  have e1 : ENNReal.ofReal (m - bb v k 1) = ENNReal.ofReal (max (m - bb v k 1) 0) := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]; exact (max_eq_left zero_le).symm
  have p1 : 0 ≤ a * bb v k a := mul_nonneg ha.1 (h.bb_nonneg hk a)
  have p2 : 0 ≤ a * m := mul_nonneg ha.1 m0
  have p3 := h.breg_nonneg hk m0 ha
  rw [← ENNReal.ofReal_toReal fP, ← ENNReal.ofReal_toReal fJ, e1,
    ← ENNReal.ofReal_add p3 p2, ← ENNReal.ofReal_add (add_nonneg p3 p2) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add p1 ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (add_nonneg p1 ENNReal.toReal_nonneg) (le_max_right _ _)]
  congr 1
  unfold breg; ring

end Bdd
end B81N

/-! ## 4. Theorem 1 -/

namespace B81N
open B73
variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
variable (hk : 1 ≤ k) (G : Play k S R) (v : ℝ → ℝ)

/-- `H_i(d) = P(M_i < d)`. -/
noncomputable def H (i : Fin (k+1)) (d : ℝ) : ℝ := (μ σ ρ k).real {ω | G.M hk i ω < d}

/-- `r_i(t)` bounds the regret of bidder `i` with type `t` against the bids `β(s)`, `s ≤ t`. -/
def Regret (r : Fin (k+1) → ℝ → ℝ) : Prop :=
  ∀ i, ∀ᵐ t ∂τ, ∀ s ∈ Ioc (0:ℝ) t,
    ENNReal.ofReal ((v t - bb v k s) * H σ ρ hk G i (bb v k s)) + G.Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal (r i t)

/-- `ρ = Σ_i ∫ (N-1)/t r_i(t) dt`. -/
noncomputable def wreg (r : Fin (k+1) → ℝ → ℝ) : ℝ≥0∞ :=
  ∑ i, ∫⁻ t, ENNReal.ofReal (k * r i t / t) ∂τ

/-- `Q = Σ_i E D(M_i, β T_i)`. -/
noncomputable def Qt : ℝ≥0∞ :=
  ∑ i, ∫⁻ ω, ENNReal.ofReal (breg v k (G.M hk i ω) (T hk i ω)) ∂(μ σ ρ k)
/-- `D₁ = (N-1) E[V(t_max) - V(t_w) + p (1/t_w - 1/t_max)]`, `V(t) = v(t)/t`. -/
noncomputable def Vd : ℝ≥0∞ :=
  ∫⁻ ω, ∑ i, ENNReal.ofReal (G.q i ω * (k * (v (tmx ω) / tmx ω - v (ω.2 i).1 / (ω.2 i).1))) ∂(μ σ ρ k)
noncomputable def Dp : ℝ≥0∞ :=
  ∫⁻ ω, ∑ i, ENNReal.ofReal (G.q i ω * (k * (G.p ω * ((ω.2 i).1⁻¹ - (tmx ω)⁻¹)))) ∂(μ σ ρ k)
/-- `E[v(t_max) - v(t_w)]`. -/
noncomputable def Tm : ℝ≥0∞ :=
  ∫⁻ ω, ∑ i, ENNReal.ofReal (G.q i ω * (v (tmx ω) - v (ω.2 i).1)) ∂(μ σ ρ k)
/-- Overshoot `Σ_i E (M_i - β 1)⁺`. -/
noncomputable def D4 : ℝ≥0∞ :=
  ∑ i, ∫⁻ ω, ENNReal.ofReal (G.M hk i ω - bb v k 1) ∂(μ σ ρ k)

lemma H_mono (i : Fin (k+1)) : Monotone (H σ ρ hk G i) := fun a b hab =>
  measureReal_mono (fun ω (h : G.M hk i ω < a) => lt_of_lt_of_le h hab)
lemma H0 (i d) : 0 ≤ H σ ρ hk G i d := measureReal_nonneg
lemma H1 (i d) : H σ ρ hk G i d ≤ 1 := measureReal_le_one

lemma type_ae : ∀ᵐ ω ∂(μ σ ρ k), (∀ i : Fin (k+1), (ω.2 i).1 ∈ Ioo (0:ℝ) 1) ∧
    tmx ω ∈ Ioo (0:ℝ) 1 ∧ (∀ i : Fin (k+1), (ω.2 i).1 ≤ tmx ω) ∧
    (∀ i : Fin (k+1), T hk i ω ∈ Ioo (0:ℝ) 1) := by
  filter_upwards [types_ae_μ (k := k) σ ρ] with ω h
  have le : ∀ i : Fin (k+1), (ω.2 i).1 ≤ tmx ω := fun i =>
    Finset.le_sup' (fun j => (ω.2 j).1) (Finset.mem_univ i)
  have mem : ∀ (J : Finset (Fin (k+1))) (hJ : J.Nonempty), tm hJ ω.2 ∈ Ioo (0:ℝ) 1 := by
    intro J hJ
    obtain ⟨j, hj⟩ := hJ
    exact ⟨lt_of_lt_of_le (h j).1 (Finset.le_sup' (fun j => (ω.2 j).1) hj),
      (Finset.sup'_lt_iff _).2 (fun i _ => (h i).2)⟩
  exact ⟨h, mem _ _, le, fun i => mem _ _⟩

variable {v} {vb : ℝ}

/-- The slack in the regret condition at `s = t`. -/
noncomputable def xs (r : Fin (k+1) → ℝ → ℝ) (i : Fin (k+1)) (t : ℝ) : ℝ :=
  v t * (G.W σ ρ i t).toReal - (G.Pay σ ρ i t).toReal + r i t
    - (v t - bb v k t) * H σ ρ hk G i (bb v k t)

lemma xs_m (hv : Bdd v vb) (r : Fin (k+1) → ℝ → ℝ) (rm : ∀ i, Measurable (r i)) (i) :
    Measurable (xs σ ρ hk G (v := v) r i) := by
  have Hm : Measurable (fun t : ℝ => H σ ρ hk G i (bb v k t)) :=
    (H_mono σ ρ hk G i).measurable.comp (hv.bb_cont hk).measurable
  exact (((hv.meas.mul (G.W_meas σ ρ i).ennreal_toReal).sub
    (G.Pay_meas σ ρ i).ennreal_toReal).add (rm i)).sub ((hv.meas.sub (hv.bb_cont hk).measurable).mul Hm)

/-- Real form of the regret condition. -/
lemma reg_real (hv : Bdd v vb) (r : Fin (k+1) → ℝ → ℝ) (r0 : ∀ i t, 0 ≤ r i t)
    (hR : Regret σ ρ hk G v r) (i : Fin (k+1)) :
    ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1 ∧
      G.W σ ρ i t = ENNReal.ofReal (G.W σ ρ i t).toReal ∧
      G.Pay σ ρ i t = ENNReal.ofReal (G.Pay σ ρ i t).toReal ∧
      0 ≤ xs σ ρ hk G (v := v) r i t ∧
      ∀ s ∈ Ioc (0:ℝ) t, (v t - bb v k s) * H σ ρ hk G i (bb v k s)
        ≤ xs σ ρ hk G (v := v) r i t + (v t - bb v k t) * H σ ρ hk G i (bb v k t) := by
  filter_upwards [hR i, τ_ae_mem] with t ht hI
  have hW : G.W σ ρ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t)
  have fin : ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal (r i t) ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW, ENNReal.ofReal_ne_top⟩
  have hP : G.Pay σ ρ i t ≠ ∞ :=
    ne_top_of_le_ne_top fin (le_trans le_add_self (ht t ⟨hI.1, le_rfl⟩))
  have vp := (hv.pos t hI).le
  have each : ∀ s ∈ Ioc (0:ℝ) t, (v t - bb v k s) * H σ ρ hk G i (bb v k s)
      + (G.Pay σ ρ i t).toReal ≤ v t * (G.W σ ρ i t).toReal + r i t := by
    intro s hs
    have sb : 0 ≤ v t - bb v k s := by
      have h1 := hv.bb_mono hk hs.2
      have h2 := hv.sub_beta hk hI
      have : 0 ≤ v t / (k+1) := div_nonneg vp (by positivity)
      linarith
    have h0 : 0 ≤ (v t - bb v k s) * H σ ρ hk G i (bb v k s) := mul_nonneg sb (H0 _ _ _ _ _ _)
    have := ENNReal.toReal_mono fin (ht s hs)
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hP, ENNReal.toReal_ofReal h0,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal vp, ENNReal.toReal_ofReal (r0 i t)] at this
  refine ⟨hI, (ENNReal.ofReal_toReal hW).symm, (ENNReal.ofReal_toReal hP).symm, ?_, fun s hs => ?_⟩
  · have := each t ⟨hI.1, le_rfl⟩
    unfold xs; linarith
  · have := each s hs
    unfold xs; linarith

include hk in
/-- **Theorem 1**, with `D₁ = Vd + Dp`: `Q + D₁ ≤ ρ + (N-1) E[v(t_max) - v(t_w)]`, the overshoot
and `D₁` are at most `ρ`, and `Σ_i ∫ (N-1) x_i(t)/t ≤ ρ`. -/
theorem master (hv : Bdd v vb) (r : Fin (k+1) → ℝ → ℝ) (rm : ∀ i, Measurable (r i))
    (r0 : ∀ i t, 0 ≤ r i t) (hR : Regret σ ρ hk G v r) (hρ : wreg r ≠ ∞) :
    Qt σ ρ hk G v + (Vd σ ρ G v + Dp σ ρ G) ≤ wreg r + (k:ℝ≥0∞) * Tm σ ρ G v ∧
    D4 σ ρ hk G v ≤ wreg r ∧ Vd σ ρ G v + Dp σ ρ G ≤ wreg r ∧
    ∑ i, ∫⁻ t, ENNReal.ofReal (k * xs σ ρ hk G (v := v) r i t / t) ∂τ ≤ wreg r := by
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have vm := hv.meas
  have bm' := (hv.bb_cont hk).measurable
  have gm := hv.g_m hk
  set x := xs σ ρ hk G (v := v) r with hx
  have xm : ∀ i, Measurable (x i) := fun i => xs_m σ ρ hk G hv r rm i
  have Hm : ∀ i, Measurable (fun t : ℝ => H σ ρ hk G i (bb v k t)) := fun i =>
    (H_mono σ ρ hk G i).measurable.comp bm'
  have pt := fun i => reg_real σ ρ hk G hv r r0 hR i
  have qm : ∀ i, Measurable (fun ω => ENNReal.ofReal (G.q i ω)) := fun i =>
    (G.hqm i).ennreal_ofReal
  have Mm : ∀ i, Measurable (fun ω => ENNReal.ofReal (G.M hk i ω)) := fun i =>
    (G.Mm hk i).ennreal_ofReal
  have qbm : ∀ i, Measurable (fun ω => ENNReal.ofReal (G.q i ω * G.b i ω)) := fun i =>
    ((G.hqm i).mul (G.bm i)).ennreal_ofReal
  have sumq : ∀ ω, ∑ i, ENNReal.ofReal (G.q i ω) = 1 := fun ω => by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => G.hq0 i ω), G.hq1, ENNReal.ofReal_one]
  have am' : ∀ i : Fin (k+1), Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) := fun i => am i
  have fW : ∀ (i : Fin (k+1)) (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ ω, ENNReal.ofReal (G.q i ω) * f (ω.2 i).1 ∂(μ σ ρ k) = ∫⁻ t, f t * G.W σ ρ i t ∂τ :=
    fun i f hf => fubini_type σ ρ i _ (qm i) f hf
  have fP : ∀ (i : Fin (k+1)) (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ ω, ENNReal.ofReal (G.q i ω * G.b i ω) * f (ω.2 i).1 ∂(μ σ ρ k) = ∫⁻ t, f t * G.Pay σ ρ i t ∂τ :=
    fun i f hf => fubini_type σ ρ i _ (qbm i) f hf
  have sumW : ∀ (f : ℝ → ℝ≥0∞), Measurable f → ∑ i, ∫⁻ t, f t * G.W σ ρ i t ∂τ
      = ∫⁻ ω, ∑ i, ENNReal.ofReal (G.q i ω) * f (ω.2 i).1 ∂(μ σ ρ k) := by
    intro f hf
    rw [lintegral_finsetSum _ (fun i _ => (show Measurable (fun ω =>
      ENNReal.ofReal (G.q i ω) * f (ω.2 i).1) from (qm i).mul (hf.comp (am' i))))]
    exact Finset.sum_congr rfl (fun i _ => (fW i f hf).symm)
  set Xw := ∑ i, ∫⁻ t, ENNReal.ofReal (k * x i t / t) ∂τ with hXwd
  set Xs := ∑ i, ∫⁻ t, ENNReal.ofReal (x i t) ∂τ with hXsd
  set Rs := ∑ i, ∫⁻ t, ENNReal.ofReal (r i t) ∂τ with hRsd
  set K1 := ∑ i, ∫⁻ t, ENNReal.ofReal (k / t) * G.Pay σ ρ i t ∂τ with hK1d
  set K2 := (k:ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal (tmx ω)⁻¹ * ENNReal.ofReal (G.p ω) ∂(μ σ ρ k) with hK2d
  set Gs := ∑ i, ∫⁻ t, ENNReal.ofReal (g v k t * H σ ρ hk G i (bb v k t)) ∂τ with hGsd
  set Vw := ∑ i, ∫⁻ t, ENNReal.ofReal (k * (v t / t)) * G.W σ ρ i t ∂τ with hVwd
  set B := ∑ i, ∫⁻ ω, ENNReal.ofReal (G.M hk i ω) ∂(μ σ ρ k) with hBd
  set Bc := ∑ i, ∫⁻ ω, ENNReal.ofReal (1 - T hk i ω) * ENNReal.ofReal (G.M hk i ω) ∂(μ σ ρ k) with hBcd
  set Tb := ∑ i, ∫⁻ ω, ENNReal.ofReal (T hk i ω * G.M hk i ω) ∂(μ σ ρ k) with hTbd
  set Ep := ∑ i, ∫⁻ t, G.Pay σ ρ i t ∂τ with hEpd
  set Vtw := ∑ i, ∫⁻ t, ENNReal.ofReal (v t) * G.W σ ρ i t ∂τ with hVtwd
  set Vt := ∫⁻ ω, ENNReal.ofReal (v (tmx ω)) ∂(μ σ ρ k) with hVtd
  set Ts := ∑ i, ∫⁻ ω, Φc v k (G.M hk i ω) ∂(μ σ ρ k) with hTsd
  -- Ts in two forms
  have ind : ∀ (i : Fin (k+1)) (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ ω, ∫⁻ t, {t | G.M hk i ω < bb v k t}.indicator f t ∂τ ∂(μ σ ρ k)
        = ∫⁻ t, f t * ENNReal.ofReal (H σ ρ hk G i (bb v k t)) ∂τ := by
    intro i f hf
    have ms : MeasurableSet {p : (S × (Fin (k+1) → ℝ × R)) × ℝ | G.M hk i p.1 < bb v k p.2} :=
      measurableSet_lt ((G.Mm hk i).comp measurable_fst) (bm'.comp measurable_snd)
    have m : Measurable (Function.uncurry fun (ω : S × (Fin (k+1) → ℝ × R)) (t : ℝ) =>
        {t | G.M hk i ω < bb v k t}.indicator f t) := (hf.comp measurable_snd).indicator ms
    rw [lintegral_lintegral_swap m.aemeasurable]
    refine lintegral_congr (fun t => ?_)
    have e : (fun ω => {t | G.M hk i ω < bb v k t}.indicator f t)
        = {ω | G.M hk i ω < bb v k t}.indicator (fun _ => f t) := rfl
    rw [e, lintegral_indicator_const (measurableSet_lt (G.Mm hk i) measurable_const), H,
      ofReal_measureReal]
  have tsm : ∀ i : Fin (k+1), Measurable (fun t => ENNReal.ofReal (t * g v k t * H σ ρ hk G i (bb v k t))) :=
    fun i => ((measurable_id.mul gm).mul (Hm i)).ennreal_ofReal
  have Ts2 : Ts = ∑ i, ∫⁻ t, ENNReal.ofReal (t * g v k t * H σ ρ hk G i (bb v k t)) ∂τ := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine (ind i (fun t => ENNReal.ofReal (t * g v k t))
      (measurable_id.mul gm).ennreal_ofReal).trans (lintegral_congr_ae ?_)
    filter_upwards [τ_ae_mem] with t ht
    rw [← ENNReal.ofReal_mul (mul_nonneg ht.1.le (hv.g_nonneg hk ht))]
  have GsE : Gs = ∑ i, ∫⁻ ω, ENNReal.ofReal (bb v k 1 - G.M hk i ω) ∂(μ σ ρ k) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : ∫⁻ t, ENNReal.ofReal (g v k t * H σ ρ hk G i (bb v k t)) ∂τ
        = ∫⁻ t, ENNReal.ofReal (g v k t) * ENNReal.ofReal (H σ ρ hk G i (bb v k t)) ∂τ := by
      refine lintegral_congr_ae ?_
      filter_upwards [τ_ae_mem] with t ht
      rw [ENNReal.ofReal_mul (hv.g_nonneg hk ht)]
    rw [h1, ← ind i _ gm.ennreal_ofReal]
    exact lintegral_congr (fun ω => hv.gs_pt hk (G.M0 hk i ω))
  -- E1
  have E1 : Xw + K1 + Gs = Vw + wreg r := by
    rw [hXwd, hK1d, hGsd, hVwd, wreg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have m1 : Measurable (fun t => ENNReal.ofReal (k * x i t / t)) :=
      ((measurable_const.mul (xm i)).div measurable_id).ennreal_ofReal
    have m2 : Measurable (fun t => ENNReal.ofReal (k / t) * G.Pay σ ρ i t) :=
      (measurable_const.div measurable_id).ennreal_ofReal.mul (G.Pay_meas σ ρ i)
    have m12 : Measurable (fun t => ENNReal.ofReal (k * x i t / t)
        + ENNReal.ofReal (k / t) * G.Pay σ ρ i t) := m1.add m2
    have m4 : Measurable (fun t => ENNReal.ofReal (k * (v t / t)) * G.W σ ρ i t) :=
      (measurable_const.mul (vm.div measurable_id)).ennreal_ofReal.mul (G.W_meas σ ρ i)
    rw [← lintegral_add_left m1, ← lintegral_add_left m12, ← lintegral_add_left m4]
    refine lintegral_congr_ae ?_
    filter_upwards [pt i] with t ⟨hI, hW, hP, hx0, _⟩
    have t0' := hI.1
    have P0 : 0 ≤ (G.Pay σ ρ i t).toReal := ENNReal.toReal_nonneg
    have W0 : 0 ≤ (G.W σ ρ i t).toReal := ENNReal.toReal_nonneg
    have gH : 0 ≤ g v k t * H σ ρ hk G i (bb v k t) := mul_nonneg (hv.g_nonneg hk hI) (H0 _ _ _ _ _ _)
    have a1 : 0 ≤ k * x i t / t := div_nonneg (mul_nonneg k0 hx0) t0'.le
    have a2 : 0 ≤ k / t * (G.Pay σ ρ i t).toReal := mul_nonneg (div_nonneg k0 t0'.le) P0
    have a3 : 0 ≤ k * (v t / t) := mul_nonneg k0 (div_nonneg (hv.pos t hI).le t0'.le)
    rw [hP, hW, ← ENNReal.ofReal_mul (div_nonneg k0 t0'.le), ← ENNReal.ofReal_add a1 a2,
      ← ENNReal.ofReal_add (add_nonneg a1 a2) gH, ← ENNReal.ofReal_mul a3,
      ← ENNReal.ofReal_add (mul_nonneg a3 W0) (div_nonneg (mul_nonneg k0 (r0 i t)) t0'.le)]
    congr 1
    simp only [hx, xs, g]; field_simp; ring
  -- E2
  have E2 : Gs + B = ENNReal.ofReal ((k+1) * bb v k 1) + D4 σ ρ hk G v := by
    have b1 : 0 ≤ bb v k 1 := hv.bb_nonneg hk 1
    have one : ENNReal.ofReal ((k+1) * bb v k 1)
        = ∑ i : Fin (k+1), ∫⁻ ω, ENNReal.ofReal (bb v k 1) ∂(μ σ ρ k) := by
      simp only [lintegral_const, measure_univ, mul_one, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity), show (k:ℝ) + 1 = ((k+1 : ℕ):ℝ) by push_cast; ring,
        ENNReal.ofReal_natCast]
    rw [GsE, hBd, D4, one, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← lintegral_add_right _ (Mm i), ← lintegral_add_left measurable_const]
    refine lintegral_congr (fun ω => ?_)
    have m0 := G.M0 hk i ω
    rcases le_total (G.M hk i ω) (bb v k 1) with c | c
    · rw [ENNReal.ofReal_of_nonpos (show G.M hk i ω - bb v k 1 ≤ 0 by linarith), add_zero,
        ← ENNReal.ofReal_add (by linarith) m0]
      congr 1; ring
    · rw [ENNReal.ofReal_of_nonpos (show bb v k 1 - G.M hk i ω ≤ 0 by linarith), zero_add,
        ← ENNReal.ofReal_add b1 (by linarith)]
      congr 1; ring
  -- E3
  have tae := type_ae σ ρ hk
  have Vdm : Measurable (fun ω => ∑ i, ENNReal.ofReal
      (G.q i ω * (k * (v (tmx ω) / tmx ω - v (ω.2 i).1 / (ω.2 i).1)))) := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact ((G.hqm i).mul (measurable_const.mul (((vm.comp tmx_m).div tmx_m).sub
      ((vm.comp (am' i)).div (am' i))))).ennreal_ofReal
  have Vmax : ∫⁻ ω, ENNReal.ofReal (k * (v (tmx ω) / tmx ω)) ∂(μ σ ρ k)
      = ENNReal.ofReal ((k+1) * bb v k 1) := by
    have h1 := lint_law_max (k := k) σ ρ (fun t => ENNReal.ofReal (k * (v t / t)))
      (measurable_const.mul (vm.div measurable_id)).ennreal_ofReal
    have h2 : ∫⁻ t, ENNReal.ofReal (((k+1 : ℕ):ℝ) * t^k) * ENNReal.ofReal (k * (v t / t)) ∂τ
        = ∫⁻ t, ENNReal.ofReal ((k+1) * k * (t^(k-1) * v t)) ∂τ := by
      refine lintegral_congr_ae ?_
      filter_upwards [τ_ae_mem] with t ht
      rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _))]
      congr 1
      have e : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have := ht.1.ne'
      rw [e]; push_cast; field_simp
    have i1 := hv.value.integrableOn_w hk (a := 0) (b := 1) le_rfl le_rfl
    have i2 : IntegrableOn (fun t => ((k:ℝ)+1) * k * (t^(k-1) * v t)) (Ioo 0 1) := i1.const_mul _
    have nn : ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)), 0 ≤ ((k:ℝ)+1) * k * (t^(k-1) * v t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht.1.le _) (hv.pos t ht).le)
    have h3 : ∫⁻ t, ENNReal.ofReal ((k+1) * k * (t^(k-1) * v t)) ∂τ
        = ENNReal.ofReal ((k+1) * bb v k 1) := by
      unfold τ
      rw [← ofReal_integral_eq_lintegral_ofReal i2 nn, integral_const_mul,
        hv.cl ⟨zero_le_one, le_rfl⟩]
      unfold beta
      rw [one_pow, div_one]
      congr 1; ring
    exact h1.trans (h2.trans h3)
  have E3V : Vw + Vd σ ρ G v = ENNReal.ofReal ((k+1) * bb v k 1) := by
    rw [hVwd, sumW (fun t => ENNReal.ofReal (k * (v t / t)))
      (measurable_const.mul (vm.div measurable_id)).ennreal_ofReal, Vd, ← Vmax,
      ← lintegral_add_right _ Vdm]
    refine lintegral_congr_ae ?_
    filter_upwards [tae] with ω ⟨ha, hm, hle, _⟩
    have e : ∀ i, ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (k * (v (ω.2 i).1 / (ω.2 i).1))
        + ENNReal.ofReal (G.q i ω * (k * (v (tmx ω) / tmx ω - v (ω.2 i).1 / (ω.2 i).1)))
        = ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (k * (v (tmx ω) / tmx ω)) := by
      intro i
      have q0 := G.hq0 i ω
      have mono := hv.ratio (ha i) hm (hle i)
      simp only at mono
      have d0 : 0 ≤ k * (v (tmx ω) / tmx ω - v (ω.2 i).1 / (ω.2 i).1) :=
        mul_nonneg k0 (sub_nonneg.2 mono)
      have a0 : 0 ≤ k * (v (ω.2 i).1 / (ω.2 i).1) :=
        mul_nonneg k0 (div_nonneg (hv.pos _ (ha i)).le (ha i).1.le)
      rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (mul_nonneg q0 a0) (mul_nonneg q0 d0),
        ← ENNReal.ofReal_mul q0]
      congr 1; ring
    rw [← Finset.sum_add_distrib]
    simp only [e]
    rw [← Finset.sum_mul, sumq, one_mul]
  have E3K : K1 = Dp σ ρ G + K2 := by
    have k1 : K1 = ∫⁻ ω, ∑ i, ENNReal.ofReal (G.q i ω * G.b i ω) * ENNReal.ofReal (k / (ω.2 i).1)
        ∂(μ σ ρ k) := by
      rw [lintegral_finsetSum _ (fun i _ => (show Measurable (fun ω => ENNReal.ofReal
        (G.q i ω * G.b i ω) * ENNReal.ofReal (k / (ω.2 i).1)) from
        (qbm i).mul (measurable_const.div (am' i)).ennreal_ofReal))]
      exact Finset.sum_congr rfl (fun i _ =>
        (fP i _ (measurable_const.div measurable_id).ennreal_ofReal).symm)
    have md : Measurable (fun ω => ∑ i, ENNReal.ofReal
        (G.q i ω * (k * (G.p ω * ((ω.2 i).1⁻¹ - (tmx ω)⁻¹))))) := by
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact ((G.hqm i).mul (measurable_const.mul (G.pm.mul
        ((am' i).inv.sub tmx_m.inv)))).ennreal_ofReal
    have mk2 : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) =>
        ENNReal.ofReal (tmx ω)⁻¹ * ENNReal.ofReal (G.p ω)) :=
      tmx_m.inv.ennreal_ofReal.mul G.pm.ennreal_ofReal
    rw [k1, Dp, hK2d, ← lintegral_const_mul _ mk2, ← lintegral_add_left md]
    refine lintegral_congr_ae ?_
    filter_upwards [tae] with ω ⟨ha, hm, hle, _⟩
    have p0 := G.p0 ω
    have M0' := hm.1
    have e : ∀ i, ENNReal.ofReal (G.q i ω * G.b i ω) * ENNReal.ofReal (k / (ω.2 i).1)
        = ENNReal.ofReal (G.q i ω * (k * (G.p ω * ((ω.2 i).1⁻¹ - (tmx ω)⁻¹))))
          + ENNReal.ofReal (G.q i ω) * ((k:ℝ≥0∞) * (ENNReal.ofReal (tmx ω)⁻¹ * ENNReal.ofReal (G.p ω))) := by
      intro i
      have q0 := G.hq0 i ω
      have t0' := (ha i).1
      have d0 : 0 ≤ (ω.2 i).1⁻¹ - (tmx ω)⁻¹ := sub_nonneg.2 (inv_anti₀ t0' (hle i))
      have b0 : 0 ≤ (tmx ω)⁻¹ := inv_nonneg.2 M0'.le
      rw [G.q_b, ← ENNReal.ofReal_mul (mul_nonneg q0 p0), ← ENNReal.ofReal_natCast k,
        ← ENNReal.ofReal_mul b0, ← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_mul q0,
        ← ENNReal.ofReal_add (mul_nonneg q0 (mul_nonneg k0 (mul_nonneg p0 d0)))
          (mul_nonneg q0 (mul_nonneg k0 (mul_nonneg b0 p0)))]
      congr 1; ring
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sumq, one_mul]
  -- K and K'
  have KB : B ≤ K2 := by
    have fin : ∫⁻ t, ENNReal.ofReal (t^k) * ENNReal.ofReal t⁻¹ ∂τ ≠ ∞ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      refine (lintegral_mono_ae (g := fun _ => 1) ?_).trans (by simp)
      filter_upwards [τ_ae_mem] with t ht
      rw [← ENNReal.ofReal_mul (pow_nonneg ht.1.le _)]
      refine ENNReal.ofReal_le_one.2 ?_
      have e : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [e, mul_inv_cancel_right₀ ht.1.ne']
      exact pow_le_one₀ ht.1.le ht.2.le
    have := key σ ρ hk G (fun t => ENNReal.ofReal t⁻¹) measurable_inv.ennreal_ofReal fin
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl (fun i _ => lintegral_congr_ae ?_)
    filter_upwards [tae] with ω ⟨_, _, _, hT⟩
    have t0' := (hT i).1
    rw [← ENNReal.ofReal_mul t0'.le, mul_inv_cancel₀ t0'.ne', ENNReal.ofReal_one, one_mul]
  have KP : (k:ℝ≥0∞) * Ep + Bc ≤ K2 := by
    have fin : ∫⁻ t, ENNReal.ofReal (t^k) * ENNReal.ofReal (t⁻¹ - 1) ∂τ ≠ ∞ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      refine (lintegral_mono_ae (g := fun _ => 1) ?_).trans (by simp)
      filter_upwards [τ_ae_mem] with t ht
      rw [← ENNReal.ofReal_mul (pow_nonneg ht.1.le _)]
      refine ENNReal.ofReal_le_one.2 ?_
      have e : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have e2 : t^(k-1) * t * (t⁻¹ - 1) = t^(k-1) * (1 - t) := by
        have := ht.1.ne'; field_simp
      rw [e, e2]
      exact mul_le_one₀ (pow_le_one₀ ht.1.le ht.2.le) (by linarith [ht.2]) (by linarith [ht.1])
    have h := key σ ρ hk G (fun t => ENNReal.ofReal (t⁻¹ - 1))
      (measurable_inv.sub_const 1).ennreal_ofReal fin
    have bc : Bc = ∑ i, ∫⁻ ω, (ENNReal.ofReal (T hk i ω) * ENNReal.ofReal ((T hk i ω)⁻¹ - 1))
        * ENNReal.ofReal (G.M hk i ω) ∂(μ σ ρ k) := by
      refine Finset.sum_congr rfl (fun i _ => lintegral_congr_ae ?_)
      filter_upwards [tae] with ω ⟨_, _, _, hT⟩
      have t0' := (hT i).1
      rw [← ENNReal.ofReal_mul t0'.le, mul_sub, mul_inv_cancel₀ t0'.ne', mul_one]
    have ep : Ep = ∫⁻ ω, ENNReal.ofReal (G.p ω) ∂(μ σ ρ k) := by
      have : ∀ i, ∫⁻ t, G.Pay σ ρ i t ∂τ = ∫⁻ ω, ENNReal.ofReal (G.q i ω * G.b i ω) ∂(μ σ ρ k) := by
        intro i
        have := fP i (fun _ => 1) measurable_const
        simpa using this.symm
      simp only [hEpd, this]
      rw [← lintegral_finsetSum _ (fun i _ => qbm i)]
      refine lintegral_congr (fun ω => ?_)
      have : ∀ i, ENNReal.ofReal (G.q i ω * G.b i ω)
          = ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (G.p ω) := fun i => by
        rw [G.q_b, ENNReal.ofReal_mul (G.hq0 i ω)]
      simp only [this]
      rw [← Finset.sum_mul, sumq, one_mul]
    rw [← bc] at h
    have mp : Measurable (fun ω => ENNReal.ofReal (G.p ω)) := G.pm.ennreal_ofReal
    rw [ep]
    refine le_trans (add_le_add le_rfl h) ?_
    rw [← mul_add, hK2d, ← lintegral_add_left mp]
    refine mul_le_mul' le_rfl (le_of_eq (lintegral_congr_ae ?_))
    filter_upwards [tae] with ω ⟨_, hm, _, _⟩
    have : (1:ℝ) ≤ (tmx ω)⁻¹ := one_le_inv_iff₀.2 ⟨hm.1, hm.2.le⟩
    have e : ENNReal.ofReal (tmx ω)⁻¹ = 1 + ENNReal.ofReal ((tmx ω)⁻¹ - 1) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
      congr 1; ring
    rw [e, add_mul, one_mul]
  have Tim : ∀ i : Fin (k+1), Measurable (T hk i : S × (Fin (k+1) → ℝ × R) → ℝ) := fun i => T_m hk i
  have BT : Bc + Tb = B := by
    rw [hBcd, hTbd, hBd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have m1 : Measurable (fun ω => ENNReal.ofReal (1 - T hk i ω) * ENNReal.ofReal (G.M hk i ω)) :=
      (measurable_const.sub (Tim i)).ennreal_ofReal.mul (Mm i)
    rw [← lintegral_add_left m1]
    refine lintegral_congr_ae ?_
    filter_upwards [tae] with ω ⟨_, _, _, hT⟩
    have t0' := (hT i).1.le
    have t1 := (hT i).2.le
    have m0 := G.M0 hk i ω
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add
      (mul_nonneg (by linarith) m0) (mul_nonneg t0' m0)]
    congr 1; ring
  -- E4
  have Phm : Measurable (Φc v k) := hv.Φc_m hk
  have Jm : Measurable (Jf v k) := hv.Jf_m hk
  have E4 : Qt σ ρ hk G v + Tb + Ts = (k:ℝ≥0∞) * Vt + D4 σ ρ hk G v := by
    have fm : Measurable (fun a => ENNReal.ofReal (a * bb v k a) + Jf v k a) :=
      (measurable_id.mul bm').ennreal_ofReal.add Jm
    have law : ∑ i : Fin (k+1), ∫⁻ ω, (ENNReal.ofReal (T hk i ω * bb v k (T hk i ω))
        + Jf v k (T hk i ω)) ∂(μ σ ρ k) = (k:ℝ≥0∞) * Vt := by
      rw [sum_law_T σ ρ hk _ fm, hVtd, lint_law_max (k := k) σ ρ (fun t => ENNReal.ofReal (v t)) vm.ennreal_ofReal]
      set c : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((k:ℝ) * t^(k-1)) with hc
      have cm : Measurable c := (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal
      have JF : ∫⁻ a, c a * Jf v k a ∂τ = ∫⁻ s, ENNReal.ofReal (s * g v k s * s^k) ∂τ := by
        have m : Measurable (Function.uncurry fun a s : ℝ =>
            c a * {s | a < s}.indicator (fun s => ENNReal.ofReal (s * g v k s)) s) := by
          refine (cm.comp measurable_fst).mul ?_
          exact (measurable_snd.mul (gm.comp measurable_snd)).ennreal_ofReal.indicator
            (measurableSet_lt measurable_fst measurable_snd)
        have h1 : ∫⁻ a, c a * Jf v k a ∂τ = ∫⁻ a, ∫⁻ s, c a
            * {s | a < s}.indicator (fun s => ENNReal.ofReal (s * g v k s)) s ∂τ ∂τ := by
          refine lintegral_congr (fun a => ?_)
          rw [Jf, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [h1, lintegral_lintegral_swap m.aemeasurable]
        refine lintegral_congr_ae ?_
        filter_upwards [τ_ae_mem] with s hs
        have e : (fun a => c a * {s | a < s}.indicator (fun s => ENNReal.ofReal (s * g v k s)) s)
            = (Iio s).indicator (fun a => c a * ENNReal.ofReal (s * g v k s)) := by
          funext a
          by_cases h : a < s
          · rw [indicator_of_mem (show s ∈ {s | a < s} from h),
              indicator_of_mem (show a ∈ Iio s from h)]
          · rw [indicator_of_notMem (show s ∉ {s | a < s} from h),
              indicator_of_notMem (show a ∉ Iio s from h), mul_zero]
        have i1 : ∫⁻ a in Iio s, c a ∂τ = ENNReal.ofReal (s^k) := by
          have es : Iio s ∩ Ioo (0:ℝ) 1 = Ioo 0 s := by
            ext a; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
            exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hs.2⟩⟩
          rw [τ, Measure.restrict_restrict measurableSet_Iio, es]
          have ii : IntegrableOn (fun a : ℝ => (k:ℝ) * a^(k-1)) (Ioo 0 s) :=
            (show Continuous fun a : ℝ => (k:ℝ) * a^(k-1) by fun_prop).integrableOn_Icc.mono_set
              Ioo_subset_Icc_self
          rw [← ofReal_integral_eq_lintegral_ofReal ii, integral_Ioo_pow hk hs.1.le,
            zero_pow (by omega : k ≠ 0), sub_zero]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
          exact mul_nonneg k0 (pow_nonneg ha.1.le _)
        rw [e, lintegral_indicator measurableSet_Iio, lintegral_mul_const _ cm, i1,
          ← ENNReal.ofReal_mul (pow_nonneg hs.1.le _), mul_comm]
      have m1 : Measurable (fun a => c a * ENNReal.ofReal (a * bb v k a)) :=
        cm.mul (measurable_id.mul bm').ennreal_ofReal
      have split : ∫⁻ a, c a * (ENNReal.ofReal (a * bb v k a) + Jf v k a) ∂τ
          = ∫⁻ a, ENNReal.ofReal (k * (a^k * v a)) ∂τ := by
        simp only [mul_add]
        rw [lintegral_add_left m1, JF, ← lintegral_add_left m1]
        refine lintegral_congr_ae ?_
        filter_upwards [τ_ae_mem] with t ht
        have t0' := ht.1
        have c0 : 0 ≤ (k:ℝ) * t^(k-1) := mul_nonneg k0 (pow_nonneg t0'.le _)
        have a1 : 0 ≤ t * bb v k t := mul_nonneg t0'.le (hv.bb_nonneg hk t)
        have a2 : 0 ≤ t * g v k t * t^k :=
          mul_nonneg (mul_nonneg t0'.le (hv.g_nonneg hk ht)) (pow_nonneg t0'.le _)
        rw [hc]; dsimp only
        rw [← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_add (mul_nonneg c0 a1) a2]
        congr 1
        have e : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
        have := t0'.ne'
        rw [g, e]; field_simp; ring
      have rhs : ∫⁻ t, ENNReal.ofReal (((k+1 : ℕ):ℝ) * t^k) * ENNReal.ofReal (v t) ∂τ
          = ((k+1 : ℕ):ℝ≥0∞) * ∫⁻ t, ENNReal.ofReal (t^k * v t) ∂τ := by
        rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
        refine lintegral_congr_ae ?_
        filter_upwards [τ_ae_mem] with t ht
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (pow_nonneg ht.1.le _), mul_assoc]
      have lhs : ∫⁻ a, ENNReal.ofReal (k * (a^k * v a)) ∂τ
          = (k:ℝ≥0∞) * ∫⁻ t, ENNReal.ofReal (t^k * v t) ∂τ := by
        rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
        refine lintegral_congr (fun t => ?_)
        rw [ENNReal.ofReal_mul k0, ENNReal.ofReal_natCast]
      rw [split, lhs, rhs, mul_left_comm]
    have PhTs : Ts = ∑ i, ∫⁻ ω, Φc v k (G.M hk i ω) ∂(μ σ ρ k) := rfl
    rw [← law, Qt, hTbd, PhTs, D4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have mbr : Measurable (fun ω => ENNReal.ofReal (breg v k (G.M hk i ω) (T hk i ω))) := by
      unfold breg
      exact ((((((Tim i).mul (bm'.comp (Tim i))).add (Jm.comp (Tim i)).ennreal_toReal).sub
        (Phm.comp (G.Mm hk i)).ennreal_toReal).add
        (((G.Mm hk i).sub_const _).max measurable_const)).sub
          ((Tim i).mul (G.Mm hk i))).ennreal_ofReal
    have mtb : Measurable (fun ω => ENNReal.ofReal (T hk i ω * G.M hk i ω)) :=
      ((Tim i).mul (G.Mm hk i)).ennreal_ofReal
    have mbt : Measurable (fun ω => ENNReal.ofReal (breg v k (G.M hk i ω) (T hk i ω))
        + ENNReal.ofReal (T hk i ω * G.M hk i ω)) := mbr.add mtb
    have mrhs : Measurable (fun ω => ENNReal.ofReal (T hk i ω * bb v k (T hk i ω))
        + Jf v k (T hk i ω)) := fm.comp (Tim i)
    rw [← lintegral_add_left mbr, ← lintegral_add_left mbt, ← lintegral_add_left mrhs]
    refine lintegral_congr_ae ?_
    filter_upwards [tae] with ω ⟨_, _, _, hT⟩
    exact hv.breg_id hk (G.M0 hk i ω) (Ioo_subset_Icc_self (hT i))
  -- E5
  have E5 : Ts + (k:ℝ≥0∞) * Ep + (k:ℝ≥0∞) * Xs = (k:ℝ≥0∞) * Vtw + (k:ℝ≥0∞) * Rs := by
    rw [Ts2, hEpd, hXsd, hVtwd, hRsd, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have nt := ENNReal.natCast_ne_top k
    rw [← lintegral_const_mul' _ _ nt, ← lintegral_const_mul' _ _ nt,
      ← lintegral_const_mul' _ _ nt, ← lintegral_const_mul' _ _ nt]
    have m12 : Measurable (fun t => ENNReal.ofReal (t * g v k t * H σ ρ hk G i (bb v k t))
        + (k:ℝ≥0∞) * G.Pay σ ρ i t) := (tsm i).add ((G.Pay_meas σ ρ i).const_mul _)
    have m3 : Measurable (fun t => (k:ℝ≥0∞) * (ENNReal.ofReal (v t) * G.W σ ρ i t)) :=
      (vm.ennreal_ofReal.mul (G.W_meas σ ρ i)).const_mul _
    rw [← lintegral_add_left (tsm i), ← lintegral_add_left m12, ← lintegral_add_left m3]
    refine lintegral_congr_ae ?_
    filter_upwards [pt i] with t ⟨hI, hW, hP, hx0, _⟩
    have t0' := hI.1
    have P0 : 0 ≤ (G.Pay σ ρ i t).toReal := ENNReal.toReal_nonneg
    have W0 : 0 ≤ (G.W σ ρ i t).toReal := ENNReal.toReal_nonneg
    have G0 : 0 ≤ t * g v k t * H σ ρ hk G i (bb v k t) :=
      mul_nonneg (mul_nonneg t0'.le (hv.g_nonneg hk hI)) (H0 _ _ _ _ _ _)
    have v0 := (hv.pos t hI).le
    rw [hP, hW, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_add G0
      (mul_nonneg k0 P0), ← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_add
      (add_nonneg G0 (mul_nonneg k0 P0)) (mul_nonneg k0 hx0), ← ENNReal.ofReal_mul v0,
      ← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_add
      (mul_nonneg k0 (mul_nonneg v0 W0)) (mul_nonneg k0 (r0 i t))]
    congr 1
    have := t0'.ne'
    simp only [hx, xs, g]; field_simp; ring
  -- E6
  have E6 : Vtw + Tm σ ρ G v = Vt := by
    have mw : Measurable (fun ω => ∑ i, ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (v (ω.2 i).1)) :=
      Finset.measurable_sum _ (fun i _ => (qm i).mul (vm.comp (am' i)).ennreal_ofReal)
    rw [hVtwd, sumW (fun t => ENNReal.ofReal (v t)) vm.ennreal_ofReal, Tm, hVtd, ← lintegral_add_left mw]
    refine lintegral_congr_ae ?_
    filter_upwards [tae] with ω ⟨ha, hm, hle, _⟩
    have e : ∀ i, ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (v (ω.2 i).1)
        + ENNReal.ofReal (G.q i ω * (v (tmx ω) - v (ω.2 i).1))
        = ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (v (tmx ω)) := by
      intro i
      have q0 := G.hq0 i ω
      have v0 := (hv.pos _ (ha i)).le
      have d0 : 0 ≤ v (tmx ω) - v (ω.2 i).1 := sub_nonneg.2 (hv.value.mono (ha i) hm (hle i))
      rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (mul_nonneg q0 v0) (mul_nonneg q0 d0),
        ← ENNReal.ofReal_mul q0]
      congr 1; ring
    rw [← Finset.sum_add_distrib]
    simp only [e]
    rw [← Finset.sum_mul, sumq, one_mul]
  have XsX : (k:ℝ≥0∞) * Xs ≤ Xw := by
    rw [hXsd, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top k)]
    refine lintegral_mono_ae ?_
    filter_upwards [pt i] with t ⟨hI, _, _, hx0, _⟩
    rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul k0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hI.1]
    exact mul_le_of_le_one_right (mul_nonneg k0 hx0) hI.2.le
  have Rsρ : (k:ℝ≥0∞) * Rs ≤ wreg r := by
    rw [hRsd, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top k)]
    refine lintegral_mono_ae ?_
    filter_upwards [τ_ae_mem] with t hI
    rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul k0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hI.1]
    exact mul_le_of_le_one_right (mul_nonneg k0 (r0 i t)) hI.2.le
  -- finiteness
  have nk := ENNReal.natCast_ne_top k
  have fVt : Vt ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal vb) ENNReal.ofReal_ne_top ?_
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal vb) ?_).trans (by simp)
    filter_upwards [tae] with ω ⟨_, hm, _, _⟩
    exact ENNReal.ofReal_le_ofReal (hv.le _ hm)
  have fVw : Vw ≠ ∞ := (ENNReal.add_ne_top.1 (E3V ▸ ENNReal.ofReal_ne_top)).1
  have fVd : Vd σ ρ G v ≠ ∞ := (ENNReal.add_ne_top.1 (E3V ▸ ENNReal.ofReal_ne_top)).2
  have f1 : Xw + K1 + Gs ≠ ∞ := E1 ▸ ENNReal.add_ne_top.2 ⟨fVw, hρ⟩
  obtain ⟨f2, fGs⟩ := ENNReal.add_ne_top.1 f1
  obtain ⟨fX, fK1⟩ := ENNReal.add_ne_top.1 f2
  obtain ⟨fDp, fK2⟩ := ENNReal.add_ne_top.1 (E3K ▸ fK1)
  have fB : B ≠ ∞ := ne_top_of_le_ne_top fK2 KB
  have fD4 : D4 σ ρ hk G v ≠ ∞ := by
    have : ENNReal.ofReal ((k+1) * bb v k 1) + D4 σ ρ hk G v ≠ ∞ := E2 ▸ ENNReal.add_ne_top.2 ⟨fGs, fB⟩
    exact (ENNReal.add_ne_top.1 this).2
  have fBc : Bc ≠ ∞ := ne_top_of_le_ne_top fB (BT ▸ le_self_add)
  have fTb : Tb ≠ ∞ := ne_top_of_le_ne_top fB (BT ▸ le_add_self)
  have fkEp : (k:ℝ≥0∞) * Ep ≠ ∞ := ne_top_of_le_ne_top fK2 (le_trans le_self_add KP)
  have fkXs : (k:ℝ≥0∞) * Xs ≠ ∞ := ne_top_of_le_ne_top fX XsX
  have fkRs : (k:ℝ≥0∞) * Rs ≠ ∞ := ne_top_of_le_ne_top hρ Rsρ
  obtain ⟨fVtw, fTm⟩ := ENNReal.add_ne_top.1 (E6 ▸ fVt)
  have fR5 : (k:ℝ≥0∞) * Vtw + (k:ℝ≥0∞) * Rs ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top nk fVtw, fkRs⟩
  have fTs : Ts ≠ ∞ := (ENNReal.add_ne_top.1 (ENNReal.add_ne_top.1 (E5.symm ▸ fR5)).1).1
  have fQTT : Qt σ ρ hk G v + Tb + Ts ≠ ∞ :=
    E4 ▸ ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top nk fVt, fD4⟩
  have fQT := (ENNReal.add_ne_top.1 fQTT).1
  have fQ := (ENNReal.add_ne_top.1 fQT).1
  -- real equations
  have kr : ((k:ℝ≥0∞)).toReal = k := ENNReal.toReal_natCast k
  have R1 := congrArg ENNReal.toReal E1
  have R2 := congrArg ENNReal.toReal E2
  have R3V := congrArg ENNReal.toReal E3V
  have R3K := congrArg ENNReal.toReal E3K
  have R4 := congrArg ENNReal.toReal E4
  have R5 := congrArg ENNReal.toReal E5
  have R6 := congrArg ENNReal.toReal E6
  have RB := ENNReal.toReal_mono fK2 KB
  have RP := ENNReal.toReal_mono fK2 KP
  have RT := congrArg ENNReal.toReal BT
  have RX := ENNReal.toReal_mono fX XsX
  have b1 : 0 ≤ ((k:ℝ)+1) * bb v k 1 := mul_nonneg (by positivity) (hv.bb_nonneg hk 1)
  rw [ENNReal.toReal_add f2 fGs, ENNReal.toReal_add fX fK1, ENNReal.toReal_add fVw hρ] at R1
  rw [ENNReal.toReal_add fGs fB, ENNReal.toReal_add ENNReal.ofReal_ne_top fD4,
    ENNReal.toReal_ofReal b1] at R2
  rw [ENNReal.toReal_add fVw fVd, ENNReal.toReal_ofReal b1] at R3V
  rw [ENNReal.toReal_add fDp fK2] at R3K
  rw [ENNReal.toReal_add fQT fTs, ENNReal.toReal_add fQ fTb,
    ENNReal.toReal_add (ENNReal.mul_ne_top nk fVt) fD4, ENNReal.toReal_mul, kr] at R4
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨fTs, fkEp⟩) fkXs, ENNReal.toReal_add fTs fkEp,
    ENNReal.toReal_add (ENNReal.mul_ne_top nk fVtw) fkRs] at R5
  simp only [ENNReal.toReal_mul, kr] at R5
  rw [ENNReal.toReal_add fVtw fTm] at R6
  rw [ENNReal.toReal_add fkEp fBc, ENNReal.toReal_mul, kr] at RP
  rw [ENNReal.toReal_add fBc fTb] at RT
  rw [ENNReal.toReal_mul, kr] at RX
  have nRs : 0 ≤ (k:ℝ) * Rs.toReal := mul_nonneg k0 ENNReal.toReal_nonneg
  have nX : 0 ≤ Xw.toReal := ENNReal.toReal_nonneg
  have nVd : 0 ≤ (Vd σ ρ G v).toReal := ENNReal.toReal_nonneg
  have nDp : 0 ≤ (Dp σ ρ G).toReal := ENNReal.toReal_nonneg
  have nD4 : 0 ≤ (D4 σ ρ hk G v).toReal := ENNReal.toReal_nonneg
  have key1 : Xw.toReal + ((Vd σ ρ G v).toReal + (Dp σ ρ G).toReal) + (D4 σ ρ hk G v).toReal
      ≤ (wreg r).toReal := by linarith
  have key2 : (Qt σ ρ hk G v).toReal + ((Vd σ ρ G v).toReal + (Dp σ ρ G).toReal)
      ≤ (wreg r).toReal + k * (Tm σ ρ G v).toReal := by
    have V6 : (k:ℝ) * Vt.toReal = k * Vtw.toReal + k * (Tm σ ρ G v).toReal := by rw [← R6]; ring
    linarith
  have le_of : ∀ a b : ℝ≥0∞, a ≠ ∞ → b ≠ ∞ → a.toReal ≤ b.toReal → a ≤ b :=
    fun a b ha hb h => (ENNReal.toReal_le_toReal ha hb).1 h
  have fD1 : Vd σ ρ G v + Dp σ ρ G ≠ ∞ := ENNReal.add_ne_top.2 ⟨fVd, fDp⟩
  have fkTm : (k:ℝ≥0∞) * Tm σ ρ G v ≠ ∞ := ENNReal.mul_ne_top nk fTm
  refine ⟨le_of _ _ (ENNReal.add_ne_top.2 ⟨fQ, fD1⟩) (ENNReal.add_ne_top.2 ⟨hρ, fkTm⟩) ?_,
    le_of _ _ fD4 hρ (by linarith), le_of _ _ fD1 hρ ?_, le_of _ _ fX hρ (by linarith)⟩
  · rw [ENNReal.toReal_add fQ fD1, ENNReal.toReal_add fVd fDp, ENNReal.toReal_add hρ fkTm,
      ENNReal.toReal_mul, kr]
    exact key2
  · rw [ENNReal.toReal_add fVd fDp]; linarith

end B81N

/-! ## 5. Few low rival bids, and the bound for the highest rival bid -/

namespace B81N
open B73
variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
variable (hk : 1 ≤ k) (G : Play k S R) {v : ℝ → ℝ} {vb : ℝ}

/-- `Λ(θ) = max(1, ln(vb / v(θ/2)))`. -/
noncomputable def Lam (v : ℝ → ℝ) (vb θ : ℝ) : ℝ := max 1 (Real.log (vb / v (θ/2)))

/-- `v(s)(s^k - t^k) - (β(s) s^k - β(t) t^k)` lies between `0` and `(v(s) - v(t))(s^k - t^k)`. -/
lemma Bdd.L_bounds (hv : Bdd v vb) (hk : 1 ≤ k) {t s : ℝ} (t0' : 0 < t) (ts : t ≤ s) (s1 : s < 1) :
    0 ≤ (v s - bb v k s) * s^k - (v s - bb v k t) * t^k ∧
    (v s - bb v k s) * s^k - (v s - bb v k t) * t^k ≤ (v s - v t) * (s^k - t^k) := by
  have s0' : 0 < s := lt_of_lt_of_le t0' ts
  have sI : s ∈ Ioo (0:ℝ) 1 := ⟨s0', s1⟩
  have tI : t ∈ Ioo (0:ℝ) 1 := ⟨t0', lt_of_le_of_lt ts s1⟩
  have hb := hv.value.block hk (a := t) (b := s) (lo := v t) (hi := v s) t0'.le ts s1.le
    (fun r hr => hv.value.mono tI ⟨t0'.trans hr.1, hr.2.trans s1⟩ hr.1.le)
    (fun r hr => hv.value.mono ⟨t0'.trans hr.1, hr.2.trans s1⟩ sI hr.2.le)
  have diff : s^k * bb v k s - t^k * bb v k t = k * ∫ r in Ioo t s, r^(k-1) * v r := by
    rw [hv.cl (Ioo_subset_Icc_self sI), hv.cl (Ioo_subset_Icc_self tI),
      hv.value.beta_mul hk s0', hv.value.beta_mul hk t0', ← mul_sub]
    congr 1
    have i1 := hv.value.integrableOn_w hk (a := 0) (b := t) le_rfl tI.2.le
    have i2 := hv.value.integrableOn_w hk (a := t) (b := s) t0'.le s1.le
    have : ∫ r in Ioo 0 s, r^(k-1) * v r
        = (∫ r in Ioo 0 t, r^(k-1) * v r) + ∫ r in Ioo t s, r^(k-1) * v r := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo (x := 0) (y := t),
        ← integral_Ioc_eq_integral_Ioo (x := t), ← Ioc_union_Ioc_eq_Ioc t0'.le ts,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((integrableOn_Ioc_iff_integrableOn_Ioo).2 i1)
          ((integrableOn_Ioc_iff_integrableOn_Ioo).2 i2)]
    rw [this]; ring
  have e : (v s - bb v k s) * s^k - (v s - bb v k t) * t^k
      = v s * (s^k - t^k) - (s^k * bb v k s - t^k * bb v k t) := by ring
  rw [e, diff]
  constructor
  · linarith [hb.2]
  · have : (v s - v t) * (s^k - t^k) = v s * (s^k - t^k) - v t * (s^k - t^k) := by ring
    linarith [hb.1]

lemma pow_sub_le' {k : ℕ} {t s : ℝ} (t0' : 0 ≤ t) (ts : t ≤ s) :
    s^k - t^k ≤ k * s^(k-1) * (s - t) := by
  have s0' : 0 ≤ s := t0'.trans ts
  have h := geom_sum₂_mul s t k
  rw [← h]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 ts)
  calc ∑ i ∈ Finset.range k, s ^ i * t ^ (k - 1 - i)
      ≤ ∑ i ∈ Finset.range k, s^(k-1) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have : i + (k - 1 - i) = k - 1 := by rw [Finset.mem_range] at hi; omega
        calc s ^ i * t ^ (k - 1 - i) ≤ s^i * s^(k-1-i) := by gcongr
          _ = s^(k-1) := by rw [← pow_add, this]
    _ = k * s^(k-1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

set_option maxHeartbeats 1000000 in
/-- **Low mass** (in place of Lemma 3 and N4): one deviation of constant step. -/
lemma low_mass (hv : Bdd v vb) (hk : 1 ≤ k) (F x : ℝ → ℝ) (Fm : Monotone F) (F0 : ∀ t, 0 ≤ F t)
    (F1 : ∀ t, F t ≤ 1) (xm : Measurable x) (x0 : ∀ᵐ t ∂τ, 0 ≤ x t) (X : ℝ) (X0 : 0 ≤ X)
    (hX : ∫⁻ t, ENNReal.ofReal (x t / t) ∂τ ≤ ENNReal.ofReal X)
    (h : ∀ δ ∈ Ioc (0:ℝ) (1/8), ∀ᵐ s ∂τ, δ < s →
      (v s - bb v k (s - δ)) * F (s - δ) ≤ x s + (v s - bb v k s) * F s)
    {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) :
    F θ ≤ 2 * θ^k + 16 * ((k:ℝ)+1)^2 * k * Lam v vb θ * X / v θ := by
  obtain ⟨θ0, θ1⟩ := hθ
  set N : ℝ := (k:ℝ)+1 with hN
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith
  have N2 : 2 ≤ N := by linarith
  have N0 : 0 < N := by linarith
  set Λ := Lam v vb θ with hΛ
  have Λ1 : 1 ≤ Λ := le_max_left _ _
  have Λ0 : 0 < Λ := by linarith
  have θI : θ ∈ Ioo (0:ℝ) 1 := ⟨θ0, θ1⟩
  have vθ0 : 0 < v θ := hv.pos θ θI
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = θ / (8 * N * k * Λ) := ⟨_, rfl⟩
  have den : 0 < 8 * N * k * Λ := by positivity
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δe : δ * (8 * N * k * Λ) = θ := by rw [hδ]; field_simp
  have kδ : N * k * Λ * δ ≤ θ / 8 := by nlinarith [δe]
  have kδ1 : (k:ℝ) * δ ≤ θ / 16 := by
    have : 2 * (k*δ) ≤ N * k * Λ * δ := by
      have h1 : 2 * 1 ≤ N * Λ := mul_le_mul N2 Λ1 zero_le_one N0.le
      have := mul_le_mul_of_nonneg_right h1 (mul_nonneg k0.le δ0.le)
      nlinarith
    linarith
  have δθ : δ ≤ θ / 16 := le_trans (le_mul_of_one_le_left δ0.le k1) kδ1
  have δ8 : δ ≤ 1/8 := by linarith
  set γ : ℝ → ℝ := fun u => F u / u^k with hγ
  have γm : Measurable γ := Fm.measurable.div (measurable_id.pow_const _)
  have γ0 : ∀ u, 0 < u → 0 ≤ γ u := fun u hu => div_nonneg (F0 u) (pow_nonneg hu.le _)
  have γb : ∀ u, 0 < u → γ u ≤ 1/u^k := fun u hu =>
    div_le_div_of_nonneg_right (F1 u) (pow_nonneg hu.le _)
  have γint : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable γ volume a b := by
    intro a b ha hab
    refine (intervalIntegrable_const (c := 1/a^k)).mono_fun γm.aestronglyMeasurable ?_
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := lt_trans ha hu.1
    rw [Real.norm_of_nonneg (γ0 u hu0), Real.norm_of_nonneg (by positivity)]
    exact (γb u hu0).trans (one_div_le_one_div_of_le (pow_pos ha _)
      (pow_le_pow_left₀ ha.le hu.1.le _))
  set lv : ℝ → ℝ := fun s => Real.log (v s) with hlv
  have lvm : Measurable lv := Real.measurable_log.comp hv.meas
  have lvint : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 → IntervalIntegrable lv volume a b := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with e | ab
    · rw [e]
    have aI : a ∈ Ioo (0:ℝ) 1 := ⟨ha, lt_of_lt_of_le ab hb⟩
    refine (intervalIntegrable_const (c := max |lv a| |Real.log vb|)).mono_fun
      lvm.aestronglyMeasurable ?_
    rw [uIoc_of_le hab]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [Measure.ae_ne volume (1:ℝ)] with u ne hu
    have uI : u ∈ Ioo (0:ℝ) 1 := ⟨ha.trans hu.1, lt_of_le_of_ne (hu.2.trans hb) ne⟩
    have l1 : lv a ≤ lv u := Real.log_le_log (hv.pos a aI) (hv.value.mono aI uI hu.1.le)
    have l2 : lv u ≤ Real.log vb := Real.log_le_log (hv.pos u uI) (hv.le u uI)
    have M0 : 0 ≤ max |lv a| |Real.log vb| := le_trans (abs_nonneg _) (le_max_left _ _)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg M0, abs_le]
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) l1),
      l2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  -- integrability of x/s
  have hmeas : Measurable (fun s => x s / s) := xm.div measurable_id
  have hnn : ∀ᵐ s ∂τ, 0 ≤ x s / s := by
    filter_upwards [x0, τ_ae_mem] with s h1 h2
    exact div_nonneg h1 h2.1.le
  have hint : Integrable (fun s => x s / s) τ :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnn).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX)
  have hI : ∫ s, x s / s ∂τ ≤ X := by
    have := ofReal_integral_eq_lintegral_ofReal hint hnn
    rw [← this] at hX
    exact (ENNReal.ofReal_le_ofReal_iff X0).1 hX
  have x1 : ∀ a : ℝ, 0 < a → a ≤ 1 → IntervalIntegrable (fun s => x s / s) volume a 1 ∧
      ∫ s in a..1, x s / s ≤ X := by
    intro a ha ha1
    have hτ : volume.restrict (Ioc a 1) ≤ τ := by
      unfold τ
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Measure.restrict_mono (Ioo_subset_Ioo ha.le le_rfl) le_rfl
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).2 (hint.mono_measure hτ), ?_⟩
    rw [intervalIntegral.integral_of_le ha1]
    exact (integral_mono_measure hτ hnn hint).trans hI
  set t1 := θ - δ with ht1
  have t10 : 0 < t1 := by rw [ht1]; linarith
  set Sm := sSup (γ '' Icc t1 1) with hSm
  have bdd : BddAbove (γ '' Icc t1 1) := by
    refine ⟨1/t1^k, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (γb u (lt_of_lt_of_le t10 hu.1)).trans (one_div_le_one_div_of_le (pow_pos t10 _)
      (pow_le_pow_left₀ t10.le hu.1 _))
  have t11 : t1 ≤ 1 := by rw [ht1]; linarith
  have ne : (γ '' Icc t1 1).Nonempty := ⟨_, ⟨1, ⟨t11, le_rfl⟩, rfl⟩⟩
  have leS : ∀ u ∈ Icc t1 1, γ u ≤ Sm := fun u hu => le_csSup bdd ⟨u, hu, rfl⟩
  have S0 : 0 ≤ Sm := (γ0 1 one_pos).trans (leS 1 ⟨t11, le_rfl⟩)
  set E : ℝ := 8 * N^2 * k * Λ * X / (v θ * θ^k) with hE
  have E0 : 0 ≤ E := by
    have : 0 < v θ * θ^k := mul_pos vθ0 (pow_pos θ0 _)
    exact div_nonneg (mul_nonneg (by positivity) X0) this.le
  have bern : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 1 - k * y ≤ (1 - y)^k := by
    intro y y0 y1
    have := one_add_mul_le_pow (a := -y) (by linarith) k
    simpa [sub_eq_add_neg, mul_neg] using this
  have step : ∀ u ∈ Icc t1 1, γ u ≤ max (8/7) (32/21 + Sm/6 + 4*E/3) := by
    intro u hu
    have u0 : 0 < u := lt_of_lt_of_le t10 hu.1
    by_cases hu2 : 1 - 2*δ < u
    · refine le_trans ?_ (le_max_left _ _)
      refine (γb u u0).trans ?_
      have b := bern (2*δ) (by linarith) (by linarith)
      have b2 : (7:ℝ)/8 ≤ 1 - k * (2*δ) := by linarith
      have b3 : (7:ℝ)/8 ≤ u^k :=
        b2.trans (b.trans (pow_le_pow_left₀ (by linarith) hu2.le _))
      rw [div_le_iff₀ (pow_pos u0 _)]; linarith
    push Not at hu2
    refine le_trans ?_ (le_max_right _ _)
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = u + δ := ⟨_, rfl⟩
    have θL : θ ≤ L := by rw [hL]; linarith [hu.1]
    have L1 : L ≤ 1 := by rw [hL]; linarith
    have L0 : 0 < L := lt_of_lt_of_le θ0 θL
    have Lδ : L - δ = u := by rw [hL]; ring
    obtain ⟨xint, xle⟩ := x1 L L0 L1
    have i1 : IntervalIntegrable (fun s => γ (s - δ)) volume L 1 := by
      have := (γint (L - δ) (1 - δ) (by linarith) (by linarith)).comp_sub_right δ
      simpa using this
    have i2 : IntervalIntegrable γ volume L 1 := γint L 1 L0 L1
    have l1 : IntervalIntegrable lv volume L 1 := lvint L 1 L0 L1 le_rfl
    have l2 : IntervalIntegrable (fun s => lv (s - δ)) volume L 1 := by
      have := (lvint (L - δ) (1 - δ) (by linarith) (by linarith) (by linarith)).comp_sub_right δ
      simpa using this
    set C := N * k * δ / L with hC
    set D := N / (v θ * L^(k-1)) with hD
    have C0 : 0 ≤ C := div_nonneg (mul_nonneg (mul_nonneg N0.le k0.le) δ0.le) L0.le
    have D0 : 0 ≤ D := div_nonneg N0.le (mul_nonneg vθ0.le (pow_nonneg L0.le _))
    have i3 : IntervalIntegrable (fun s => Sm * C * (lv s - lv (s - δ))) volume L 1 :=
      (l1.sub l2).const_mul _
    have i4 : IntervalIntegrable (fun s => D * (x s / s)) volume L 1 := xint.const_mul _
    have key : ∫ s in L..1, γ (s - δ)
        ≤ ∫ s in L..1, (γ s + Sm * C * (lv s - lv (s - δ)) + D * (x s / s)) := by
      refine intervalIntegral.integral_mono_ae_restrict L1 i1 ((i2.add i3).add i4) ?_
      have hτ : volume.restrict (Icc L 1) ≤ τ := by
        unfold τ
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact Measure.restrict_mono (Ioo_subset_Ioo L0.le le_rfl) le_rfl
      have mem : ∀ᵐ s ∂(volume.restrict (Icc L 1)), s ∈ Ioo (0:ℝ) 1 := ae_mono hτ τ_ae_mem
      filter_upwards [ae_mono hτ (h δ ⟨δ0, δ8⟩), ae_mono hτ x0, mem,
        ae_restrict_mem measurableSet_Icc] with s hs xs0 sI sL
      have s0' := sI.1
      have td : 0 < s - δ := by linarith [sL.1, hu.1]
      have hs' := hs (by linarith)
      have tI : s - δ ∈ Ioo (0:ℝ) 1 := ⟨td, by linarith [sI.2]⟩
      have vs0 := hv.pos s sI
      have vt0 := hv.pos _ tI
      set π0 := (v s - bb v k s) * s^k with hπ
      have πlb : v s * s^k / N ≤ π0 := by
        have := mul_le_mul_of_nonneg_right (hv.sub_beta hk sI) (pow_nonneg s0'.le k)
        rw [← hN] at this
        have e : v s * s^k / N = v s / N * s^k := by ring
        linarith
      have πpos : 0 < π0 := lt_of_lt_of_le (div_pos (mul_pos vs0 (pow_pos s0' _)) N0) πlb
      obtain ⟨Lf0, Lf1⟩ := hv.L_bounds hk td (by linarith) sI.2 (t := s - δ) (s := s)
      set Lf := π0 - (v s - bb v k (s-δ)) * (s-δ)^k with hLf
      have gS : γ (s - δ) ≤ Sm := leS _ ⟨by linarith [sL.1, hu.1], by linarith [sL.2]⟩
      have g0 := γ0 _ td
      have eF : F (s - δ) = γ (s - δ) * (s - δ)^k := by
        show F (s-δ) = F (s-δ) / (s-δ)^k * (s-δ)^k
        rw [div_mul_cancel₀ _ (pow_ne_zero _ td.ne')]
      have eF' : F s = γ s * s^k := by
        show F s = F s / s^k * s^k
        rw [div_mul_cancel₀ _ (pow_ne_zero _ s0'.ne')]
      have main : γ (s - δ) * π0 ≤ γ s * π0 + γ (s - δ) * Lf + x s := by
        rw [eF, eF'] at hs'
        have e1 : γ (s-δ) * π0 - γ (s-δ) * Lf
            = (v s - bb v k (s-δ)) * (γ (s-δ) * (s-δ)^k) := by rw [hLf]; ring
        have e2 : γ s * π0 = (v s - bb v k s) * (γ s * s^k) := by rw [hπ]; ring
        linarith
      have ratio : Lf ≤ C * (lv s - lv (s - δ)) * π0 := by
        have mono : v (s - δ) ≤ v s := hv.value.mono tI sI (by linarith)
        have dv : 0 ≤ v s - v (s - δ) := sub_nonneg.2 mono
        have dl : (v s - v (s - δ)) / v s ≤ lv s - lv (s - δ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos vt0 vs0)
          rw [Real.log_div vt0.ne' vs0.ne'] at h1
          have e : (v s - v (s - δ)) / v s = 1 - v (s - δ) / v s := by field_simp
          simp only [hlv]; linarith
        have dl0 : 0 ≤ lv s - lv (s - δ) := le_trans (div_nonneg dv vs0.le) dl
        have p := pow_sub_le' (k := k) td.le (show s - δ ≤ s by linarith)
        have p' : s^k - (s-δ)^k ≤ k * s^(k-1) * δ := by
          have e : s - (s - δ) = δ := by ring
          rwa [e] at p
        have h1 : Lf ≤ (v s - v (s - δ)) * (k * s^(k-1) * δ) :=
          Lf1.trans (mul_le_mul_of_nonneg_left p' dv)
        have h2 : (v s - v (s - δ)) * (k * s^(k-1) * δ)
            = (N * k * δ / s) * ((v s - v (s - δ)) / v s) * (v s * s^k / N) := by
          have e : s^k = s^(k-1) * s := by rw [← pow_succ, Nat.sub_add_cancel hk]
          have := vs0.ne'; have := s0'.ne'; have := N0.ne'
          rw [e]; field_simp
        have h3 : N * k * δ / s ≤ C :=
          div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg N0.le k0.le) δ0.le) L0 sL.1
        rw [h2] at h1
        refine h1.trans (mul_le_mul (mul_le_mul h3 dl (div_nonneg dv vs0.le) C0) πlb
          (div_nonneg (mul_nonneg vs0.le (pow_nonneg s0'.le _)) N0.le) (mul_nonneg C0 dl0))
      have dl0 : 0 ≤ C * (lv s - lv (s - δ)) :=
        nonneg_of_mul_nonneg_left (Lf0.trans ratio) πpos
      have xb : x s ≤ D * (x s / s) * π0 := by
        have vθs : v θ ≤ v s := hv.value.mono θI sI (θL.trans sL.1)
        have e : s^k = s^(k-1) * s := by rw [← pow_succ, Nat.sub_add_cancel hk]
        have h1 : v θ * L^(k-1) * s / N ≤ π0 := by
          refine le_trans (div_le_div_of_nonneg_right ?_ N0.le) πlb
          rw [e, mul_assoc]
          exact mul_le_mul vθs (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ L0.le sL.1 _) s0'.le)
            (mul_nonneg (pow_nonneg L0.le _) s0'.le) vs0.le
        have h2 : D * (x s / s) * (v θ * L^(k-1) * s / N) = x s := by
          have := vθ0.ne'; have := s0'.ne'; have := N0.ne'; have := (pow_pos L0 (k-1)).ne'
          rw [hD]; field_simp
        calc x s = D * (x s / s) * (v θ * L^(k-1) * s / N) := h2.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg D0 (div_nonneg xs0 s0'.le))
      have t2 : γ (s - δ) * Lf ≤ Sm * C * (lv s - lv (s - δ)) * π0 := by
        have := mul_le_mul gS ratio Lf0 S0
        refine this.trans_eq ?_; ring
      have : γ (s - δ) * π0 ≤ (γ s + Sm * C * (lv s - lv (s - δ)) + D * (x s / s)) * π0 := by
        have e : (γ s + Sm * C * (lv s - lv (s - δ)) + D * (x s / s)) * π0
            = γ s * π0 + Sm * C * (lv s - lv (s - δ)) * π0 + D * (x s / s) * π0 := by ring
        linarith
      exact le_of_mul_le_mul_right this πpos
    rw [intervalIntegral.integral_add (i2.add i3) i4, intervalIntegral.integral_add i2 i3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub l1 l2, intervalIntegral.integral_comp_sub_right,
      intervalIntegral.integral_comp_sub_right, Lδ] at key
    have uI : u ∈ Ioo (0:ℝ) 1 := ⟨u0, by linarith⟩
    have lsplit : (∫ s in u..(1-δ), lv s) + ∫ s in (1-δ)..1, lv s
        = (∫ s in u..L, lv s) + ∫ s in L..1, lv s := by
      rw [intervalIntegral.integral_add_adjacent_intervals (lvint _ _ u0 (by linarith) (by linarith))
          (lvint _ _ (by linarith) (by linarith) le_rfl),
        intervalIntegral.integral_add_adjacent_intervals (lvint _ _ u0 (by linarith) L1)
          (lvint _ _ L0 L1 le_rfl)]
    have ltail : ∫ s in (1-δ)..1, lv s ≤ δ * Real.log vb := by
      have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by linarith : 1 - δ ≤ 1)
        (lvint (1-δ) 1 (by linarith) (by linarith) le_rfl)
        (intervalIntegrable_const (c := Real.log vb)) (fun s hs => by
          have sI : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
          exact Real.log_le_log (hv.pos s sI) (hv.le s sI))
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      have e : 1 - (1 - δ) = δ := by ring
      rwa [e] at this
    have llow : δ * lv u ≤ ∫ s in u..L, lv s := by
      have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by linarith : u ≤ L)
        (intervalIntegrable_const (c := lv u)) (lvint u L u0 (by linarith) L1) (fun s hs => by
          have sI : s ∈ Ioo (0:ℝ) 1 := ⟨u0.trans hs.1, lt_of_lt_of_le hs.2 L1⟩
          exact Real.log_le_log (hv.pos u uI) (hv.value.mono uI sI hs.1.le))
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      have e : L - u = δ := by rw [hL]; ring
      rwa [e] at this
    have lam0 : Real.log vb - lv u ≤ Λ := by
      have θ2 : θ/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have h1 : lv (θ/2) ≤ lv u := Real.log_le_log (hv.pos _ θ2)
        (hv.value.mono θ2 uI (by linarith [hu.1]))
      have h2 : Real.log vb - lv (θ/2) ≤ Λ := by
        rw [hΛ, Lam, Real.log_div hv.vb0.ne' (hv.pos _ θ2).ne']
        exact le_max_right _ _
      linarith
    have ldiff : (∫ s in L..1, lv s) - ∫ s in u..(1-δ), lv s ≤ δ * Λ := by
      have := mul_le_mul_of_nonneg_left lam0 δ0.le
      nlinarith
    have split : (∫ s in u..(1-δ), γ s) + ∫ s in (1-δ)..1, γ s
        = (∫ s in u..L, γ s) + ∫ s in L..1, γ s := by
      rw [intervalIntegral.integral_add_adjacent_intervals (γint _ _ u0 (by linarith))
          (γint _ _ (by linarith) (by linarith)),
        intervalIntegral.integral_add_adjacent_intervals (γint _ _ u0 (by linarith))
          (γint _ _ L0 L1)]
    have tail : ∫ s in (1-δ)..1, γ s ≤ 8/7 * δ := by
      have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : 1 - δ ≤ 1)
        (γint (1-δ) 1 (by linarith) (by linarith)) (intervalIntegrable_const (c := (8/7:ℝ)))
        (fun s hs => by
          have s0' : 0 < s := by linarith [hs.1]
          refine (γb s s0').trans ?_
          have b := bern δ δ0.le (by linarith)
          have b2 : (7:ℝ)/8 ≤ 1 - k * δ := by linarith
          have b3 : (7:ℝ)/8 ≤ s^k := b2.trans (b.trans (pow_le_pow_left₀ (by linarith) hs.1 _))
          rw [div_le_iff₀ (pow_pos s0' _)]; linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      have e : 1 - (1 - δ) = δ := by ring
      rw [e] at this; linarith
    have low : F u * δ / L^k ≤ ∫ s in u..L, γ s := by
      have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : u ≤ L)
        (intervalIntegrable_const (c := F u / L^k)) (γint u L u0 (by linarith))
        (fun s hs => by
          have s0' : 0 < s := lt_of_lt_of_le u0 hs.1
          exact div_le_div₀ (F0 s) (Fm hs.1) (pow_pos s0' _) (pow_le_pow_left₀ s0'.le hs.2 _))
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      have e : (L - u) * (F u / L^k) = F u * δ / L^k := by rw [hL]; ring
      linarith
    have main : F u * δ / L^k ≤ 8/7 * δ + Sm * C * (δ * Λ) + D * X := by
      have h1 := mul_le_mul_of_nonneg_left ldiff (mul_nonneg S0 C0)
      have h2 := mul_le_mul_of_nonneg_left xle D0
      linarith
    have CΛ : C * Λ ≤ 1/8 := by
      have e : C * Λ = N * k * Λ * δ / L := by rw [hC]; ring
      rw [e, div_le_iff₀ L0]; linarith
    have DX : D * X ≤ E * δ := by
      have e : E * δ = N * X / (v θ * θ^(k-1)) := by
        have e2 : θ^k = θ^(k-1) * θ := by rw [← pow_succ, Nat.sub_add_cancel hk]
        have := vθ0.ne'; have := θ0.ne'; have := (pow_pos θ0 (k-1)).ne'
        have := N0.ne'; have := k0.ne'; have := Λ0.ne'
        rw [hE, hδ, e2]; field_simp
      have e3 : D * X = N * X / (v θ * L^(k-1)) := by rw [hD]; ring
      rw [e, e3]
      exact div_le_div_of_nonneg_left (mul_nonneg N0.le X0) (mul_pos vθ0 (pow_pos θ0 _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ θ0.le θL _) vθ0.le)
    have gL : F u / L^k ≤ 8/7 + Sm/8 + E := by
      have h1 : Sm * C * (δ * Λ) ≤ Sm/8 * δ := by
        have := mul_le_mul_of_nonneg_left CΛ (mul_nonneg S0 δ0.le)
        nlinarith
      have h2 : F u / L^k * δ ≤ (8/7 + Sm/8 + E) * δ := by
        have e1 : F u / L^k * δ = F u * δ / L^k := by ring
        nlinarith
      exact le_of_mul_le_mul_right h2 δ0
    have ratio : L^k ≤ 4/3 * u^k := by
      set y := δ / L with hy
      have y0 : 0 ≤ y := div_nonneg δ0.le L0.le
      have y1 : (k:ℝ) * y ≤ 1/16 := by
        rw [hy, mul_div_assoc', div_le_iff₀ L0]; linarith
      have y2 : y ≤ 1 := le_trans (le_mul_of_one_le_left y0 k1) (y1.trans (by norm_num))
      have eu : u = L * (1 - y) := by rw [hy]; field_simp; linarith
      have b := bern y y0 y2
      have : (3:ℝ)/4 ≤ (1-y)^k := le_trans (by linarith) b
      rw [eu, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left this (pow_nonneg L0.le k)]
    have : γ u ≤ 4/3 * (F u / L^k) := by
      show F u / u^k ≤ 4/3 * (F u / L^k)
      rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos u0 _) (pow_pos L0 _)]
      nlinarith [mul_le_mul_of_nonneg_left ratio (F0 u)]
    linarith [mul_le_mul_of_nonneg_left gL (show (0:ℝ) ≤ 4/3 by norm_num)]
  have Sle : Sm ≤ max (8/7) (32/21 + Sm/6 + 4*E/3) := by
    refine csSup_le ne ?_
    rintro _ ⟨u, hu, rfl⟩
    exact step u hu
  have Sb : Sm ≤ 2 + 2*E := by
    rcases le_max_iff.1 Sle with h2 | h2 <;> linarith
  have h3 := (leS θ ⟨by rw [ht1]; linarith, θ1.le⟩).trans Sb
  have h4 : F θ / θ^k ≤ 2 + 2*E := h3
  rw [div_le_iff₀ (pow_pos θ0 _)] at h4
  have e : (2 + 2*E) * θ^k = 2 * θ^k + 16 * N^2 * k * Λ * X / v θ := by
    have := vθ0.ne'; have := (pow_pos θ0 k).ne'
    rw [hE]; field_simp; ring
  linarith

/-- Bound for the low rival bids in a play: `G_i(θ) ≤ 2 θ^(N-1) + 16 N² Λ ρ / v(θ)`. -/
lemma low_play (hv : Bdd v vb) (hk : 1 ≤ k) (r : Fin (k+1) → ℝ → ℝ) (rm : ∀ i, Measurable (r i))
    (r0 : ∀ i t, 0 ≤ r i t) (hR : Regret σ ρ hk G v r) (hρ : wreg r ≠ ∞) (i : Fin (k+1))
    {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) :
    H σ ρ hk G i (bb v k θ) ≤ 2 * θ^k + 16 * ((k:ℝ)+1)^2 * Lam v vb θ * (wreg r).toReal / v θ := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  set ρw := (wreg r).toReal with hρw
  have ρ0 : 0 ≤ ρw := ENNReal.toReal_nonneg
  have pt := reg_real σ ρ hk G hv r r0 hR i
  obtain ⟨_, _, _, hX⟩ := master σ ρ hk G hv r rm r0 hR hρ
  have xm := xs_m σ ρ hk G hv r rm i
  have XX : ∫⁻ t, ENNReal.ofReal (xs σ ρ hk G (v := v) r i t / t) ∂τ ≤ ENNReal.ofReal (ρw / k) := by
    have h1 : ∫⁻ t, ENNReal.ofReal (k * xs σ ρ hk G (v := v) r i t / t) ∂τ ≤ wreg r :=
      (Finset.single_le_sum (f := fun i => ∫⁻ t, ENNReal.ofReal
        (k * xs σ ρ hk G (v := v) r i t / t) ∂τ) (fun _ _ => zero_le) (Finset.mem_univ i)).trans hX
    have h2 : ∫⁻ t, ENNReal.ofReal (k * xs σ ρ hk G (v := v) r i t / t) ∂τ
        = ENNReal.ofReal k * ∫⁻ t, ENNReal.ofReal (xs σ ρ hk G (v := v) r i t / t) ∂τ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr (fun t => ?_)
      rw [← ENNReal.ofReal_mul k0.le, mul_div_assoc]
    rw [h2] at h1
    have h3 : ENNReal.ofReal k * ENNReal.ofReal (ρw / k) = wreg r := by
      rw [← ENNReal.ofReal_mul k0.le, mul_div_cancel₀ _ k0.ne', hρw, ENNReal.ofReal_toReal hρ]
    rw [← h3] at h1
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 k0).ne' ENNReal.ofReal_ne_top).1 h1
  have := low_mass hv hk (fun t => H σ ρ hk G i (bb v k t)) (xs σ ρ hk G (v := v) r i)
    (fun a b hab => H_mono σ ρ hk G i (hv.bb_mono hk hab)) (fun _ => H0 _ _ _ _ _ _)
    (fun _ => H1 _ _ _ _ _ _) xm (pt.mono (fun t h => h.2.2.2.1)) (ρw / k) (div_nonneg ρ0 k0.le)
    XX (fun δ hδ => by
      filter_upwards [pt] with s ⟨sI, _, _, _, h⟩ hs
      exact h (s - δ) ⟨by linarith, by linarith [hδ.1]⟩) hθ
  have e : 16 * ((k:ℝ)+1)^2 * k * Lam v vb θ * (ρw / k) / v θ
      = 16 * ((k:ℝ)+1)^2 * Lam v vb θ * ρw / v θ := by
    have := k0.ne'; field_simp
  rw [e] at this
  exact this

/-- The explicit bound for `Q`, as a function of `x = ρ` and a free threshold `θ`. -/
noncomputable def Qb (v : ℝ → ℝ) (vb : ℝ) (k : ℕ) (x θ : ℝ) : ℝ :=
  x + vb * (x / bb v k θ + k * (2 * θ^k + 16 * ((k:ℝ)+1)^2 * Lam v vb θ * x / v θ))

lemma Qb_nonneg (hv : Bdd v vb) (hk : 1 ≤ k) {x θ : ℝ} (x0 : 0 ≤ x) (hθ : θ ∈ Ioo (0:ℝ) 1) :
    0 ≤ Qb v vb k x θ := by
  have h1 := hv.bb_nonneg hk θ
  have h2 := hv.pos θ hθ
  have h3 : 0 ≤ Lam v vb θ := le_trans zero_le_one (le_max_left _ _)
  have h4 := hv.vb0
  have h5 := hθ.1
  unfold Qb; positivity

lemma bb_pos (hv : Bdd v vb) (hk : 1 ≤ k) {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) : 0 < bb v k θ := by
  have := hv.bb_strict hk (a := 0) (b := θ) ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hθ) hθ.1
  rwa [hv.bb0 hk] at this

/-- **Theorem 2** for every bounded law of the class. -/
theorem Q_bound (hv : Bdd v vb) (hk : 1 ≤ k) (r : Fin (k+1) → ℝ → ℝ) (rm : ∀ i, Measurable (r i))
    (r0 : ∀ i t, 0 ≤ r i t) (hR : Regret σ ρ hk G v r) (hρ : wreg r ≠ ∞)
    {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) :
    Qt σ ρ hk G v ≤ ENNReal.ofReal (Qb v vb k (wreg r).toReal θ) := by
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have vb0 := hv.vb0
  set z := bb v k θ with hz
  have z0 : 0 < z := bb_pos hv hk hθ
  obtain ⟨hQ, _, hD, _⟩ := master σ ρ hk G hv r rm r0 hR hρ
  have tae := type_ae σ ρ hk
  have am' : ∀ i : Fin (k+1), Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) := fun i => am i
  have vm := hv.meas
  have Vdm : Measurable (fun ω => ∑ i, ENNReal.ofReal
      (G.q i ω * (k * (v (tmx ω) / tmx ω - v (ω.2 i).1 / (ω.2 i).1)))) := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact ((G.hqm i).mul (measurable_const.mul (((vm.comp tmx_m).div tmx_m).sub
      ((vm.comp (am' i)).div (am' i))))).ennreal_ofReal
  have Dpm : Measurable (fun ω => ∑ i, ENNReal.ofReal
      (G.q i ω * (k * (G.p ω * ((ω.2 i).1⁻¹ - (tmx ω)⁻¹))))) := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact ((G.hqm i).mul (measurable_const.mul (G.pm.mul ((am' i).inv.sub tmx_m.inv)))).ennreal_ofReal
  have ms : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | G.M hk 0 ω < z} :=
    measurableSet_lt (G.Mm hk 0) measurable_const
  have eH : (μ σ ρ k) {ω | G.M hk 0 ω < z} = ENNReal.ofReal (H σ ρ hk G 0 z) := by
    rw [H, ofReal_measureReal]
  have Tmb : (k:ℝ≥0∞) * Tm σ ρ G v ≤ Vd σ ρ G v + (ENNReal.ofReal (vb/z) * Dp σ ρ G
      + ENNReal.ofReal (vb * k) * ENNReal.ofReal (H σ ρ hk G 0 z)) := by
    have m2 : Measurable (fun ω => ENNReal.ofReal (vb/z) * ∑ i, ENNReal.ofReal
        (G.q i ω * (k * (G.p ω * ((ω.2 i).1⁻¹ - (tmx ω)⁻¹))))) := Dpm.const_mul _
    have m3 : Measurable (fun ω => ENNReal.ofReal (vb * k)
        * {ω : S × (Fin (k+1) → ℝ × R) | G.M hk 0 ω < z}.indicator 1 ω) :=
      (measurable_one.indicator ms).const_mul _
    have m23 := m2.fun_add m3
    rw [← eH, ← lintegral_indicator_one ms, Tm, Vd, Dp,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top k),
      ← lintegral_add_left m2, ← lintegral_add_left Vdm]
    refine lintegral_mono_ae ?_
    filter_upwards [tae] with ω ⟨ha, hm, hle, _⟩
    have p0 := G.p0 ω
    have sq : ∑ i, G.q i ω = 1 := G.hq1 ω
    have M0' := hm.1
    have each : ∀ i, (k:ℝ≥0∞) * ENNReal.ofReal (G.q i ω * (v (tmx ω) - v (ω.2 i).1))
        ≤ ENNReal.ofReal (G.q i ω * (k * (v (tmx ω) / tmx ω - v (ω.2 i).1 / (ω.2 i).1)))
          + (ENNReal.ofReal (vb/z) * ENNReal.ofReal (G.q i ω * (k * (G.p ω
                * ((ω.2 i).1⁻¹ - (tmx ω)⁻¹))))
            + ENNReal.ofReal (vb * k) * (ENNReal.ofReal (G.q i ω)
              * {ω : S × (Fin (k+1) → ℝ × R) | G.M hk 0 ω < z}.indicator 1 ω)) := by
      intro i
      have q0 := G.hq0 i ω
      have a0 := (ha i).1
      have le := hle i
      set a := (ω.2 i).1 with haa
      set m := tmx ω with hmm
      set V1 := v m / m with hV1
      set V0 := v a / a with hV0
      have V01 : V0 ≤ V1 := hv.ratio (ha i) hm le
      have V0b : V0 ≤ vb := hv.ratio_le hk (ha i)
      have d0 : 0 ≤ a⁻¹ - m⁻¹ := sub_nonneg.2 (inv_anti₀ a0 le)
      set ind : ℝ := if G.M hk 0 ω < z then 1 else 0 with hind
      have ind0 : 0 ≤ ind := by rw [hind]; split <;> norm_num
      have eind : {ω : S × (Fin (k+1) → ℝ × R) | G.M hk 0 ω < z}.indicator (1 : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞) ω
          = ENNReal.ofReal ind := by
        by_cases c : G.M hk 0 ω < z
        · rw [indicator_of_mem (show ω ∈ {ω | G.M hk 0 ω < z} from c), hind, if_pos c]; simp
        · rw [indicator_of_notMem (show ω ∉ {ω | G.M hk 0 ω < z} from c), hind, if_neg c]; simp
      have A1 : 0 ≤ G.q i ω * (k * (V1 - V0)) := mul_nonneg q0 (mul_nonneg k0 (sub_nonneg.2 V01))
      have A2 : 0 ≤ G.q i ω * (k * (G.p ω * (a⁻¹ - m⁻¹))) :=
        mul_nonneg q0 (mul_nonneg k0 (mul_nonneg p0 d0))
      have A3 : 0 ≤ G.q i ω * ind := mul_nonneg q0 ind0
      have c1 : 0 ≤ vb/z := div_nonneg vb0.le z0.le
      have c2 : 0 ≤ vb * k := mul_nonneg vb0.le k0
      have real : k * (G.q i ω * (v m - v a)) ≤ G.q i ω * (k * (V1 - V0))
          + (vb/z * (G.q i ω * (k * (G.p ω * (a⁻¹ - m⁻¹)))) + vb * k * (G.q i ω * ind)) := by
        have e1 : v m = V1 * m := by rw [hV1, div_mul_cancel₀ _ M0'.ne']
        have e0 : v a = V0 * a := by rw [hV0, div_mul_cancel₀ _ a0.ne']
        have h1 : v m - v a ≤ (V1 - V0) + vb * (m - a) := by
          have : v m - v a = (V1 - V0) - (V1 - V0) * (1 - m) + V0 * (m - a) := by
            rw [e1, e0]; ring
          have p1 : 0 ≤ (V1 - V0) * (1 - m) := mul_nonneg (sub_nonneg.2 V01) (by linarith [hm.2])
          have p2 : V0 * (m - a) ≤ vb * (m - a) := mul_le_mul_of_nonneg_right V0b (by linarith)
          linarith
        have h2 : m - a ≤ G.p ω * (a⁻¹ - m⁻¹) / z + ind := by
          by_cases c : z ≤ G.p ω
          · have inv : m - a ≤ a⁻¹ - m⁻¹ := by
              rw [inv_sub_inv a0.ne' M0'.ne', le_div_iff₀ (mul_pos a0 M0')]
              have : a * m ≤ 1 := mul_le_one₀ (le.trans hm.2.le) M0'.le hm.2.le
              nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ m - a by linarith)]
            have : m - a ≤ G.p ω * (a⁻¹ - m⁻¹) / z := by
              rw [le_div_iff₀ z0, mul_comm]
              exact mul_le_mul c inv (by linarith) p0
            linarith
          · have c' : G.M hk 0 ω < z := lt_of_le_of_lt (G.M_le_p hk 0 ω) (not_le.1 c)
            have e : ind = 1 := by rw [hind, if_pos c']
            have : 0 ≤ G.p ω * (a⁻¹ - m⁻¹) / z := div_nonneg (mul_nonneg p0 d0) z0.le
            have := hm.2
            linarith
        have h3 : v m - v a ≤ (V1 - V0) + (vb/z * (G.p ω * (a⁻¹ - m⁻¹)) + vb * ind) := by
          have := mul_le_mul_of_nonneg_left h2 vb0.le
          have e : vb * (G.p ω * (a⁻¹ - m⁻¹) / z + ind)
              = vb/z * (G.p ω * (a⁻¹ - m⁻¹)) + vb * ind := by ring
          linarith
        have := mul_le_mul_of_nonneg_left h3 (mul_nonneg q0 k0)
        nlinarith
      rw [eind, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_mul c1,
        ← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_mul c2,
        ← ENNReal.ofReal_add (mul_nonneg c1 A2) (mul_nonneg c2 A3),
        ← ENNReal.ofReal_add A1 (add_nonneg (mul_nonneg c1 A2) (mul_nonneg c2 A3))]
      exact ENNReal.ofReal_le_ofReal real
    have sumq : ∑ i, ENNReal.ofReal (G.q i ω) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => G.hq0 i ω), sq, ENNReal.ofReal_one]
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i _ => each i)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, sumq, one_mul]
  -- cancel `Vd`
  have fVd : Vd σ ρ G v ≠ ∞ := ne_top_of_le_ne_top hρ (le_trans le_self_add hD)
  have fDp : Dp σ ρ G ≤ wreg r := le_trans le_add_self hD
  have h1 := hQ.trans (add_le_add le_rfl Tmb)
  have h2 : Vd σ ρ G v + (Qt σ ρ hk G v + Dp σ ρ G)
      ≤ Vd σ ρ G v + (wreg r + (ENNReal.ofReal (vb/z) * Dp σ ρ G
        + ENNReal.ofReal (vb * k) * ENNReal.ofReal (H σ ρ hk G 0 z))) := by
    calc Vd σ ρ G v + (Qt σ ρ hk G v + Dp σ ρ G)
        = Qt σ ρ hk G v + (Vd σ ρ G v + Dp σ ρ G) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  have h3 := (ENNReal.add_le_add_iff_left fVd).1 h2
  have h4 : Qt σ ρ hk G v ≤ wreg r + (ENNReal.ofReal (vb/z) * wreg r
      + ENNReal.ofReal (vb * k) * ENNReal.ofReal (2 * θ^k + 16 * ((k:ℝ)+1)^2 * Lam v vb θ
        * (wreg r).toReal / v θ)) := by
    refine le_trans le_self_add (h3.trans (add_le_add le_rfl (add_le_add
      (mul_le_mul' le_rfl fDp) (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)))))
    exact low_play σ ρ G hv hk r rm r0 hR hρ 0 hθ
  refine h4.trans (le_of_eq ?_)
  have x0 : 0 ≤ (wreg r).toReal := ENNReal.toReal_nonneg
  have vθ := hv.pos θ hθ
  have Λ0 : 0 ≤ Lam v vb θ := le_trans zero_le_one (le_max_left _ _)
  have θ0 := hθ.1
  have b1 : 0 ≤ 2 * θ^k + 16 * ((k:ℝ)+1)^2 * Lam v vb θ * (wreg r).toReal / v θ := by positivity
  have c1 : 0 ≤ vb/z := div_nonneg vb0.le z0.le
  have c2 : 0 ≤ vb * k := mul_nonneg vb0.le k0
  conv_lhs => rw [← ENNReal.ofReal_toReal hρ]
  rw [ENNReal.toReal_ofReal x0, ← ENNReal.ofReal_mul c1, ← ENNReal.ofReal_mul c2,
    ← ENNReal.ofReal_add (mul_nonneg c1 x0) (mul_nonneg c2 b1),
    ← ENNReal.ofReal_add x0 (add_nonneg (mul_nonneg c1 x0) (mul_nonneg c2 b1))]
  congr 1
  unfold Qb; ring

/-- **The highest rival bid**: `Σ_i E (min(M_i, β 1) - β(T_i))² ≤ 2 (N-1) vb Q_b`. -/
theorem rival_bound (hv : Bdd v vb) (hk : 1 ≤ k) (r : Fin (k+1) → ℝ → ℝ) (rm : ∀ i, Measurable (r i))
    (r0 : ∀ i t, 0 ≤ r i t) (hR : Regret σ ρ hk G v r) (hρ : wreg r ≠ ∞)
    {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) :
    ∑ i, ∫⁻ ω, ENNReal.ofReal ((min (G.M hk i ω) (bb v k 1) - bb v k (T hk i ω))^2) ∂(μ σ ρ k)
      ≤ ENNReal.ofReal (2 * (k * vb) * Qb v vb k (wreg r).toReal θ) := by
  have c0 : 0 ≤ 2 * ((k:ℝ) * vb) := mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) hv.vb0.le)
  have h1 : ∑ i, ∫⁻ ω, ENNReal.ofReal ((min (G.M hk i ω) (bb v k 1) - bb v k (T hk i ω))^2) ∂(μ σ ρ k)
      ≤ ENNReal.ofReal (2 * (k * vb)) * Qt σ ρ hk G v := by
    rw [Qt, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [type_ae σ ρ hk] with ω ⟨_, _, _, hT⟩
    rw [← ENNReal.ofReal_mul c0]
    exact ENNReal.ofReal_le_ofReal (hv.breg_ge hk (G.M0 hk i ω) (Ioo_subset_Icc_self (hT i)))
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul c0]
  exact mul_le_mul' le_rfl (Q_bound σ ρ G hv hk r rm r0 hR hρ hθ)

end B81N

/-! ## 6. Uniformity in `ρ`, overshoot, zero regret, non-vacuity -/

namespace B81N
open B73
variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
variable (hk : 1 ≤ k) (G : Play k S R) {v : ℝ → ℝ} {vb : ℝ}

/-- `Σ_i E (min(M_i, β 1) - β(T_i))²`: distance of the highest rival bid from the equilibrium bid
at the highest rival type. -/
noncomputable def rdist (v : ℝ → ℝ) : ℝ≥0∞ :=
  ∑ i, ∫⁻ ω, ENNReal.ofReal ((min (G.M hk i ω) (bb v k 1) - bb v k (T hk i ω))^2) ∂(μ σ ρ k)

/-- **Main bound** for every bounded law of the class, every `N = k+1 ≥ 2`, every threshold. -/
theorem rival_distance (hv : Bdd v vb) (hk : 1 ≤ k) (r : Fin (k+1) → ℝ → ℝ)
    (rm : ∀ i, Measurable (r i)) (r0 : ∀ i t, 0 ≤ r i t) (hR : Regret σ ρ hk G v r)
    (hρ : wreg r ≠ ∞) {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) :
    rdist σ ρ hk G v ≤ ENNReal.ofReal (2 * (k * vb) * Qb v vb k (wreg r).toReal θ) :=
  rival_bound σ ρ G hv hk r rm r0 hR hρ hθ

/-- Overshoot above the top equilibrium bid: `Σ_i E (M_i - β 1)^+ ≤ ρ`. -/
theorem overshoot (hv : Bdd v vb) (hk : 1 ≤ k) (r : Fin (k+1) → ℝ → ℝ)
    (rm : ∀ i, Measurable (r i)) (r0 : ∀ i t, 0 ≤ r i t) (hR : Regret σ ρ hk G v r)
    (hρ : wreg r ≠ ∞) :
    ∑ i, ∫⁻ ω, ENNReal.ofReal (G.M hk i ω - bb v k 1) ∂(μ σ ρ k) ≤ wreg r :=
  (master σ ρ hk G hv r rm r0 hR hρ).2.1

/-- **The bound tends to 0 with `ρ`**, uniformly over all plays, signals and tie rules. -/
theorem rival_uniform (hv : Bdd v vb) (hk : 1 ≤ k) {η : ℝ} (η0 : 0 < η) :
    ∃ ρ0 > (0:ℝ), ∀ (S R : Type) [MeasurableSpace S] [MeasurableSpace R]
      (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
      (G : Play k S R) (r : Fin (k+1) → ℝ → ℝ), (∀ i, Measurable (r i)) → (∀ i t, 0 ≤ r i t) →
      Regret σ ρ hk G v r → wreg r ≤ ENNReal.ofReal ρ0 → rdist σ ρ hk G v ≤ ENNReal.ofReal η := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith
  have vb0 := hv.vb0
  set C := 2 * ((k:ℝ) * vb) with hC
  have C0 : 0 < C := mul_pos two_pos (mul_pos k0 vb0)
  set K := C * vb * k with hK
  have K0 : 0 < K := mul_pos (mul_pos C0 vb0) k0
  set θ := min (1/2) (η / (4*K+1)) with hθdef
  have θ0 : 0 < θ := lt_min (by norm_num) (div_pos η0 (by linarith))
  have θ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθ : θ ∈ Ioo (0:ℝ) 1 := ⟨θ0, θ1⟩
  have vθ := hv.pos θ hθ
  have z0 := bb_pos hv hk hθ
  set Λ := Lam v vb θ with hΛ
  have Λ0 : 0 ≤ Λ := le_trans zero_le_one (le_max_left _ _)
  set A := C * (1 + vb / bb v k θ + vb * k * 16 * ((k:ℝ)+1)^2 * Λ / v θ) with hA
  have A0 : 0 < A := mul_pos C0 (by positivity)
  refine ⟨η / (2*A), div_pos η0 (by linarith), ?_⟩
  intro S R _ _ σ ρ _ _ G r rm r0 hR hw
  have hρ : wreg r ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw
  have hx : (wreg r).toReal ≤ η / (2*A) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
    rwa [ENNReal.toReal_ofReal (div_pos η0 (by linarith)).le] at this
  have x0 : 0 ≤ (wreg r).toReal := ENNReal.toReal_nonneg
  refine (rival_distance σ ρ G hv hk r rm r0 hR hρ hθ).trans (ENNReal.ofReal_le_ofReal ?_)
  set x := (wreg r).toReal with hxdef
  have e : C * Qb v vb k x θ = A * x + K * (2 * θ^k) := by
    rw [hA, hK, hΛ]; unfold Qb; ring
  rw [e]
  have h1 : A * x ≤ η/2 := by
    refine (mul_le_mul_of_nonneg_left hx A0.le).trans (le_of_eq ?_)
    have := A0.ne'; field_simp
  have h2 : K * (2 * θ^k) ≤ η/2 := by
    have p : θ^k ≤ θ := by
      have := pow_le_pow_of_le_one θ0.le θ1.le hk
      simpa using this
    have q : θ * (4*K+1) ≤ η := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left p (show 0 ≤ K * 2 by positivity)
    nlinarith
  linarith

/-- Zero regret: the highest rival bid is the equilibrium bid at the highest rival type. -/
theorem zero_rival (hv : Bdd v vb) (hk : 1 ≤ k) (hR : Regret σ ρ hk G v (fun _ _ => 0)) :
    rdist σ ρ hk G v = 0 := by
  have w0 : wreg (k := k) (fun _ _ => (0:ℝ)) = 0 := by simp [wreg]
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  set C := 2 * ((k:ℝ) * vb) with hC
  have C0 : 0 < C := mul_pos two_pos (mul_pos k0 hv.vb0)
  set K := C * vb * k with hK
  have K0 : 0 < K := mul_pos (mul_pos C0 hv.vb0) k0
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add (fun ε ε0 _ => ?_))
  rw [zero_add]
  have ε0' : (0:ℝ) < ε := ε0
  set θ := min (1/2) ((ε:ℝ) / (2*K+1)) with hθdef
  have θ0 : 0 < θ := lt_min (by norm_num) (div_pos ε0' (by linarith))
  have θ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h := rival_distance σ ρ G hv hk (fun _ _ => 0) (fun _ => measurable_const)
    (fun _ _ => le_rfl) hR (by rw [w0]; exact ENNReal.zero_ne_top) ⟨θ0, θ1⟩
  rw [w0] at h
  refine h.trans ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : C * Qb v vb k (ENNReal.toReal 0) θ = K * (2 * θ^k) := by
    rw [hK]; unfold Qb; simp; ring
  rw [e]
  have p : θ^k ≤ θ := by
    have := pow_le_pow_of_le_one θ0.le θ1.le hk
    simpa using this
  have q : θ * (2*K+1) ≤ ε := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have := mul_le_mul_of_nonneg_left p (show 0 ≤ K * 2 by positivity)
  nlinarith

/-- Non-vacuity: for every law of the class the equilibrium satisfies the hypothesis with zero
regret, and the distance is 0. -/
theorem equilibrium_example (hv : Bdd v vb) (hk : 1 ≤ k) :
    ∃ G : Play k S R, (∀ i y, G.B i y = usualB v k y) ∧
      Regret σ ρ hk G v (fun _ _ => 0) ∧ rdist σ ρ hk G v = 0 := by
  obtain ⟨G, hB, _, hN⟩ := usual_noRegret σ ρ hk hv.value
  have hR : Regret σ ρ hk G v (fun _ _ => 0) := by
    intro i
    filter_upwards [hN i, τ_ae_mem] with t h tI s hs
    have s1 : s < 1 := lt_of_le_of_lt hs.2 tI.2
    have d0 : 0 ≤ bb v k s := hv.bb_nonneg hk s
    have d1 : bb v k s < v t := by
      have m : bb v k s ≤ bb v k t := hv.bb_mono hk hs.2
      have l := hv.sub_beta hk tI
      have p : 0 < v t / ((k:ℝ)+1) := div_pos (hv.pos t tI) (by positivity)
      linarith
    have := h.2 _ d0 d1
    rw [ENNReal.ofReal_zero, add_zero]
    exact this
  exact ⟨G, hB, hR, zero_rival σ ρ G hv hk hR⟩

end B81N

/-! ## 7. Single bids, every number of bidders (in place of Theorem 3) -/

namespace B81N
open B73
variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
variable (hk : 1 ≤ k) (G : Play k S R) {v : ℝ → ℝ} {vb : ℝ}

/-- `β(t) - β(t/2) ≥ (N-1) v(t/2) / N`. -/
lemma Bdd.half_gap (hv : Bdd v vb) (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (k:ℝ) * v (t/2) / (k+1) ≤ bb v k t - bb v k (t/2) := by
  have t0 := ht.1
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have h2 : t/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  have m1 : t/2 ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self h2
  have m2 : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht
  rw [← hv.int_g hk m1 m2]
  set c : ℝ := (k:ℝ) / (k+1) * (v (t/2) / (t/2)) with hc
  have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by linarith : t/2 ≤ t)
    (intervalIntegrable_const (c := c)) (hv.g_ii hk m1 m2) (fun r hr => by
      have rI : r ∈ Ioo (0:ℝ) 1 := ⟨h2.1.trans hr.1, hr.2.trans ht.2⟩
      have r0 := rI.1
      have mono : v (t/2) / (t/2) ≤ v r / r := hv.ratio h2 rI hr.1.le
      have sb := hv.sub_beta hk rI
      have e : c ≤ (k:ℝ)/r * (v r / (k+1)) := by
        have e1 : (k:ℝ)/r * (v r / (k+1)) = (k:ℝ)/(k+1) * (v r / r) := by ring
        rw [e1, hc]
        exact mul_le_mul_of_nonneg_left mono (div_nonneg k0 (by linarith))
      exact e.trans (mul_le_mul_of_nonneg_left sb (div_nonneg k0 r0.le)))
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  refine le_trans (le_of_eq ?_) this
  have := t0.ne'
  rw [hc]; field_simp; ring

lemma int_pow_bound {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) :
    ∫ t in a..1, ((k-1 : ℕ):ℝ) / t^k ≤ 1 / a^(k-1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have d : ∀ t ∈ uIcc a 1, HasDerivAt (fun t : ℝ => -(t^n)⁻¹) ((n:ℝ) / t^(n+1)) t := by
    intro t ht
    rw [uIcc_of_le a1] at ht
    have t0 : 0 < t := lt_of_lt_of_le a0 ht.1
    have h := ((hasDerivAt_pow n t).inv (pow_ne_zero _ t0.ne')).neg
    refine h.congr_deriv ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have e : t^n = t^(n-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have e2 : t^(n+1) = t^(n-1) * t * t := by rw [pow_succ, e]
    have := (pow_pos t0 (n-1)).ne'; have := t0.ne'
    rw [e2, e]; field_simp
  have ci : IntervalIntegrable (fun t : ℝ => (n:ℝ) / t^(n+1)) volume a 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div₀ (continuousOn_pow _) (fun t ht => ?_)
    rw [uIcc_of_le a1] at ht
    exact pow_ne_zero _ (lt_of_lt_of_le a0 ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ci, one_pow, inv_one, one_div]
  linarith

lemma lint_pow_bound {k : ℕ} (hk : 1 ≤ k) (ρ : Measure R) [IsProbabilityMeasure ρ] {a : ℝ}
    (a0 : 0 < a) (a1 : a < 1) :
    ∫⁻ y, {y : ℝ × R | a ≤ y.1}.indicator (fun y => ENNReal.ofReal (((k-1 : ℕ):ℝ) / y.1^k)) y ∂(ν ρ)
      ≤ ENNReal.ofReal (1 / a^(k-1)) := by
  set f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (((k-1 : ℕ):ℝ) / t^k) with hf
  have fm : Measurable f := (measurable_const.div (measurable_id.pow_const _)).ennreal_ofReal
  have e : (fun y : ℝ × R => {y : ℝ × R | a ≤ y.1}.indicator (fun y => f y.1) y)
      = fun y => (Ici a).indicator f y.1 := by
    funext y
    by_cases h : a ≤ y.1
    · rw [indicator_of_mem (show y ∈ {y : ℝ × R | a ≤ y.1} from h),
        indicator_of_mem (show y.1 ∈ Ici a from h)]
    · rw [indicator_of_notMem (show y ∉ {y : ℝ × R | a ≤ y.1} from h),
        indicator_of_notMem (show y.1 ∉ Ici a from h)]
  have am2 : AEMeasurable (fun y : ℝ × R => (Ici a).indicator f y.1) (τ.prod ρ) :=
    ((fm.indicator measurableSet_Ici).comp measurable_fst).aemeasurable
  rw [e, ν, lintegral_prod _ am2]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [lintegral_indicator measurableSet_Ici, τ, Measure.restrict_restrict measurableSet_Ici]
  have s : Ici a ∩ Ioo (0:ℝ) 1 ⊆ Ioc a 1 ∪ {a} := by
    rintro t ⟨h1, h2⟩
    rcases eq_or_lt_of_le (show a ≤ t from h1) with h | h
    · exact Or.inr h.symm
    · exact Or.inl ⟨h, h2.2.le⟩
  refine (lintegral_mono_set s).trans ?_
  have z : ∫⁻ t in {a}, f t = 0 := by
    rw [Measure.restrict_eq_zero.2 Real.volume_singleton, lintegral_zero_measure]
  refine (lintegral_union_le _ _ _).trans ?_
  rw [z, add_zero]
  have ci : ContinuousOn (fun t : ℝ => ((k-1 : ℕ):ℝ) / t^k) (Icc a 1) :=
    continuousOn_const.div₀ (continuousOn_pow _) (fun t ht =>
      pow_ne_zero _ (lt_of_lt_of_le a0 ht.1).ne')
  have ii : IntegrableOn (fun t : ℝ => ((k-1 : ℕ):ℝ) / t^k) (Ioc a 1) :=
    ci.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have nn : ∀ᵐ t ∂(volume.restrict (Ioc a 1)), 0 ≤ ((k-1 : ℕ):ℝ) / t^k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (a0.trans ht.1).le _)
  rw [hf, ← ofReal_integral_eq_lintegral_ofReal ii nn,
    ← intervalIntegral.integral_of_le a1.le]
  exact ENNReal.ofReal_le_ofReal (int_pow_bound hk a0 a1.le)

/-- `∏ (h - q) ≥ h^n - Σ q h^(n-1)`. -/
lemma prod_sub_ge {ι : Type*} [DecidableEq ι] (O : Finset ι) (q : ι → ℝ) {h : ℝ}
    (q0 : ∀ l ∈ O, 0 ≤ q l) (qh : ∀ l ∈ O, q l ≤ h) (h0 : 0 ≤ h) :
    h^O.card ≤ (∏ l ∈ O, (h - q l)) + ∑ l ∈ O, q l * h^(O.card - 1) := by
  induction O using Finset.induction with
  | empty => simp
  | insert a O ha ih =>
    have q0' : ∀ l ∈ O, 0 ≤ q l := fun l hl => q0 l (Finset.mem_insert_of_mem hl)
    have qh' : ∀ l ∈ O, q l ≤ h := fun l hl => qh l (Finset.mem_insert_of_mem hl)
    have i := ih q0' qh'
    have qa0 := q0 a (Finset.mem_insert_self _ _)
    have qah := qh a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.add_sub_cancel]
    have P0 : 0 ≤ ∏ l ∈ O, (h - q l) := Finset.prod_nonneg (fun l hl => sub_nonneg.2 (qh' l hl))
    have Ph : ∏ l ∈ O, (h - q l) ≤ h^O.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun l hl => sub_nonneg.2 (qh' l hl))
        (fun l hl => by linarith [q0' l hl])
    have s : ∑ l ∈ O, q l * h^O.card = h * ∑ l ∈ O, q l * h^(O.card - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      have c : 0 < O.card := Finset.card_pos.2 ⟨l, hl⟩
      have e : h^O.card = h^(O.card - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel c]
      rw [e]; ring
    rw [s, pow_succ]
    have m1 := mul_le_mul_of_nonneg_left i h0
    have m2 := mul_le_mul_of_nonneg_left Ph qa0
    nlinarith

set_option maxHeartbeats 4000000 in
/-- The signal-by-signal bound.  `j` is the bidder studied, `i ≠ j` a second bidder. -/
lemma single_core (hv : Bdd v vb) (hk : 1 ≤ k) (i j : Fin (k+1)) (ij : j ≠ i) (s : S)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    ∫⁻ x, ENNReal.ofReal ((min (G.B j (s, x j)) (bb v k 1) - bb v k (x j).1)^2) ∂(π ρ k)
      ≤ ENNReal.ofReal ((3 + 3 * 2^(k+1) * (vb / v (a/2))^2) / a^(k-1))
          * ∫⁻ x, ENNReal.ofReal ((min (G.M hk i (s, x)) (bb v k 1) - bb v k (T hk i (s, x)))^2)
              ∂(π ρ k)
        + ENNReal.ofReal (3 * a * (bb v k a)^2) := by
  have a0 := ha.1
  have a1 := ha.2
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  set W : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal
    ((min (G.M hk i (s, x)) (bb v k 1) - bb v k (T hk i (s, x)))^2) ∂(π ρ k) with hW
  set Rr : ℝ := vb / v (a/2) with hRr
  have a2 : a/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have va2 := hv.pos _ a2
  have R0 : 0 ≤ Rr := div_nonneg hv.vb0.le va2.le
  set X : ℝ × R → ℝ := fun y => min (G.B j (s, y)) (bb v k 1) with hX
  have Bm : ∀ l, Measurable (fun y : ℝ × R => G.B l (s, y)) := fun l =>
    (G.hBm l).comp (measurable_const.prodMk measurable_id)
  have Xm : Measurable X := (Bm j).min measurable_const
  have X0 : ∀ y, 0 ≤ X y := fun y => le_min (G.hB0 _ _) (hv.bb_nonneg hk _)
  have bbm : Measurable (bb v k) := (hv.bb_cont hk).measurable
  have bm' : Measurable (fun y : ℝ × R => bb v k y.1) := bbm.comp measurable_fst
  set dp : ℝ × R → ℝ := fun y => max (X y - bb v k y.1) 0 with hdp
  set dm : ℝ × R → ℝ := fun y => max (bb v k y.1 - X y) 0 with hdm
  set da : ℝ × R → ℝ := fun y => max (X y - bb v k a) 0 with hda
  have dpm : Measurable dp := (Xm.sub bm').max measurable_const
  have dmm : Measurable dm := (bm'.sub Xm).max measurable_const
  have dam : Measurable da := (Xm.sub measurable_const).max measurable_const
  have mge : MeasurableSet {y : ℝ × R | a ≤ y.1} :=
    measurableSet_le measurable_const measurable_fst
  have mlt : MeasurableSet {y : ℝ × R | y.1 < a} :=
    measurableSet_lt measurable_fst measurable_const
  -- the other bidders
  set O : Finset (Fin (k+1)) := (Finset.univ.erase j).erase i with hO
  have iI : i ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨ij.symm, Finset.mem_univ i⟩
  have jI : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨ij, Finset.mem_univ j⟩
  have Oc : O.card = k - 1 := by
    rw [hO, Finset.card_erase_of_mem iI, card_others]
  have Om : ∀ l ∈ O, l ≠ i ∧ l ≠ j := fun l hl =>
    ⟨Finset.ne_of_mem_erase hl, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)⟩
  -- product formula with `j` singled out and bidder `i` free
  have prodO : ∀ (A : Fin (k+1) → ℝ → Set (ℝ × R)), (∀ t, A i t = univ) → ∀ t,
      ∏ l ∈ Finset.univ.erase j, ν ρ (A l t) = ∏ l ∈ O, ν ρ (A l t) := by
    intro A Ai t
    rw [← Finset.mul_prod_erase _ _ iI, Ai, measure_univ, one_mul]
  have Mge : ∀ x : Fin (k+1) → ℝ × R, X (x j) ≤ min (G.M hk i (s, x)) (bb v k 1) := by
    intro x
    exact min_le_min (Finset.le_sup' (fun l => G.b l (s, x)) jI) le_rfl
  have Tle : ∀ (x : Fin (k+1) → ℝ × R) (c : ℝ), (x j).1 ≤ c → (∀ l ∈ O, (x l).1 ≤ c) →
      T hk i (s, x) ≤ c := by
    intro x c hj hl
    show tm (Play.others_nonempty hk i) x ≤ c
    unfold tm
    refine Finset.sup'_le _ _ (fun l hl' => ?_)
    by_cases e : l = j
    · rw [e]; exact hj
    · exact hl l (Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hl',
        Finset.mem_erase.2 ⟨e, Finset.mem_univ l⟩⟩)
  have Teq : ∀ (x : Fin (k+1) → ℝ × R), (∀ l ∈ O, (x l).1 ≤ (x j).1) →
      T hk i (s, x) = (x j).1 := fun x h =>
    le_antisymm (Tle x _ le_rfl h) (Finset.le_sup' (fun l => (x l).1) jI)
  -- events in which the others are below a threshold
  have EvW : ∀ (A : Fin (k+1) → ℝ → Set (ℝ × R)),
      (∀ l, MeasurableSet {q : (ℝ × R) × (ℝ × R) | q.2 ∈ A l q.1.1}) → (∀ t, A i t = univ) →
      ∀ φ : ℝ × R → ℝ≥0∞, Measurable φ → ∀ c : ℝ≥0∞, c ≠ ∞ →
      (∀ x : Fin (k+1) → ℝ × R, (∀ l, l ≠ j → x l ∈ A l (x j).1) → φ (x j) ≤
        c * ENNReal.ofReal ((min (G.M hk i (s, x)) (bb v k 1) - bb v k (T hk i (s, x)))^2)) →
      ∫⁻ y, φ y * ∏ l ∈ O, ν ρ (A l y.1) ∂(ν ρ) ≤ c * W := by
    intro A hA Ai φ φm c cf h
    have e := split (k := k) ρ j φ φm A hA
    simp only [prodO A Ai] at e
    rw [← e, hW, ← lintegral_const_mul' _ _ cf]
    refine lintegral_mono (fun x => ?_)
    by_cases hx : x ∈ {x : Fin (k+1) → ℝ × R | ∀ l, l ≠ j → x l ∈ A l (x j).1}
    · rw [indicator_of_mem hx]; exact h x hx
    · rw [indicator_of_notMem hx]; exact zero_le
  have νle : ∀ t : ℝ, 0 < t → t < 1 → ν ρ {z | z.1 ≤ t} = ENNReal.ofReal t := by
    intro t t0 t1
    rw [ν_fst_le ρ t0, min_eq_left t1.le]
  have mA : ∀ (l : Fin (k+1)) (c : ℝ × R → ℝ) (hc : Measurable c),
      MeasurableSet {q : (ℝ × R) × (ℝ × R) | q.2 ∈
        (if l = i then univ else {z : ℝ × R | z.1 ≤ c q.1})} := by
    intro l c hc
    by_cases e : l = i
    · simp [e]
    · simp only [if_neg e]
      exact measurableSet_le (measurable_fst.comp measurable_snd) (hc.comp measurable_fst)
  -- above, types at least `a`
  set I1 : ℝ≥0∞ := ∫⁻ y, {y : ℝ × R | a ≤ y.1}.indicator (fun y => ENNReal.ofReal ((dp y)^2)) y ∂(ν ρ)
  set I2 : ℝ≥0∞ := ∫⁻ y, {y : ℝ × R | y.1 < a}.indicator (fun y => ENNReal.ofReal ((da y)^2)) y ∂(ν ρ)
  have φ1m : Measurable ({y : ℝ × R | a ≤ y.1}.indicator (fun y => ENNReal.ofReal ((dp y)^2))) :=
    (dpm.pow_const 2).ennreal_ofReal.indicator mge
  have φ2m : Measurable ({y : ℝ × R | y.1 < a}.indicator (fun y => ENNReal.ofReal ((da y)^2))) :=
    (dam.pow_const 2).ennreal_ofReal.indicator mlt
  set c0 : ℝ≥0∞ := ENNReal.ofReal (a^(k-1)) with hc0
  have sq_of : ∀ u z : ℝ, u ≤ z → (max u 0)^2 ≤ z^2 ∨ u ≤ 0 := by
    intro u z h
    rcases le_total u 0 with h' | h'
    · exact Or.inr h'
    · left; rw [max_eq_left h']; exact pow_le_pow_left₀ h' h 2
  have sq_of' : ∀ u z : ℝ, u ≤ z → ENNReal.ofReal ((max u 0)^2) ≤ ENNReal.ofReal (z^2) := by
    intro u z h
    refine ENNReal.ofReal_le_ofReal ?_
    rcases sq_of u z h with h' | h'
    · exact h'
    · rw [max_eq_right h']; nlinarith [sq_nonneg z]
  have A1 : I1 * c0 ≤ W := by
    have h := EvW (fun l t => if l = i then univ else {z : ℝ × R | z.1 ≤ t})
      (fun l => mA l (fun y => y.1) measurable_fst) (fun t => if_pos rfl) _ φ1m 1 ENNReal.one_ne_top
      (fun x hx => by
        rw [one_mul]
        by_cases c : x j ∈ {y : ℝ × R | a ≤ y.1}
        swap
        · rw [indicator_of_notMem c]; exact zero_le
        rw [indicator_of_mem c]
        have low : ∀ l ∈ O, (x l).1 ≤ (x j).1 := by
          intro l hl
          have := hx l (Om l hl).2
          rwa [if_neg (Om l hl).1] at this
        refine sq_of' _ _ ?_
        rw [Teq x low]
        exact sub_le_sub_right (Mge x) _)
    rw [one_mul] at h
    refine le_trans ?_ h
    rw [← lintegral_mul_const _ φ1m]
    refine lintegral_mono_ae ?_
    filter_upwards [ν_mem ρ] with y hy
    by_cases c : y ∈ {y : ℝ × R | a ≤ y.1}
    swap
    · rw [indicator_of_notMem c, zero_mul]; exact zero_le
    refine mul_le_mul' le_rfl ?_
    have e : ∏ l ∈ O, ν ρ (if l = i then univ else {z : ℝ × R | z.1 ≤ y.1})
        = ∏ l ∈ O, ENNReal.ofReal y.1 :=
      Finset.prod_congr rfl (fun l hl => by rw [if_neg (Om l hl).1, νle _ hy.1 hy.2])
    rw [e, Finset.prod_const, Oc, hc0, ENNReal.ofReal_pow a0.le]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal c) _
  have A2 : I2 * c0 ≤ W := by
    have h := EvW (fun l _ => if l = i then univ else {z : ℝ × R | z.1 ≤ a})
      (fun l => mA l (fun _ => a) measurable_const) (fun t => if_pos rfl) _ φ2m 1 ENNReal.one_ne_top
      (fun x hx => by
        rw [one_mul]
        by_cases c : x j ∈ {y : ℝ × R | y.1 < a}
        swap
        · rw [indicator_of_notMem c]; exact zero_le
        rw [indicator_of_mem c]
        have low : ∀ l ∈ O, (x l).1 ≤ a := by
          intro l hl
          have := hx l (Om l hl).2
          rwa [if_neg (Om l hl).1] at this
        refine sq_of' _ _ ?_
        exact sub_le_sub (Mge x) (hv.bb_mono hk (Tle x a (le_of_lt c) low)))
    rw [one_mul] at h
    refine le_trans (le_of_eq ?_) h
    rw [← lintegral_mul_const _ φ2m]
    refine lintegral_congr (fun y => ?_)
    have e : ∏ l ∈ O, ν ρ (if l = i then univ else {z : ℝ × R | z.1 ≤ a})
        = ∏ l ∈ O, ENNReal.ofReal a :=
      Finset.prod_congr rfl (fun l hl => by rw [if_neg (Om l hl).1, νle _ a0 a1])
    rw [e, Finset.prod_const, Oc, hc0, ENNReal.ofReal_pow a0.le]
  -- below, types at least `a`
  set half : Fin (k+1) → ℝ → Set (ℝ × R) := fun l t =>
    {z | z.1 ≤ t/2 ∧ G.B l (s, z) ≤ bb v k t - (bb v k t - bb v k (t/2))/2} with hhalf
  set high : Fin (k+1) → ℝ → Set (ℝ × R) := fun l t =>
    {z | z.1 ≤ t/2 ∧ bb v k t - (bb v k t - bb v k (t/2))/2 < G.B l (s, z)} with hhigh
  set A3 : Fin (k+1) → ℝ → Set (ℝ × R) := fun l t => if l = i then univ else half l t with hA3
  have mhalf : ∀ l, MeasurableSet {q : (ℝ × R) × (ℝ × R) | q.2 ∈ half l q.1.1} := by
    intro l
    have t1 : Measurable (fun q : (ℝ × R) × (ℝ × R) => q.1.1) := measurable_fst.comp measurable_fst
    have z1 : Measurable (fun q : (ℝ × R) × (ℝ × R) => q.2.1) := measurable_fst.comp measurable_snd
    exact (measurableSet_le z1 (t1.div_const 2)).inter (measurableSet_le ((Bm l).comp measurable_snd)
      ((bbm.comp t1).sub (((bbm.comp t1).sub (bbm.comp (t1.div_const 2))).div_const 2)))
  have mA3 : ∀ l, MeasurableSet {q : (ℝ × R) × (ℝ × R) | q.2 ∈ A3 l q.1.1} := by
    intro l
    by_cases e : l = i
    · simp [hA3, e]
    · simp only [hA3, if_neg e]; exact mhalf l
  -- facts at a type `t ≥ a`
  have gap : ∀ t, t ∈ Ioo (0:ℝ) 1 → a ≤ t →
      0 < bb v k t - bb v k (t/2) ∧ bb v k t ≤ Rr * (bb v k t - bb v k (t/2)) := by
    intro t ht hat
    have t2 : t/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have g1 := hv.half_gap hk ht
    have vt2 := hv.pos _ t2
    have gpos : 0 < (k:ℝ) * v (t/2) / (k+1) := div_pos (mul_pos k0 vt2) (by linarith)
    refine ⟨lt_of_lt_of_le gpos g1, ?_⟩
    have mono : v (a/2) ≤ v (t/2) := hv.value.mono a2 t2 (by linarith)
    have bt : bb v k t ≤ (k:ℝ) * vb / (k+1) := by
      have sb := hv.sub_beta hk ht
      have le := hv.le t ht
      have e : (k:ℝ) * vb / (k+1) = vb - vb / (k+1) := by field_simp; ring
      have e2 : v t - v t / (k+1) = v t * ((k:ℝ) / (k+1)) := by field_simp; ring
      have m : v t * ((k:ℝ) / (k+1)) ≤ vb * ((k:ℝ) / (k+1)) :=
        mul_le_mul_of_nonneg_right le (div_nonneg k0.le (by linarith))
      have e3 : vb * ((k:ℝ) / (k+1)) = (k:ℝ) * vb / (k+1) := by ring
      linarith
    have : (k:ℝ) * vb / (k+1) = Rr * ((k:ℝ) * v (a/2) / (k+1)) := by
      rw [hRr]; have := va2.ne'; field_simp
    refine (bt.trans_eq this).trans (mul_le_mul_of_nonneg_left (le_trans ?_ g1) R0)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mono k0.le) (by linarith)
  set I3 : ℝ≥0∞ := ∫⁻ y, {y : ℝ × R | a ≤ y.1}.indicator (fun y => ENNReal.ofReal ((dm y)^2)) y
    * ∏ l ∈ O, ν ρ (A3 l y.1) ∂(ν ρ) with hI3
  have φ3m : Measurable ({y : ℝ × R | a ≤ y.1}.indicator (fun y => ENNReal.ofReal ((dm y)^2))) :=
    (dmm.pow_const 2).ennreal_ofReal.indicator mge
  have B1 : I3 ≤ ENNReal.ofReal (4 * Rr^2) * W := by
    -- the types of the singled-out bidder are in (0,1) a.s.
    set good : Set (ℝ × R) := {y | a ≤ y.1 ∧ y.1 < 1} with hgood
    have mgood : MeasurableSet good := mge.inter (measurableSet_lt measurable_fst measurable_const)
    have h := EvW A3 mA3 (fun t => if_pos rfl) (good.indicator (fun y => ENNReal.ofReal ((dm y)^2)))
      ((dmm.pow_const 2).ennreal_ofReal.indicator mgood) (ENNReal.ofReal (4 * Rr^2))
      ENNReal.ofReal_ne_top (fun x hx => by
        by_cases c : x j ∈ good
        swap
        · rw [indicator_of_notMem c]; exact zero_le
        rw [indicator_of_mem c, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        obtain ⟨cat, c1⟩ := c
        set t := (x j).1 with htt
        have tI : t ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le a0 cat, c1⟩
        obtain ⟨g0, gR⟩ := gap t tI cat
        set gg' := bb v k t - bb v k (t/2) with hg'
        have low : ∀ l ∈ O, (x l).1 ≤ t/2 ∧ G.B l (s, x l) ≤ bb v k t - gg'/2 := by
          intro l hl
          have := hx l (Om l hl).2
          simp only [hA3, if_neg (Om l hl).1] at this
          exact this
        have Te : T hk i (s, x) = t := Teq x (fun l hl => (low l hl).1.trans (by linarith [tI.1]))
        have Mle : min (G.M hk i (s, x)) (bb v k 1) ≤ max (X (x j)) (bb v k t - gg'/2) := by
          have b1 : bb v k t - gg'/2 ≤ bb v k 1 := by linarith [hv.bb_le hk t]
          have : G.M hk i (s, x) ≤ max (G.B j (s, x j)) (bb v k t - gg'/2) := by
            refine Finset.sup'_le _ _ (fun l hl' => ?_)
            by_cases e : l = j
            · rw [e]; exact le_max_left _ _
            · exact le_trans (low l (Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hl',
                Finset.mem_erase.2 ⟨e, Finset.mem_univ l⟩⟩)).2 (le_max_right _ _)
          refine (min_le_min this le_rfl).trans ?_
          rcases le_total (G.B j (s, x j)) (bb v k t - gg'/2) with h' | h'
          · rw [max_eq_right h', min_eq_left b1]; exact le_max_right _ _
          · rw [max_eq_left h']; exact le_max_left _ _
        rw [Te]
        set Z := min (G.M hk i (s, x)) (bb v k 1) - bb v k t with hZ
        set d := dm (x j) with hd
        have d0 : 0 ≤ d := le_max_right _ _
        have gb : gg' ≤ bb v k t := by rw [hg']; linarith [hv.bb_nonneg hk (v := v) (vb := vb) (t/2)]
        have dle : d ≤ bb v k t := by
          rw [hd]
          exact max_le (by rw [← htt]; linarith [X0 (x j)]) (hv.bb_nonneg hk t)
        have key : d ≤ 2 * Rr * (-Z) ∨ d = 0 := by
          rcases le_or_gt d 0 with h0 | h0
          · exact Or.inr (le_antisymm h0 d0)
          left
          have de : d = bb v k t - X (x j) := by
            have e' : d = max (bb v k t - X (x j)) 0 := rfl
            rcases le_total (bb v k t - X (x j)) 0 with h' | h'
            · rw [max_eq_right h'] at e'; linarith
            · rwa [max_eq_left h'] at e'
          have R1 : 1 ≤ Rr := by
            have : gg' ≤ Rr * gg' := gb.trans gR
            exact le_of_mul_le_mul_right (by rwa [one_mul]) g0
          rcases le_total (X (x j)) (bb v k t - gg'/2) with h' | h'
          · rw [max_eq_right h'] at Mle
            have z : gg'/2 ≤ -Z := by rw [hZ]; linarith
            have : bb v k t ≤ 2 * Rr * (gg'/2) := by
              have e : 2 * Rr * (gg'/2) = Rr * gg' := by ring
              rw [e]; exact gR
            exact (dle.trans this).trans (mul_le_mul_of_nonneg_left z (by linarith))
          · rw [max_eq_left h'] at Mle
            have z : d ≤ -Z := by rw [hZ, de]; linarith
            exact z.trans (le_mul_of_one_le_left (le_trans d0 z) (by linarith))
        rcases key with h' | h'
        · have := pow_le_pow_left₀ d0 h' 2
          have e : (2 * Rr * -Z)^2 = 4 * Rr^2 * Z^2 := by ring
          linarith
        · rw [h']
          have : 0 ≤ 4 * Rr^2 * Z^2 := by positivity
          simpa using this)
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr_ae ?_
    filter_upwards [ν_mem ρ] with y hy
    congr 1
    by_cases c : a ≤ y.1
    · rw [indicator_of_mem (show y ∈ {y : ℝ × R | a ≤ y.1} from c),
        indicator_of_mem (show y ∈ good from ⟨c, hy.2⟩)]
    · rw [indicator_of_notMem (show y ∉ {y : ℝ × R | a ≤ y.1} from c),
        indicator_of_notMem (show y ∉ good from fun h => c h.1)]
  -- `W` is finite
  have Wf : W ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((2 * vb)^2)) ENNReal.ofReal_ne_top ?_
    have : W ≤ ∫⁻ _, ENNReal.ofReal ((2 * vb)^2) ∂(π ρ k) := by
      refine lintegral_mono (fun x => ENNReal.ofReal_le_ofReal ?_)
      have h1 := hv.bb1_le hk
      have h2 : 0 ≤ min (G.M hk i (s, x)) (bb v k 1) := le_min (G.M0 hk i _) (hv.bb_nonneg hk _)
      have h3 := min_le_right (G.M hk i (s, x)) (bb v k 1)
      have h4 := hv.bb_le hk (T hk i (s, x))
      have h5 := hv.bb_nonneg hk (v := v) (vb := vb) (T hk i (s, x))
      have := hv.vb0
      exact sq_le_sq' (by linarith) (by linarith)
    simpa using this
  set w := W.toReal with hw
  have w0 : 0 ≤ w := ENNReal.toReal_nonneg
  have Ww : W = ENNReal.ofReal w := (ENNReal.ofReal_toReal Wf).symm
  have Q : ∀ l ∈ O, ∀ t, t ∈ Ioo (0:ℝ) 1 → a ≤ t →
      ((bb v k t - bb v k (t/2))/2)^2 * ((ν ρ).real (high l t) * (t/2)^(k-1)) ≤ w := by
    intro l hl t ht hat
    obtain ⟨g0, _⟩ := gap t ht hat
    set gg' := bb v k t - bb v k (t/2) with hg'
    have t2 : t/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have mhigh : MeasurableSet (high l t) :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const (Bm l))
    set A : Fin (k+1) → ℝ → Set (ℝ × R) := fun m _ => if m = i then univ else {z | z.1 ≤ t/2}
      with hA
    have hAm : ∀ m, MeasurableSet {q : (ℝ × R) × (ℝ × R) | q.2 ∈ A m q.1.1} :=
      fun m => mA m (fun _ => t/2) measurable_const
    have e := split (k := k) ρ l ((high l t).indicator 1) (measurable_one.indicator mhigh) A hAm
    have li := (Om l hl).1
    have lj := (Om l hl).2
    have iIl : i ∈ Finset.univ.erase l := Finset.mem_erase.2 ⟨li.symm, Finset.mem_univ i⟩
    have pr : ∀ u : ℝ, ∏ m ∈ Finset.univ.erase l, ν ρ (A m u) = ENNReal.ofReal ((t/2)^(k-1)) := by
      intro u
      have e1 : ∏ m ∈ (Finset.univ.erase l).erase i, ν ρ (A m u)
          = ∏ m ∈ (Finset.univ.erase l).erase i, ENNReal.ofReal (t/2) :=
        Finset.prod_congr rfl (fun m hm => by
          simp only [hA, if_neg (Finset.ne_of_mem_erase hm)]; exact νle _ t2.1 t2.2)
      have Ai : A i u = univ := if_pos rfl
      rw [← Finset.mul_prod_erase _ _ iIl, Ai, measure_univ, one_mul, e1, Finset.prod_const,
        Finset.card_erase_of_mem iIl, card_others, ENNReal.ofReal_pow t2.1.le]
    simp only [pr] at e
    rw [lintegral_mul_const _ (measurable_one.indicator mhigh), lintegral_indicator_one mhigh] at e
    have le : ENNReal.ofReal ((gg'/2)^2) * (ν ρ (high l t) * ENNReal.ofReal ((t/2)^(k-1))) ≤ W := by
      rw [← e, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hW]
      refine lintegral_mono (fun x => ?_)
      by_cases hx : x ∈ {x : Fin (k+1) → ℝ × R | ∀ m, m ≠ l → x m ∈ A m (x l).1}
      swap
      · rw [indicator_of_notMem hx, mul_zero]; exact zero_le
      rw [indicator_of_mem hx]
      by_cases hh : x l ∈ high l t
      swap
      · rw [indicator_of_notMem hh, mul_zero]; exact zero_le
      rw [indicator_of_mem hh, Pi.one_apply, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have Tl : T hk i (s, x) ≤ t/2 := by
        show tm (Play.others_nonempty hk i) x ≤ t/2
        unfold tm
        refine Finset.sup'_le _ _ (fun m hm => ?_)
        by_cases em : m = l
        · rw [em]; exact hh.1
        · have := hx m em
          simpa only [hA, if_neg (Finset.ne_of_mem_erase hm), mem_setOf_eq] using this
      have Ml : bb v k t - gg'/2 ≤ min (G.M hk i (s, x)) (bb v k 1) := by
        refine le_min ?_ (by linarith [hv.bb_le hk t])
        exact hh.2.le.trans (Finset.le_sup' (fun m => G.b m (s, x))
          (Finset.mem_erase.2 ⟨li, Finset.mem_univ l⟩))
      have bT := hv.bb_mono hk Tl
      refine pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [Ww, ← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg,
      ← ENNReal.ofReal_mul (sq_nonneg _)] at le
    exact (ENNReal.ofReal_le_ofReal_iff w0).1 le
  -- the pointwise inequality behind (c)
  set K : ℝ := (2/a)^(k-1) with hK
  have K0 : 0 ≤ K := by positivity
  have pt : ∀ y : ℝ × R, y.1 ∈ Ioo (0:ℝ) 1 →
      {y : ℝ × R | a ≤ y.1}.indicator (fun y => ENNReal.ofReal ((dm y)^2)) y
      ≤ ENNReal.ofReal K * ({y : ℝ × R | a ≤ y.1}.indicator (fun y => ENNReal.ofReal ((dm y)^2)) y
          * ∏ l ∈ O, ν ρ (A3 l y.1))
        + ENNReal.ofReal (8 * Rr^2 * w * 2^(k-1)) * {y : ℝ × R | a ≤ y.1}.indicator
            (fun y => ENNReal.ofReal (((k-1 : ℕ):ℝ) / y.1^k)) y := by
    intro y hy
    by_cases c : a ≤ y.1
    swap
    · rw [indicator_of_notMem (show y ∉ {y : ℝ × R | a ≤ y.1} from c)]; exact zero_le
    rw [indicator_of_mem (show y ∈ {y : ℝ × R | a ≤ y.1} from c),
      indicator_of_mem (show y ∈ {y : ℝ × R | a ≤ y.1} from c)]
    set t := y.1 with htt
    have t0 := hy.1
    have t2 : t/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith [hy.2]⟩
    obtain ⟨g0, gR⟩ := gap t hy c
    set gg' := bb v k t - bb v k (t/2) with hg'
    set h := t/2 with hh
    have h0 : 0 < h := t2.1
    set q : Fin (k+1) → ℝ := fun l => (ν ρ).real (high l t) with hq
    have split_half : ∀ l, ν ρ (half l t) + ν ρ (high l t) = ENNReal.ofReal h := by
      intro l
      rw [← νle h t2.1 t2.2]
      have mhalf' : MeasurableSet (half l t) :=
        (measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_le (Bm l) measurable_const)
      have mhigh : MeasurableSet (high l t) :=
        (measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const (Bm l))
      rw [← measure_union ?_ mhigh]
      · congr 1
        ext z
        simp only [hhalf, hhigh, mem_union, mem_setOf_eq, ← hh, ← hg']
        constructor
        · rintro (hz | hz) <;> exact hz.1
        · intro hz
          rcases le_or_gt (G.B l (s, z)) (bb v k t - gg'/2) with h' | h'
          · exact Or.inl ⟨hz, h'⟩
          · exact Or.inr ⟨hz, h'⟩
      · rw [Set.disjoint_left]
        rintro z h1 h2
        exact absurd h1.2 (not_le.2 h2.2)
    have q0 : ∀ l ∈ O, 0 ≤ q l := fun _ _ => measureReal_nonneg
    have half_eq : ∀ l, ν ρ (half l t) = ENNReal.ofReal (h - q l) ∧ q l ≤ h := by
      intro l
      have e := split_half l
      have f1 : ν ρ (half l t) ≠ ∞ := measure_ne_top _ _
      have f2 : ν ρ (high l t) ≠ ∞ := measure_ne_top _ _
      have e' : (ν ρ).real (half l t) + q l = h := by
        have := congrArg ENNReal.toReal e
        rwa [ENNReal.toReal_add f1 f2, ENNReal.toReal_ofReal h0.le] at this
      have p0 : 0 ≤ (ν ρ).real (half l t) := measureReal_nonneg
      refine ⟨?_, by linarith⟩
      rw [← ofReal_measureReal]; congr 1; linarith
    set P := ∏ l ∈ O, (h - q l) with hP
    have P0 : 0 ≤ P := Finset.prod_nonneg (fun l _ => sub_nonneg.2 (half_eq l).2)
    have Pe : ∏ l ∈ O, ν ρ (A3 l t) = ENNReal.ofReal P := by
      rw [hP, ENNReal.ofReal_prod_of_nonneg (fun l _ => sub_nonneg.2 (half_eq l).2)]
      refine Finset.prod_congr rfl (fun l hl => ?_)
      simp only [hA3, if_neg (Om l hl).1]
      exact (half_eq l).1
    have weier := prod_sub_ge O q q0 (fun l _ => (half_eq l).2) h0.le
    rw [Oc, ← hP] at weier
    set d := dm y with hd
    have d0 : 0 ≤ d := le_max_right _ _
    have dle : d ≤ bb v k t := by
      rw [hd]
      exact max_le (by rw [← htt]; linarith [X0 y]) (hv.bb_nonneg hk t)
    have each : ∀ l ∈ O, d^2 * (q l * h^(k-1-1)) ≤ 8 * Rr^2 * w / t := by
      intro l hl
      have Ql := Q l hl t hy c
      rw [← hg', ← hh] at Ql
      have k2 : 1 ≤ k - 1 := by rw [← Oc]; exact Finset.card_pos.2 ⟨l, hl⟩
      have pe : h^(k-1) = h^(k-1-1) * h := by rw [← pow_succ, Nat.sub_add_cancel k2]
      rw [pe] at Ql
      set m := q l * h^(k-1-1) with hm
      have m0 : 0 ≤ m := mul_nonneg (q0 l hl) (pow_nonneg h0.le _)
      have Ql' : (gg'/2)^2 * (m * h) ≤ w := by
        refine le_trans (le_of_eq ?_) Ql
        rw [hm]; simp only [hq]; ring
      have d2 : d^2 ≤ (Rr * gg')^2 := pow_le_pow_left₀ d0 (dle.trans gR) 2
      have h1 : d^2 * m ≤ (Rr * gg')^2 * m := mul_le_mul_of_nonneg_right d2 m0
      have h2 : (Rr * gg')^2 * m = (4 * Rr^2 / h) * ((gg'/2)^2 * (m * h)) := by
        have := h0.ne'; field_simp; ring
      have h3 : (4 * Rr^2 / h) * ((gg'/2)^2 * (m * h)) ≤ (4 * Rr^2 / h) * w :=
        mul_le_mul_of_nonneg_left Ql' (div_nonneg (by positivity) h0.le)
      have h4 : (4 * Rr^2 / h) * w = 8 * Rr^2 * w / t := by
        have := t0.ne'; rw [hh]; field_simp; ring
      linarith
    have main : d^2 * h^(k-1) ≤ d^2 * P + ((k-1 : ℕ):ℝ) * (8 * Rr^2 * w / t) := by
      have h1 := mul_le_mul_of_nonneg_left weier (sq_nonneg d)
      have h2 : d^2 * ∑ l ∈ O, q l * h^(k-1-1) ≤ ((k-1 : ℕ):ℝ) * (8 * Rr^2 * w / t) := by
        rw [Finset.mul_sum, ← Oc, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum (fun l hl => by rw [Oc]; exact each l hl)
      rw [mul_add] at h1
      linarith
    have final : d^2 ≤ K * (d^2 * P)
        + (8 * Rr^2 * w * 2^(k-1)) * (((k-1 : ℕ):ℝ) / t^k) := by
      have hp : 0 < h^(k-1) := pow_pos h0 _
      have e1 : d^2 ≤ d^2 * P / h^(k-1) + ((k-1 : ℕ):ℝ) * (8 * Rr^2 * w / t) / h^(k-1) := by
        rw [← add_div, le_div_iff₀ hp]; exact main
      have Kle : 1 / h^(k-1) ≤ K := by
        have e : K = 1 / (a/2)^(k-1) := by rw [hK, ← one_div_pow, one_div_div]
        rw [e]
        exact one_div_le_one_div_of_le (pow_pos (by linarith) _)
          (pow_le_pow_left₀ (by linarith) (by rw [hh]; linarith) _)
      have e2 : d^2 * P / h^(k-1) ≤ K * (d^2 * P) := by
        have := mul_le_mul_of_nonneg_left Kle (mul_nonneg (sq_nonneg d) P0)
        rw [mul_one_div] at this
        linarith
      have e3 : ((k-1 : ℕ):ℝ) * (8 * Rr^2 * w / t) / h^(k-1)
          = (8 * Rr^2 * w * 2^(k-1)) * (((k-1 : ℕ):ℝ) / t^k) := by
        have te : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
        have := (pow_pos t0 (k-1)).ne'; have := t0.ne'
        have := (pow_pos (two_pos (α := ℝ)) (k-1)).ne'
        rw [hh, div_pow, te]; field_simp
        rw [div_pow]; field_simp
      linarith
    rw [Pe, ← ENNReal.ofReal_mul (sq_nonneg d), ← ENNReal.ofReal_mul K0,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg K0 (mul_nonneg (sq_nonneg d) P0))
        (mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) (pow_nonneg t0.le _)))]
    exact ENNReal.ofReal_le_ofReal final
  set I4 : ℝ≥0∞ := ∫⁻ y, {y : ℝ × R | a ≤ y.1}.indicator (fun y => ENNReal.ofReal ((dm y)^2)) y ∂(ν ρ)
  have B3 : I4 ≤ ENNReal.ofReal (3 * 2^(k+1) * Rr^2 * w / a^(k-1)) := by
    have m1 : Measurable (fun y : ℝ × R => {y : ℝ × R | a ≤ y.1}.indicator
        (fun y => ENNReal.ofReal ((dm y)^2)) y * ∏ l ∈ O, ν ρ (A3 l y.1)) := by
      refine φ3m.mul (Finset.measurable_prod _ (fun l _ => ?_))
      have h := measurable_measure_prodMk_left (ν := ν ρ) (mA3 l)
      exact h.comp measurable_id
    have h1 : I4 ≤ ENNReal.ofReal K * I3 + ENNReal.ofReal (8 * Rr^2 * w * 2^(k-1))
        * ∫⁻ y, {y : ℝ × R | a ≤ y.1}.indicator
            (fun y => ENNReal.ofReal (((k-1 : ℕ):ℝ) / y.1^k)) y ∂(ν ρ) := by
      rw [hI3, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (m1.const_mul _)]
      refine lintegral_mono_ae ?_
      filter_upwards [ν_mem ρ] with y hy
      exact pt y hy
    refine h1.trans ?_
    have h2 := mul_le_mul' (le_refl (ENNReal.ofReal K)) (B1.trans_eq (by rw [Ww]))
    have h3 := mul_le_mul' (le_refl (ENNReal.ofReal (8 * Rr^2 * w * 2^(k-1))))
      (lint_pow_bound hk ρ a0 a1)
    refine (add_le_add h2 h3).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul K0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have e : (2:ℝ)^(k+1) = 2^(k-1) * 4 := by
      rw [show k+1 = (k-1)+2 by omega, pow_add]; norm_num
    have := (pow_pos a0 (k-1)).ne'
    rw [hK, div_pow, e]; field_simp; ring
  -- assemble
  have c0f : c0 ≠ ∞ := ENNReal.ofReal_ne_top
  have ap : 0 < a^(k-1) := pow_pos a0 _
  have inv : ∀ I : ℝ≥0∞, I * c0 ≤ W → I ≤ ENNReal.ofReal (w / a^(k-1)) := by
    intro I h
    rw [ENNReal.ofReal_div_of_pos ap, ← Ww]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ap).ne') (Or.inl c0f)).2 h
  have J1 := inv I1 A1
  have J2 := inv I2 A2
  have coord : ∫⁻ x, ENNReal.ofReal ((X (x j) - bb v k (x j).1)^2) ∂(π ρ k)
      = ∫⁻ y, ENNReal.ofReal ((X y - bb v k y.1)^2) ∂(ν ρ) := by
    have mp := measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) j
    have fm' : Measurable (fun y : ℝ × R => ENNReal.ofReal ((X y - bb v k y.1)^2)) :=
      ((Xm.sub bm').pow_const 2).ennreal_ofReal
    exact mp.lintegral_comp fm'
  have bnd : ∀ y : ℝ × R, ENNReal.ofReal ((X y - bb v k y.1)^2)
      ≤ {y : ℝ × R | a ≤ y.1}.indicator (fun y => ENNReal.ofReal ((dp y)^2)) y
        + ({y : ℝ × R | y.1 < a}.indicator (fun y => ENNReal.ofReal (2 * (da y)^2)) y
        + ({y : ℝ × R | y.1 < a}.indicator (fun _ => ENNReal.ofReal (3 * (bb v k a)^2)) y
        + {y : ℝ × R | a ≤ y.1}.indicator (fun y => ENNReal.ofReal ((dm y)^2)) y)) := by
    intro y
    have dd : (X y - bb v k y.1)^2 = (dp y)^2 + (dm y)^2 := by
      rcases le_total (X y) (bb v k y.1) with h | h
      · have e1 : dp y = 0 := max_eq_right (by linarith)
        have e2 : dm y = bb v k y.1 - X y := max_eq_left (by linarith)
        rw [e1, e2]; ring
      · have e1 : dp y = X y - bb v k y.1 := max_eq_left (by linarith)
        have e2 : dm y = 0 := max_eq_right (by linarith)
        rw [e1, e2]; ring
    by_cases c : a ≤ y.1
    · rw [indicator_of_mem (show y ∈ {y : ℝ × R | a ≤ y.1} from c),
        indicator_of_mem (show y ∈ {y : ℝ × R | a ≤ y.1} from c),
        indicator_of_notMem (show y ∉ {y : ℝ × R | y.1 < a} from not_lt.2 c),
        indicator_of_notMem (show y ∉ {y : ℝ × R | y.1 < a} from not_lt.2 c),
        zero_add, zero_add, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), dd]
    · have c' : y.1 < a := not_le.1 c
      rw [indicator_of_notMem (show y ∉ {y : ℝ × R | a ≤ y.1} from c),
        indicator_of_notMem (show y ∉ {y : ℝ × R | a ≤ y.1} from c),
        indicator_of_mem (show y ∈ {y : ℝ × R | y.1 < a} from c'),
        indicator_of_mem (show y ∈ {y : ℝ × R | y.1 < a} from c'),
        zero_add, add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity), dd]
      refine ENNReal.ofReal_le_ofReal ?_
      have mono : bb v k y.1 ≤ bb v k a := hv.bb_mono hk c'.le
      have n1 := hv.bb_nonneg hk (v := v) (vb := vb) y.1
      have dp_le : dp y ≤ da y + bb v k a := by
        have : X y - bb v k a ≤ da y := le_max_left _ _
        have : 0 ≤ da y := le_max_right _ _
        exact max_le (by linarith) (by linarith [hv.bb_nonneg hk (v := v) (vb := vb) a])
      have dm_le : dm y ≤ bb v k a := max_le (by linarith [X0 y]) (by linarith)
      have h1 := pow_le_pow_left₀ (show 0 ≤ dp y from le_max_right _ _) dp_le 2
      have h2 := pow_le_pow_left₀ (show 0 ≤ dm y from le_max_right _ _) dm_le 2
      nlinarith [sq_nonneg (da y - bb v k a)]
  have m2 : Measurable ({y : ℝ × R | y.1 < a}.indicator (fun y => ENNReal.ofReal (2 * (da y)^2))) :=
    (measurable_const.mul (dam.pow_const 2)).ennreal_ofReal.indicator mlt
  have m3 : Measurable ({y : ℝ × R | y.1 < a}.indicator
      (fun _ : ℝ × R => ENNReal.ofReal (3 * (bb v k a)^2))) := measurable_const.indicator mlt
  have i2 : ∫⁻ y, {y : ℝ × R | y.1 < a}.indicator (fun y => ENNReal.ofReal (2 * (da y)^2)) y ∂(ν ρ)
      = ENNReal.ofReal 2 * I2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr (fun y => ?_)
    by_cases c : y ∈ {y : ℝ × R | y.1 < a}
    · rw [indicator_of_mem c, indicator_of_mem c, ← ENNReal.ofReal_mul zero_le_two]
    · rw [indicator_of_notMem c, indicator_of_notMem c, mul_zero]
  have i3 : ∫⁻ y, {y : ℝ × R | y.1 < a}.indicator
      (fun _ : ℝ × R => ENNReal.ofReal (3 * (bb v k a)^2)) y ∂(ν ρ)
      = ENNReal.ofReal (3 * a * (bb v k a)^2) := by
    rw [lintegral_indicator_const mlt, ν_lt ρ a1.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [coord]
  refine (lintegral_mono bnd).trans ?_
  rw [lintegral_add_left φ1m, lintegral_add_left m2, lintegral_add_left m3, i2, i3]
  refine (add_le_add J1 (add_le_add (mul_le_mul' le_rfl J2) (add_le_add le_rfl B3))).trans
    (le_of_eq ?_)
  rw [Ww, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end B81N

/-! ## 8. Single bids: final statements -/

namespace B81N
open B73
variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
variable (hk : 1 ≤ k) (G : Play k S R) {v : ℝ → ℝ} {vb : ℝ}

/-- `E (min(b_j, β 1) - β(t_j))²`. -/
noncomputable def sdist (v : ℝ → ℝ) (j : Fin (k+1)) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((min (G.b j ω) (bb v k 1) - bb v k (ω.2 j).1)^2) ∂(μ σ ρ k)

/-- The explicit bound for single bids, with two free thresholds `a` and `θ`. -/
noncomputable def Db (v : ℝ → ℝ) (vb : ℝ) (k : ℕ) (x a θ : ℝ) : ℝ :=
  (3 + 3 * 2^(k+1) * (vb / v (a/2))^2) / a^(k-1) * (2 * (k * vb) * Qb v vb k x θ)
    + 3 * a * (bb v k a)^2

/-- The same with `θ = a (v(a/2)/vb)²`: an explicit function of `ρ` and `a`. -/
noncomputable def Fb (v : ℝ → ℝ) (vb : ℝ) (k : ℕ) (x a : ℝ) : ℝ :=
  Db v vb k x a (a * (v (a/2) / vb)^2)

/-- Single bids through the highest rival bids. -/
lemma single_of_rival (hv : Bdd v vb) (hk : 1 ≤ k) (j : Fin (k+1)) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    sdist σ ρ G v j
      ≤ ENNReal.ofReal ((3 + 3 * 2^(k+1) * (vb / v (a/2))^2) / a^(k-1)) * rdist σ ρ hk G v
        + ENNReal.ofReal (3 * a * (bb v k a)^2) := by
  have : Nontrivial (Fin (k+1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨i, hi⟩ := exists_ne j
  set c := ENNReal.ofReal ((3 + 3 * 2^(k+1) * (vb / v (a/2))^2) / a^(k-1)) with hc
  have bbm : Measurable (bb v k) := (hv.bb_cont hk).measurable
  have m1 : Measurable (fun ω => ENNReal.ofReal
      ((min (G.b j ω) (bb v k 1) - bb v k (ω.2 j).1)^2)) :=
    ((((G.bm j).min measurable_const).sub (bbm.comp (am j))).pow_const 2).ennreal_ofReal
  have m2 : Measurable (fun ω => ENNReal.ofReal
      ((min (G.M hk i ω) (bb v k 1) - bb v k (T hk i ω))^2)) :=
    ((((G.Mm hk i).min measurable_const).sub (bbm.comp (T_m hk i))).pow_const 2).ennreal_ofReal
  have step : sdist σ ρ G v j ≤ c * (∫⁻ ω, ENNReal.ofReal
        ((min (G.M hk i ω) (bb v k 1) - bb v k (T hk i ω))^2) ∂(μ σ ρ k))
      + ENNReal.ofReal (3 * a * (bb v k a)^2) := by
    unfold sdist μ
    rw [lintegral_prod _ m1.aemeasurable, lintegral_prod _ m2.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono (fun s => single_core ρ G hv hk i j hi.symm s ha)).trans (le_of_eq ?_)
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine step.trans (add_le_add (mul_le_mul' le_rfl ?_) le_rfl)
  exact Finset.single_le_sum (f := fun i => ∫⁻ ω, ENNReal.ofReal
    ((min (G.M hk i ω) (bb v k 1) - bb v k (T hk i ω))^2) ∂(μ σ ρ k))
    (fun _ _ => zero_le) (Finset.mem_univ i)

/-- **Single bids**, two thresholds. -/
theorem single_distance (hv : Bdd v vb) (hk : 1 ≤ k) (r : Fin (k+1) → ℝ → ℝ)
    (rm : ∀ i, Measurable (r i)) (r0 : ∀ i t, 0 ≤ r i t) (hR : Regret σ ρ hk G v r)
    (hρ : wreg r ≠ ∞) (j : Fin (k+1)) {a θ : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hθ : θ ∈ Ioo (0:ℝ) 1) :
    sdist σ ρ G v j ≤ ENNReal.ofReal (Db v vb k (wreg r).toReal a θ) := by
  have a0 := ha.1
  have c0 : 0 ≤ (3 + 3 * 2^(k+1) * (vb / v (a/2))^2) / a^(k-1) :=
    div_nonneg (by positivity) (pow_nonneg a0.le _)
  have q0 : 0 ≤ 2 * ((k:ℝ) * vb) * Qb v vb k (wreg r).toReal θ :=
    mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) hv.vb0.le))
      (Qb_nonneg hv hk ENNReal.toReal_nonneg hθ)
  refine (single_of_rival σ ρ G hv hk j ha).trans ?_
  refine (add_le_add (mul_le_mul' le_rfl (rival_distance σ ρ G hv hk r rm r0 hR hρ hθ)) le_rfl).trans
    (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_add (mul_nonneg c0 q0)
    (mul_nonneg (mul_nonneg (by norm_num) a0.le) (sq_nonneg _))]
  rfl

lemma theta_mem (hv : Bdd v vb) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    a * (v (a/2) / vb)^2 ∈ Ioo (0:ℝ) 1 := by
  have a2 : a/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have p := hv.pos _ a2
  have h1 : v (a/2) / vb ≤ 1 := (div_le_one hv.vb0).2 (hv.le _ a2)
  have h0 : 0 < v (a/2) / vb := div_pos p hv.vb0
  have h2 : (v (a/2) / vb)^2 ≤ 1 := pow_le_one₀ h0.le h1
  exact ⟨mul_pos ha.1 (pow_pos h0 _),
    lt_of_le_of_lt (mul_le_of_le_one_right ha.1.le h2) ha.2⟩

/-- **Single bids**, one threshold: an explicit function of `ρ` and `a`. -/
theorem single_explicit (hv : Bdd v vb) (hk : 1 ≤ k) (r : Fin (k+1) → ℝ → ℝ)
    (rm : ∀ i, Measurable (r i)) (r0 : ∀ i t, 0 ≤ r i t) (hR : Regret σ ρ hk G v r)
    (hρ : wreg r ≠ ∞) (j : Fin (k+1)) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    sdist σ ρ G v j ≤ ENNReal.ofReal (Fb v vb k (wreg r).toReal a) :=
  single_distance σ ρ G hv hk r rm r0 hR hρ j ha (theta_mem hv ha)

/-- At `ρ = 0` the explicit function is `O(a)`. -/
lemma Fb_zero_le (hv : Bdd v vb) (hk : 1 ≤ k) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    Fb v vb k 0 a ≤ a * (vb^2 * (4 * k^2 * (3 + 3 * 2^(k+1)) + 3)) := by
  have a0 := ha.1
  have a2 : a/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have p := hv.pos _ a2
  have vb0 := hv.vb0
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  set q := v (a/2) / vb with hq
  have q0 : 0 < q := div_pos p vb0
  have q1 : q ≤ 1 := (div_le_one vb0).2 (hv.le _ a2)
  have inv : vb / v (a/2) = 1/q := by rw [hq, one_div_div]
  have b0 := hv.bb_nonneg hk a
  have b1 : bb v k a ≤ vb := (hv.bb_le hk a).trans (hv.bb1_le hk)
  have b2 : (bb v k a)^2 ≤ vb^2 := pow_le_pow_left₀ b0 b1 2
  have e : Fb v vb k 0 a = (3 + 3 * 2^(k+1) * (1/q)^2) / a^(k-1)
      * (2 * (k * vb) * (vb * (k * (2 * (a * q^2)^k)))) + 3 * a * (bb v k a)^2 := by
    unfold Fb Db Qb
    rw [← hq, inv]; simp
  rw [e]
  have pw : (a * q^2)^k / a^(k-1) ≤ a * q^2 := by
    have h1 : (q^2)^k ≤ q^2 := by
      have := pow_le_pow_of_le_one (sq_nonneg q) (pow_le_one₀ q0.le q1) hk
      simpa using this
    have h2 : a^k = a^(k-1) * a := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [div_le_iff₀ (pow_pos a0 _), mul_pow, h2]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (pow_nonneg a0.le (k-1)) a0.le)
    linarith
  have e2 : (3 + 3 * 2^(k+1) * (1/q)^2) / a^(k-1) * (2 * (k * vb) * (vb * (k * (2 * (a * q^2)^k))))
      = (4 * k^2 * vb^2) * ((3 + 3 * 2^(k+1) * (1/q)^2) * ((a * q^2)^k / a^(k-1))) := by ring
  have h3 : (3 + 3 * 2^(k+1) * (1/q)^2) * ((a * q^2)^k / a^(k-1))
      ≤ a * (3 + 3 * 2^(k+1)) := by
    refine (mul_le_mul_of_nonneg_left pw (by positivity)).trans ?_
    have e3 : (3 + 3 * 2^(k+1) * (1/q)^2) * (a * q^2) = a * (3 * q^2 + 3 * 2^(k+1)) := by
      have := q0.ne'; field_simp
    rw [e3]
    have : q^2 ≤ 1 := pow_le_one₀ q0.le q1
    exact mul_le_mul_of_nonneg_left (by linarith) a0.le
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 4 * k^2 * vb^2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 3 * a by linarith)
  rw [e2]
  refine (add_le_add h4 h5).trans (le_of_eq ?_)
  ring

/-- **The single bids tend to the equilibrium as `ρ → 0`**, uniformly over all plays. -/
theorem single_uniform (hv : Bdd v vb) (hk : 1 ≤ k) {η : ℝ} (η0 : 0 < η) :
    ∃ ρ0 > (0:ℝ), ∀ (S R : Type) [MeasurableSpace S] [MeasurableSpace R]
      (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
      (G : Play k S R) (r : Fin (k+1) → ℝ → ℝ), (∀ i, Measurable (r i)) → (∀ i t, 0 ≤ r i t) →
      Regret σ ρ hk G v r → wreg r ≤ ENNReal.ofReal ρ0 →
      ∀ j, sdist σ ρ G v j ≤ ENNReal.ofReal η := by
  have vb0 := hv.vb0
  set a := min (1/2) (η / (6 * vb^2)) with hadef
  have a0 : 0 < a := lt_min (by norm_num) (div_pos η0 (by positivity))
  have ha : a ∈ Ioo (0:ℝ) 1 := ⟨a0, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  set c := (3 + 3 * 2^(k+1) * (vb / v (a/2))^2) / a^(k-1) with hc
  have c0 : 0 < c := div_pos (by positivity) (pow_pos a0 _)
  obtain ⟨ρ0, p0, h⟩ := rival_uniform hv hk (div_pos η0 (mul_pos two_pos c0))
  refine ⟨ρ0, p0, ?_⟩
  intro S R _ _ σ ρ _ _ G r rm r0 hR hw j
  have h1 := h S R σ ρ G r rm r0 hR hw
  refine (single_of_rival σ ρ G hv hk j ha).trans ?_
  refine (add_le_add (mul_le_mul' le_rfl h1) le_rfl).trans ?_
  have b0 := hv.bb_nonneg hk a
  have b1 : bb v k a ≤ vb := (hv.bb_le hk a).trans (hv.bb1_le hk)
  rw [← ENNReal.ofReal_mul c0.le, ← ENNReal.ofReal_add
    (mul_nonneg c0.le (div_nonneg η0.le (mul_pos two_pos c0).le))
    (mul_nonneg (mul_nonneg (by norm_num) a0.le) (sq_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : c * (η / (2*c)) = η/2 := by have := c0.ne'; field_simp
  have h2 : 3 * a * (bb v k a)^2 ≤ η/2 := by
    have q : a * (6 * vb^2) ≤ η := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 b1 2) (show 0 ≤ 3 * a by linarith)
    nlinarith
  linarith

/-- **Uniqueness**: zero regret gives `b_j = β(t_j)` almost surely. -/
theorem zero_single (hv : Bdd v vb) (hk : 1 ≤ k) (hR : Regret σ ρ hk G v (fun _ _ => 0)) :
    ∀ᵐ ω ∂(μ σ ρ k), ∀ j, G.b j ω = bb v k (ω.2 j).1 := by
  have vb0 := hv.vb0
  have z := zero_rival σ ρ G hv hk hR
  rw [ae_all_iff]; intro j
  have d0 : sdist σ ρ G v j = 0 := by
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add (fun ε ε0 _ => ?_))
    rw [zero_add]
    have ε0' : (0:ℝ) < ε := ε0
    set a := min (1/2) ((ε:ℝ) / (3 * vb^2)) with hadef
    have a0 : 0 < a := lt_min (by norm_num) (div_pos ε0' (by positivity))
    have ha : a ∈ Ioo (0:ℝ) 1 := ⟨a0, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
    have h := single_of_rival σ ρ G hv hk j ha
    rw [z, mul_zero, zero_add] at h
    refine h.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have b0 := hv.bb_nonneg hk a
    have b1 : bb v k a ≤ vb := (hv.bb_le hk a).trans (hv.bb1_le hk)
    have q : a * (3 * vb^2) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 b1 2) (show 0 ≤ 3 * a by linarith)
    nlinarith
  have bbm : Measurable (bb v k) := (hv.bb_cont hk).measurable
  have m1 : Measurable (fun ω => ENNReal.ofReal
      ((min (G.b j ω) (bb v k 1) - bb v k (ω.2 j).1)^2)) :=
    ((((G.bm j).min measurable_const).sub (bbm.comp (am j))).pow_const 2).ennreal_ofReal
  filter_upwards [(lintegral_eq_zero_iff m1).1 d0, type_ae σ ρ hk] with ω h ⟨ht, _⟩
  have h' : (min (G.b j ω) (bb v k 1) - bb v k (ω.2 j).1)^2 ≤ 0 := ENNReal.ofReal_eq_zero.1 h
  have e : min (G.b j ω) (bb v k 1) = bb v k (ω.2 j).1 :=
    sub_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm h' (sq_nonneg _)))
  have lt : bb v k (ω.2 j).1 < bb v k 1 :=
    hv.bb_strict hk (Ioo_subset_Icc_self (ht j)) ⟨zero_le_one, le_rfl⟩ (ht j).2
  rcases le_total (G.b j ω) (bb v k 1) with c | c
  · rwa [min_eq_left c] at e
  · rw [min_eq_right c] at e; exact absurd e.symm lt.ne

/-- Overshoot of a single bid above the top equilibrium bid. -/
theorem single_overshoot (hv : Bdd v vb) (hk : 1 ≤ k) (r : Fin (k+1) → ℝ → ℝ)
    (rm : ∀ i, Measurable (r i)) (r0 : ∀ i t, 0 ≤ r i t) (hR : Regret σ ρ hk G v r)
    (hρ : wreg r ≠ ∞) (j : Fin (k+1)) :
    ∫⁻ ω, ENNReal.ofReal (G.b j ω - bb v k 1) ∂(μ σ ρ k) ≤ wreg r := by
  have : Nontrivial (Fin (k+1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨i, hi⟩ := exists_ne j
  refine le_trans (lintegral_mono (fun ω => ?_))
    (le_trans (Finset.single_le_sum (f := fun i => ∫⁻ ω, ENNReal.ofReal
      (G.M hk i ω - bb v k 1) ∂(μ σ ρ k)) (fun _ _ => zero_le) (Finset.mem_univ i))
      (overshoot σ ρ G hv hk r rm r0 hR hρ))
  refine ENNReal.ofReal_le_ofReal (sub_le_sub_right ?_ _)
  exact Finset.le_sup' (fun l => G.b l ω) (Finset.mem_erase.2 ⟨hi.symm, Finset.mem_univ j⟩)

end B81N

/-! ## 9. Deviation plays and `ε`-regret -/

namespace B81N
open B73
variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
variable (hk : 1 ≤ k) (G : Play k S R) {v : ℝ → ℝ} {vb : ℝ}

/-- `∫₀¹ min(c, e/t) dt = e (1 + ln(c/e))` for `0 < e ≤ c`. -/
lemma lint_min {c e : ℝ} (c0 : 0 < c) (e0 : 0 < e) (ec : e ≤ c) :
    ∫⁻ t, ENNReal.ofReal (min c (e/t)) ∂τ = ENNReal.ofReal (e * (1 + Real.log (c/e))) := by
  set f : ℝ → ℝ := fun t => min c (e/t) with hf
  set a := e/c with ha
  have a0 : 0 < a := div_pos e0 c0
  have a1 : a ≤ 1 := (div_le_one c0).2 ec
  have fm : Measurable f := measurable_const.min (measurable_const.div measurable_id)
  have fi : ∀ x y : ℝ, 0 ≤ x → x ≤ y → IntervalIntegrable f volume x y := by
    intro x y hx hxy
    refine (intervalIntegrable_const (c := c)).mono_fun fm.aestronglyMeasurable ?_
    rw [uIoc_of_le hxy]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have t0 : 0 ≤ t := hx.trans ht.1.le
    rw [Real.norm_of_nonneg (le_min c0.le (div_nonneg e0.le t0)), Real.norm_of_nonneg c0.le]
    exact min_le_left _ _
  have v : ∫ t in (0:ℝ)..1, f t = e * (1 + Real.log (c/e)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (fi 0 a le_rfl a0.le)
      (fi a 1 a0.le a1)]
    have p1 : ∫ t in (0:ℝ)..a, f t = e := by
      have : ∫ t in (0:ℝ)..a, f t = ∫ _ in (0:ℝ)..a, c := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall (fun t ht => ?_))
        rw [uIoc_of_le a0.le] at ht
        refine min_eq_left ((le_div_iff₀ ht.1).2 ?_)
        have := (le_div_iff₀ c0).1 ht.2
        linarith
      rw [this, intervalIntegral.integral_const, sub_zero, smul_eq_mul, ha, div_mul_cancel₀ _ c0.ne']
    have p2 : ∫ t in a..1, f t = e * Real.log (c/e) := by
      have : ∫ t in a..1, f t = ∫ t in a..1, e * t⁻¹ := by
        refine intervalIntegral.integral_congr (fun t ht => ?_)
        rw [uIcc_of_le a1] at ht
        have t0 : 0 < t := lt_of_lt_of_le a0 ht.1
        simp only [hf]
        rw [min_eq_right ((div_le_iff₀ t0).2 ?_), div_eq_mul_inv]
        have := (div_le_iff₀ c0).1 ht.1
        linarith
      rw [this, intervalIntegral.integral_const_mul, integral_inv_of_pos a0 one_pos, ha,
        one_div_div]
    rw [p1, p2]; ring
  rw [← v, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  unfold τ
  refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (fi 0 1 le_rfl zero_le_one)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact le_min c0.le (div_nonneg e0.le ht.1.le)


/-- Against a play in which bidder `i` bids `d` (any tie rule): `i` wins at least when `M_i < d`,
and pays `d` when winning. -/
lemma deviation_bounds (hk : 1 ≤ k) (i : Fin (k+1)) {d : ℝ} (d0 : 0 ≤ d) (G1 : Play k S R)
    (hd : ∀ y, G1.B i y = d) (ho : ∀ j, j ≠ i → G1.B j = G.B j) (t : ℝ) :
    ENNReal.ofReal (H σ ρ hk G i d) ≤ G1.W σ ρ i t ∧
      G1.Pay σ ρ i t = ENNReal.ofReal d * G1.W σ ρ i t := by
  constructor
  · have ms : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | G.M hk i ω < d} :=
      measurableSet_lt (G.Mm hk i) measurable_const
    rw [H, ofReal_measureReal, Play.W, ← lintegral_indicator_one ms]
    refine lintegral_mono (fun ω => ?_)
    by_cases hb : G.M hk i ω < d
    swap
    · rw [indicator_of_notMem (show ω ∉ {ω | G.M hk i ω < d} from hb)]; exact zero_le
    rw [indicator_of_mem (show ω ∈ {ω | G.M hk i ω < d} from hb), Pi.one_apply]
    have hz : ∀ j, j ≠ i → G1.q j (upd i t ω) = 0 := by
      intro j ne
      by_contra hne
      have := G1.hqw _ _ hne i
      have e1 : (upd i t ω).2 j = ω.2 j := by simp [upd, Function.update_of_ne ne]
      rw [hd, ho j ne, e1] at this
      have : d ≤ G.M hk i ω := le_trans this
        (Finset.le_sup' (fun l => G.b l ω) (Finset.mem_erase.2 ⟨ne, Finset.mem_univ j⟩))
      exact absurd hb (not_lt.2 this)
    have hq : G1.q i (upd i t ω) = 1 := by
      have h1 := G1.hq1 (upd i t ω)
      rwa [Finset.sum_eq_single i (fun j _ ne => hz j ne)
        (fun h => absurd (Finset.mem_univ i) h)] at h1
    rw [hq, ENNReal.ofReal_one]
  · rw [Play.Pay, Play.W, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr (fun ω => ?_)
    have : G1.b i (upd i t ω) = d := hd _
    rw [this, mul_comm, ENNReal.ofReal_mul d0]

/-- Deviation plays exist (ties split evenly). -/
lemma deviation_exists (i : Fin (k+1)) {d : ℝ} (d0 : 0 ≤ d) :
    ∃ G1 : Play k S R, (∀ y, G1.B i y = d) ∧ ∀ j, j ≠ i → G1.B j = G.B j := by
  classical
  refine ⟨mkPlay (Function.update G.B i (fun _ => d)) (fun j => ?_) (fun j y => ?_),
    fun y => ?_, fun j hj => ?_⟩
  · by_cases e : j = i
    · subst e; rw [Function.update_self]; exact measurable_const
    · rw [Function.update_of_ne e]; exact G.hBm j
  · by_cases e : j = i
    · subst e; rw [Function.update_self]; exact d0
    · rw [Function.update_of_ne e]; exact G.hB0 j y
  · show Function.update G.B i (fun _ => d) i y = d
    rw [Function.update_self]
  · show Function.update G.B i (fun _ => d) j = G.B j
    rw [Function.update_of_ne hj]

/-- One deviation inequality gives the inequality in terms of `P(M_i < d)`, for `d ≤ v(t)`. -/
lemma of_deviation (hk : 1 ≤ k) (i : Fin (k+1)) {d t V : ℝ} (d0 : 0 ≤ d) (dV : d ≤ V)
    (G1 : Play k S R) (hd : ∀ y, G1.B i y = d) (ho : ∀ j, j ≠ i → G1.B j = G.B j) (e : ℝ≥0∞)
    (h : ENNReal.ofReal V * G1.W σ ρ i t + G.Pay σ ρ i t
      ≤ G1.Pay σ ρ i t + (ENNReal.ofReal V * G.W σ ρ i t + e)) :
    ENNReal.ofReal ((V - d) * H σ ρ hk G i d) + G.Pay σ ρ i t
      ≤ ENNReal.ofReal V * G.W σ ρ i t + e := by
  obtain ⟨HW, PW⟩ := deviation_bounds σ ρ G hk i d0 G1 hd ho t
  rw [PW] at h
  have fW : G1.W σ ρ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G1.W_le_one σ ρ i t)
  have split : ENNReal.ofReal V * G1.W σ ρ i t
      = ENNReal.ofReal d * G1.W σ ρ i t + ENNReal.ofReal (V - d) * G1.W σ ρ i t := by
    rw [← add_mul, ← ENNReal.ofReal_add d0 (by linarith)]
    congr 2; ring
  rw [split, add_assoc] at h
  have h' := (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fW)).1 h
  refine le_trans (add_le_add ?_ le_rfl) h'
  rw [ENNReal.ofReal_mul (by linarith)]
  exact mul_le_mul' le_rfl HW

/-- Regret of at most `r` against **actual deviation plays** (any tie rule) implies `Regret r`. -/
theorem regret_of_deviations (hv : Bdd v vb) (hk : 1 ≤ k) (r : Fin (k+1) → ℝ → ℝ)
    (G' : Fin (k+1) → ℝ → Play k S R)
    (hd : ∀ i d, 0 ≤ d → ∀ y, (G' i d).B i y = d)
    (ho : ∀ i d, 0 ≤ d → ∀ j, j ≠ i → (G' i d).B j = G.B j)
    (h : ∀ i, ∀ᵐ t ∂τ, ∀ s ∈ Ioc (0:ℝ) t,
      ENNReal.ofReal (v t) * (G' i (bb v k s)).W σ ρ i t + G.Pay σ ρ i t
        ≤ (G' i (bb v k s)).Pay σ ρ i t
          + (ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal (r i t))) :
    Regret σ ρ hk G v r := by
  intro i
  filter_upwards [h i, τ_ae_mem] with t ht hI s hs
  have d0 := hv.bb_nonneg hk s
  have dV : bb v k s ≤ v t := by
    have m : bb v k s ≤ bb v k t := hv.bb_mono hk hs.2
    have l := hv.sub_beta hk hI
    have p : 0 ≤ v t / ((k:ℝ)+1) := div_nonneg (hv.pos t hI).le (by positivity)
    linarith
  exact of_deviation σ ρ G hk i d0 dV _ (hd i _ d0) (ho i _ d0) _ (ht s hs)

/-- The `ρ` that goes with `ε`-regret: `N (N-1) ε (1 + ln(vb/ε))`. -/
noncomputable def rhoE (vb : ℝ) (k : ℕ) (ε : ℝ) : ℝ := (k+1) * k * (ε * (1 + Real.log (vb/ε)))

lemma rhoE_nonneg {vb ε : ℝ} (k : ℕ) (ε0 : 0 < ε) (ε1 : ε ≤ vb) : 0 ≤ rhoE vb k ε := by
  have : 0 ≤ Real.log (vb/ε) := Real.log_nonneg ((one_le_div ε0).2 ε1)
  unfold rhoE; positivity

/-- **Every type regrets at most `ε`** against every bid and nobody bids above the value: then the
hypotheses of all the bounds hold with `ρ ≤ N (N-1) ε (1 + ln(vb/ε))`. -/
theorem eps_regret (hv : Bdd v vb) (hk : 1 ≤ k) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ vb)
    (above : ∀ i s t u, t ∈ Ioo (0:ℝ) 1 → G.B i (s, (t, u)) ≤ v t)
    (hR : ∀ i, ∀ᵐ t ∂τ, ∀ d : ℝ, 0 ≤ d →
      ENNReal.ofReal ((v t - d) * H σ ρ hk G i d) + G.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal ε) :
    ∃ r : Fin (k+1) → ℝ → ℝ, (∀ i, Measurable (r i)) ∧ (∀ i t, 0 ≤ r i t) ∧
      Regret σ ρ hk G v r ∧ wreg r ≤ ENNReal.ofReal (rhoE vb k ε) := by
  set r : Fin (k+1) → ℝ → ℝ := fun _ t => max (min ε (v t)) 0 with hr
  have rm : ∀ i, Measurable (r i) := fun _ => (measurable_const.min hv.meas).max measurable_const
  have r0 : ∀ i t, 0 ≤ r i t := fun _ _ => le_max_right _ _
  have pay : ∀ i : Fin (k+1), ∀ t ∈ Ioo (0:ℝ) 1,
      G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) * G.W σ ρ i t := by
    intro i t ht
    rw [Play.Pay, Play.W, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono (fun ω => ?_)
    have hb : G.b i (upd i t ω) ≤ v t := by
      have e : (upd i t ω).2 i = (t, (ω.2 i).2) := by simp [upd]
      show G.B i ((upd i t ω).1, (upd i t ω).2 i) ≤ v t
      rw [e]; exact above i _ t _ ht
    rw [← ENNReal.ofReal_mul (hv.pos t ht).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm (v t)]
    exact mul_le_mul_of_nonneg_left hb (G.hq0 i _)
  have reg : Regret σ ρ hk G v r := by
    intro i
    filter_upwards [hR i, τ_ae_mem] with t h hI s hs
    have vt := hv.pos t hI
    have e : r i t = min ε (v t) := max_eq_left (le_min ε0.le vt.le)
    rw [e]
    have d0 := hv.bb_nonneg hk s
    rcases le_total ε (v t) with h' | h'
    · rw [min_eq_left h']; exact h _ d0
    · rw [min_eq_right h', add_comm (ENNReal.ofReal (v t) * G.W σ ρ i t)]
      refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (pay i t hI)
      have h1 : H σ ρ hk G i (bb v k s) ≤ 1 := measureReal_le_one
      have h2 : 0 ≤ H σ ρ hk G i (bb v k s) := measureReal_nonneg
      have dV : bb v k s ≤ v t := by
        have m : bb v k s ≤ bb v k t := hv.bb_mono hk hs.2
        have l := hv.sub_beta hk hI
        have p : 0 ≤ v t / ((k:ℝ)+1) := div_nonneg vt.le (by positivity)
        linarith
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ v t - bb v k s by linarith)
      linarith
  refine ⟨r, rm, r0, reg, ?_⟩
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have each : ∀ i : Fin (k+1), ∫⁻ t, ENNReal.ofReal (k * r i t / t) ∂τ
      ≤ ENNReal.ofReal (k * (ε * (1 + Real.log (vb/ε)))) := by
    intro i
    have le : ∫⁻ t, ENNReal.ofReal (k * r i t / t) ∂τ
        ≤ ENNReal.ofReal k * ∫⁻ t, ENNReal.ofReal (min vb (ε/t)) ∂τ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [τ_ae_mem] with t ht
      have vt := hv.pos t ht
      have e : r i t = min ε (v t) := max_eq_left (le_min ε0.le vt.le)
      rw [← ENNReal.ofReal_mul k0, e, mul_div_assoc]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_min ?_ ?_) k0)
      · exact (div_le_div_of_nonneg_right (min_le_right _ _) ht.1.le).trans (hv.ratio_le hk ht)
      · exact div_le_div_of_nonneg_right (min_le_left _ _) ht.1.le
    rw [lint_min hv.vb0 ε0 ε1, ← ENNReal.ofReal_mul k0] at le
    exact le
  refine (Finset.sum_le_sum (fun i _ => each i)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  unfold rhoE; push_cast; ring

lemma Fb_mono (hv : Bdd v vb) (hk : 1 ≤ k) {x y a : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y)
    (ha : a ∈ Ioo (0:ℝ) 1) : Fb v vb k x a ≤ Fb v vb k y a := by
  have hθ := theta_mem hv ha
  set θ := a * (v (a/2) / vb)^2 with hθd
  have z := bb_pos hv hk hθ
  have vθ := hv.pos θ hθ
  have Λ0 : 0 ≤ Lam v vb θ := le_trans zero_le_one (le_max_left _ _)
  have vb0 := hv.vb0
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have q : Qb v vb k x θ ≤ Qb v vb k y θ := by
    unfold Qb
    refine add_le_add xy (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) vb0.le)
    · exact div_le_div_of_nonneg_right xy z.le
    · refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) k0
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left xy (by positivity)) vθ.le
  unfold Fb Db
  rw [← hθd]
  have a0 := ha.1
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q (by positivity))
    (div_nonneg (by positivity) (pow_nonneg a0.le _))) le_rfl

/-- `ε`-regret: single bids. -/
theorem eps_single (hv : Bdd v vb) (hk : 1 ≤ k) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ vb)
    (above : ∀ i s t u, t ∈ Ioo (0:ℝ) 1 → G.B i (s, (t, u)) ≤ v t)
    (hR : ∀ i, ∀ᵐ t ∂τ, ∀ d : ℝ, 0 ≤ d →
      ENNReal.ofReal ((v t - d) * H σ ρ hk G i d) + G.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal ε)
    (j : Fin (k+1)) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    sdist σ ρ G v j ≤ ENNReal.ofReal (Fb v vb k (rhoE vb k ε) a) := by
  obtain ⟨r, rm, r0, reg, w⟩ := eps_regret σ ρ G hv hk ε0 ε1 above hR
  have hρ : wreg r ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top w
  have le : (wreg r).toReal ≤ rhoE vb k ε := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top w
    rwa [ENNReal.toReal_ofReal (rhoE_nonneg k ε0 ε1)] at this
  exact (single_explicit σ ρ G hv hk r rm r0 reg hρ j ha).trans
    (ENNReal.ofReal_le_ofReal (Fb_mono hv hk ENNReal.toReal_nonneg le ha))

/-- The same when the `ε`-regret is against actual deviation plays. -/
theorem eps_single_deviations (hv : Bdd v vb) (hk : 1 ≤ k) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ vb)
    (above : ∀ i s t u, t ∈ Ioo (0:ℝ) 1 → G.B i (s, (t, u)) ≤ v t)
    (G' : Fin (k+1) → ℝ → Play k S R)
    (hd : ∀ i d, 0 ≤ d → ∀ y, (G' i d).B i y = d)
    (ho : ∀ i d, 0 ≤ d → ∀ j, j ≠ i → (G' i d).B j = G.B j)
    (h : ∀ i, ∀ᵐ t ∂τ, ∀ d : ℝ, 0 ≤ d →
      ENNReal.ofReal (v t) * (G' i d).W σ ρ i t + G.Pay σ ρ i t
        ≤ (G' i d).Pay σ ρ i t + (ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal ε))
    (j : Fin (k+1)) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    sdist σ ρ G v j ≤ ENNReal.ofReal (Fb v vb k (rhoE vb k ε) a) := by
  refine eps_single σ ρ G hv hk ε0 ε1 above (fun i => ?_) j ha
  filter_upwards [h i, τ_ae_mem] with t ht hI d d0
  have vt := hv.pos t hI
  rcases le_or_gt d (v t) with c | c
  · exact of_deviation σ ρ G hk i d0 c _ (hd i d d0) (ho i d d0) _ (ht d d0)
  · have H0' : 0 ≤ H σ ρ hk G i d := measureReal_nonneg
    have : (v t - d) * H σ ρ hk G i d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) H0'
    rw [ENNReal.ofReal_of_nonpos this, zero_add]
    refine le_trans ?_ le_self_add
    rw [Play.Pay, Play.W, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono (fun ω => ?_)
    have hb : G.b i (upd i t ω) ≤ v t := by
      have e : (upd i t ω).2 i = (t, (ω.2 i).2) := by simp [upd]
      show G.B i ((upd i t ω).1, (upd i t ω).2 i) ≤ v t
      rw [e]; exact above i _ t _ hI
    rw [← ENNReal.ofReal_mul vt.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm (v t)]
    exact mul_le_mul_of_nonneg_left hb (G.hq0 i _)

/-- Non-vacuity of the `ε`-regret hypotheses: the equilibrium satisfies them for every `ε`. -/
theorem eps_example (hv : Bdd v vb) (hk : 1 ≤ k) :
    ∃ G : Play k S R, (∀ i s t u, t ∈ Ioo (0:ℝ) 1 → G.B i (s, (t, u)) ≤ v t) ∧
      ∀ ε : ℝ, ∀ i, ∀ᵐ t ∂τ, ∀ d : ℝ, 0 ≤ d →
        ENNReal.ofReal ((v t - d) * H σ ρ hk G i d) + G.Pay σ ρ i t
          ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal ε := by
  obtain ⟨G, hB, _, hN⟩ := usual_noRegret σ ρ hk hv.value
  refine ⟨G, fun i s t u ht => ?_, fun ε i => ?_⟩
  · have e : G.B i (s, (t, u)) = bb v k t := hB i _
    have l := hv.sub_beta hk ht
    have p : 0 ≤ v t / ((k:ℝ)+1) := div_nonneg (hv.pos t ht).le (by positivity)
    rw [e]; linarith
  · filter_upwards [hN i] with t h d d0
    rcases lt_or_ge d (v t) with c | c
    · exact (h.2 d d0 c).trans le_self_add
    · have H0' : 0 ≤ H σ ρ hk G i d := measureReal_nonneg
      have : (v t - d) * H σ ρ hk G i d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) H0'
      rw [ENNReal.ofReal_of_nonpos this, zero_add]
      exact h.1.trans le_self_add

end B81N

/-! # Theorem 2: `(v - β) t^(N-2)` must be nondecreasing -/

namespace B88
open B73

/-- The value function: positive, strictly increasing, continuous on (0,1). -/
structure Law (v : ℝ → ℝ) : Prop where
  meas : Measurable v
  pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < v t
  mono : StrictMonoOn v (Ioo 0 1)
  cont : ContinuousOn v (Ioo 0 1)

/-! ## 1. The equilibrium bid `β = beta v k`, with `k = N-1` -/

noncomputable def J (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := ∫ r in (0:ℝ)..t, (k:ℝ) * r^(k-1) * v r

lemma beta_eq (v : ℝ → ℝ) (k : ℕ) {t : ℝ} (t0 : 0 ≤ t) : beta v k t = J v k t / t^k := by
  unfold beta J
  rw [intervalIntegral.integral_of_le t0, integral_Ioc_eq_integral_Ioo]
  have : (fun r => (k:ℝ) * r^(k-1) * v r) = fun r => (k:ℝ) * (r^(k-1) * v r) := by
    funext r; ring
  rw [this, integral_const_mul]; ring

namespace Law
variable {v : ℝ → ℝ} (h : Law v) {k : ℕ}
include h

lemma ii {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun r => (k:ℝ) * r^(k-1) * v r) volume 0 b := by
  refine (intervalIntegrable_const (c := (k:ℝ) * v b)).mono_fun
    (((measurable_const.mul (measurable_id.pow_const _)).mul h.meas).aestronglyMeasurable) ?_
  rw [uIoc_of_le hb.1.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have rI : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1, lt_of_le_of_lt hr.2 hb.2⟩
  have vr := (h.pos r rI).le
  have vb := (h.pos b hb).le
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have p1 : r^(k-1) ≤ 1 := pow_le_one₀ rI.1.le rI.2.le
  have p0 : 0 ≤ r^(k-1) := pow_nonneg rI.1.le _
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg k0 p0) vr),
    Real.norm_of_nonneg (mul_nonneg k0 vb)]
  exact mul_le_mul (mul_le_of_le_one_right k0 p1) (h.mono.monotoneOn rI hb hr.2) vr k0

lemma ii2 {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun r => (k:ℝ) * r^(k-1) * v r) volume a b :=
  (h.ii (k := k) ha).symm.trans (h.ii hb)

lemma J_sub {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    J v k b - J v k a = ∫ r in a..b, (k:ℝ) * r^(k-1) * v r :=
  intervalIntegral.integral_interval_sub_left (h.ii hb) (h.ii ha)

omit h in
lemma int_kpow (hk : 1 ≤ k) (a b c : ℝ) :
    ∫ r in a..b, (k:ℝ) * r^(k-1) * c = c * (b^k - a^k) := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow]
  have e : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have e2 : ((k-1 : ℕ):ℝ) + 1 = k := by exact_mod_cast e
  rw [e, e2]
  have : (k:ℝ) ≠ 0 := by
    have : (0:ℝ) < k := by exact_mod_cast hk
    linarith
  field_simp

lemma beta_lt (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : beta v k t < v t := by
  have t0 := ht.1
  rw [beta_eq v k t0.le, div_lt_iff₀ (pow_pos t0 _)]
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have ci : IntervalIntegrable (fun r : ℝ => (k:ℝ) * r^(k-1) * v t) volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have pos : 0 < ∫ r in (0:ℝ)..t, ((k:ℝ) * r^(k-1) * v t - (k:ℝ) * r^(k-1) * v r) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (ci.sub (h.ii ht)) (fun r hr => ?_) t0
    have rI : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1, hr.2.trans ht.2⟩
    have := h.mono rI ht hr.2
    rw [← mul_sub]
    exact mul_pos (mul_pos k0 (pow_pos hr.1 _)) (by linarith)
  rw [intervalIntegral.integral_sub ci (h.ii ht), int_kpow hk, zero_pow (by omega), sub_zero] at pos
  unfold J; linarith

lemma J_nonneg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ J v k t := by
  refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1.le ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.1.le _))
    (h.pos r ⟨hr.1, hr.2.trans ht.2⟩).le

lemma beta_nonneg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ beta v k t := by
  rw [beta_eq v k ht.1.le]
  exact div_nonneg (h.J_nonneg ht) (pow_nonneg ht.1.le _)

lemma beta_deriv (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (beta v k) (k * ((v t - beta v k t) / t)) t := by
  have t0 := ht.1
  have dJ : HasDerivAt (J v k) ((k:ℝ) * t^(k-1) * v t) t := by
    have cont : ContinuousOn (fun r => (k:ℝ) * r^(k-1) * v r) (Ioo 0 1) :=
      ((continuous_const.mul (continuous_pow _)).continuousOn).mul h.cont
    exact intervalIntegral.integral_hasDerivAt_right (h.ii ht)
      (cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  have d := dJ.div (hasDerivAt_pow k t) (pow_ne_zero _ t0.ne')
  have ev : beta v k =ᶠ[𝓝 t] fun u => J v k u / u^k := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact beta_eq v k hu.1.le
  refine (d.congr_of_eventuallyEq ev).congr_deriv ?_
  rw [beta_eq v k t0.le]
  have e : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have := (pow_pos t0 (k-1)).ne'; have := t0.ne'
  rw [e]; field_simp

lemma beta_cont (hk : 1 ≤ k) : ContinuousOn (beta v k) (Ioo 0 1) :=
  fun _ ht => (h.beta_deriv hk ht).continuousAt.continuousWithinAt

lemma beta_strict (hk : 1 ≤ k) : StrictMonoOn (beta v k) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (h.beta_cont hk) (fun t ht => ?_)
  rw [interior_Ioo] at ht
  rw [(h.beta_deriv hk ht).deriv]
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have := h.beta_lt hk ht
  exact mul_pos k0 (div_pos (by linarith) ht.1)

end Law

/-- The bid of a type: `β` on (0,1), and 0 elsewhere (a set of types of probability 0). -/
noncomputable def bb (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (Ioo (0:ℝ) 1).indicator (beta v k) t

lemma bb_eq {v : ℝ → ℝ} {k : ℕ} {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : bb v k t = beta v k t :=
  indicator_of_mem ht _

lemma bb_m {v : ℝ → ℝ} (h : Law v) {k : ℕ} (hk : 1 ≤ k) : Measurable (bb v k) := by
  classical
  have : Measurable ((Ioo (0:ℝ) 1).piecewise (beta v k) (fun _ => 0)) :=
    (h.beta_cont hk).measurable_piecewise continuousOn_const measurableSet_Ioo
  unfold bb
  convert this using 1
  funext t
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem ht, Set.piecewise_eq_of_mem _ _ _ ht]
  · rw [indicator_of_notMem ht, Set.piecewise_eq_of_notMem _ _ _ ht]

lemma bb_nonneg {v : ℝ → ℝ} (h : Law v) {k : ℕ} (t : ℝ) : 0 ≤ bb v k t :=
  indicator_nonneg (fun _ hu => h.beta_nonneg hu) t

/-! ## 2. Cells: the pooled bid and exact one-sided bounds -/

/-- Win probability of a cell `[a,b]` (equal splitting): `∫₀¹ (a + z(b-a))^k dz`. -/
noncomputable def wsh (k : ℕ) (a b : ℝ) : ℝ := ∫ z in (0:ℝ)..1, (a + z*(b-a))^k

/-- The public draw in a cell: `U^k` is uniform on `[a^k, b^k]`. -/
noncomputable def U (k : ℕ) (a b w : ℝ) : ℝ := (a^k + w*(b^k - a^k))^((k:ℝ)⁻¹)

/-- Mean bid of the cell. -/
noncomputable def bbar (v : ℝ → ℝ) (k : ℕ) (a b : ℝ) : ℝ := ∫ w, bb v k (U k a b w) ∂τ

lemma U_pow {k : ℕ} (hk : 1 ≤ k) {a b w : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (w0 : 0 ≤ w) :
    (U k a b w)^k = a^k + w*(b^k - a^k) := by
  have : a^k ≤ b^k := pow_le_pow_left₀ a0 ab _
  exact Real.rpow_inv_natCast_pow (add_nonneg (pow_nonneg a0 _)
    (mul_nonneg w0 (sub_nonneg.2 this))) (by omega)

lemma U_nonneg {k : ℕ} {a b w : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (w0 : 0 ≤ w) : 0 ≤ U k a b w := by
  have : a^k ≤ b^k := pow_le_pow_left₀ a0 ab _
  exact Real.rpow_nonneg (add_nonneg (pow_nonneg a0 _) (mul_nonneg w0 (sub_nonneg.2 this))) _

lemma U_mem {k : ℕ} (hk : 1 ≤ k) {a b w : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    U k a b w ∈ Icc a b := by
  have d : 0 ≤ b^k - a^k := sub_nonneg.2 (pow_le_pow_left₀ a0 ab _)
  have p := U_pow hk a0 ab w0
  have u0 := U_nonneg (k := k) a0 ab w0
  have k0 : k ≠ 0 := by omega
  constructor
  · refine (pow_le_pow_iff_left₀ a0 u0 k0).1 ?_
    rw [p]; linarith [mul_nonneg w0 d]
  · refine (pow_le_pow_iff_left₀ u0 (a0.trans ab) k0).1 ?_
    rw [p]; linarith [mul_le_of_le_one_left d w1]

lemma U_mem_open {k : ℕ} (hk : 1 ≤ k) {a b w : ℝ} (a0 : 0 ≤ a) (ab : a < b) (w0 : 0 < w)
    (w1 : w < 1) : U k a b w ∈ Ioo a b := by
  have k0 : k ≠ 0 := by omega
  have d : 0 < b^k - a^k := sub_pos.2 (pow_lt_pow_left₀ ab a0 k0)
  have p := U_pow hk a0 ab.le w0.le
  have u0 := U_nonneg (k := k) a0 ab.le w0.le
  constructor
  · refine lt_of_pow_lt_pow_left₀ k u0 ?_
    rw [p]; linarith [mul_pos w0 d]
  · refine lt_of_pow_lt_pow_left₀ k (a0.trans ab.le) ?_
    rw [p]; linarith [mul_lt_of_lt_one_left d w1]

lemma U_self {k : ℕ} (hk : 1 ≤ k) {a w : ℝ} (a0 : 0 ≤ a) : U k a a w = a := by
  unfold U
  rw [sub_self, mul_zero, add_zero]
  exact Real.pow_rpow_inv_natCast a0 (by omega)

lemma wsh_self (k : ℕ) (a : ℝ) : wsh k a a = a^k := by
  simp [wsh]

lemma wsh_eq (k : ℕ) {a b : ℝ} (ab : a ≠ b) :
    wsh k a b = (b^(k+1) - a^(k+1)) / ((k+1) * (b-a)) := by
  have d : b - a ≠ 0 := sub_ne_zero.2 ab.symm
  unfold wsh
  have e : ∫ z in (0:ℝ)..1, (a + z*(b-a))^k = ∫ z in (0:ℝ)..1, ((b-a)*z + a)^k :=
    intervalIntegral.integral_congr (fun z _ => by ring)
  rw [e, intervalIntegral.integral_comp_mul_add (fun x => x^k) d, integral_pow, smul_eq_mul,
    mul_zero, zero_add, mul_one, sub_add_cancel]
  have : (k:ℝ)+1 ≠ 0 := by positivity
  field_simp

lemma wsh_mem {k : ℕ} {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) : wsh k a b ∈ Icc (a^k) (b^k) := by
  have ci : IntervalIntegrable (fun z : ℝ => (a + z*(b-a))^k) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have mem : ∀ z ∈ Icc (0:ℝ) 1, a ≤ a + z*(b-a) ∧ a + z*(b-a) ≤ b := by
    intro z hz
    have h1 := mul_nonneg hz.1 (sub_nonneg.2 ab)
    have h2 := mul_le_of_le_one_left (sub_nonneg.2 ab) hz.2
    exact ⟨by linarith, by linarith⟩
  constructor
  · have := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (c := a^k)) ci (fun z hz => pow_le_pow_left₀ a0 (mem z hz).1 k)
    simpa [wsh] using this
  · have := intervalIntegral.integral_mono_on zero_le_one ci
      (intervalIntegrable_const (c := b^k))
      (fun z hz => pow_le_pow_left₀ (a0.trans (mem z hz).1) (mem z hz).2 k)
    simpa [wsh] using this

/-- `a^n - b^n ≥ n b^(n-1) (a-b)` for `0 ≤ b ≤ a`. -/
lemma pow_sub_ge (n : ℕ) {a b : ℝ} (b0 : 0 ≤ b) (ab : b ≤ a) :
    n * b^(n-1) * (a-b) ≤ a^n - b^n := by
  rw [← geom_sum₂_mul a b n]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 ab)
  calc (n:ℝ) * b^(n-1) = ∑ i ∈ Finset.range n, b^(n-1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have : i + (n - 1 - i) = n - 1 := by rw [Finset.mem_range] at hi; omega
        calc b^(n-1) = b^i * b^(n-1-i) := by rw [← pow_add, this]
          _ ≤ a^i * b^(n-1-i) := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ b0 ab _) (pow_nonneg b0 _)

lemma pow_sub_le (n : ℕ) {a b : ℝ} (b0 : 0 ≤ b) (ab : b ≤ a) :
    a^n - b^n ≤ n * a^(n-1) * (a-b) := by
  have a0 : 0 ≤ a := b0.trans ab
  rw [← geom_sum₂_mul a b n]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 ab)
  calc ∑ i ∈ Finset.range n, a^i * b^(n-1-i) ≤ ∑ i ∈ Finset.range n, a^(n-1) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have : i + (n - 1 - i) = n - 1 := by rw [Finset.mem_range] at hi; omega
        calc a^i * b^(n-1-i) ≤ a^i * a^(n-1-i) := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ b0 ab _) (pow_nonneg a0 _)
          _ = a^(n-1) := by rw [← pow_add, this]
    _ = n * a^(n-1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Binomial expansion to third order with a nonnegative remainder of order `x^4`. -/
lemma binom4 (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1,
    0 ≤ (1+x)^n - (1 + n*x + n*(n-1)/2*x^2 + n*(n-1)*(n-2)/6*x^3) ∧
    (1+x)^n - (1 + n*x + n*(n-1)/2*x^2 + n*(n-1)*(n-2)/6*x^3) ≤ C*x^4 := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun x _ => by simp⟩
  | succ n ih =>
    obtain ⟨C, C0, h⟩ := ih
    have c3 : (0:ℝ) ≤ n*(n-1)*(n-2)/6 := by
      rcases n with _ | _ | n
      · simp
      · simp
      · have a : (0:ℝ) ≤ n := Nat.cast_nonneg _
        have e : (((n+2 : ℕ):ℝ)) * (((n+2 : ℕ):ℝ)-1) * (((n+2 : ℕ):ℝ)-2)/6
            = ((n:ℝ)+2)*((n:ℝ)+1)*n/6 := by push_cast; ring
        rw [e]; positivity
    refine ⟨2*C + n*(n-1)*(n-2)/6, by linarith, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := h x hx
    have e : (1+x)^(n+1) - (1 + ((n+1 : ℕ):ℝ)*x + ((n+1 : ℕ):ℝ)*(((n+1 : ℕ):ℝ)-1)/2*x^2
          + ((n+1 : ℕ):ℝ)*(((n+1 : ℕ):ℝ)-1)*(((n+1 : ℕ):ℝ)-2)/6*x^3)
        = (1+x) * ((1+x)^n - (1 + n*x + n*(n-1)/2*x^2 + n*(n-1)*(n-2)/6*x^3))
          + n*(n-1)*(n-2)/6*x^4 := by
      push_cast; ring
    rw [e]
    have x4 : (0:ℝ) ≤ x^4 := by positivity
    refine ⟨add_nonneg (mul_nonneg (by linarith [hx.1]) h1) (mul_nonneg c3 x4), ?_⟩
    have := mul_le_mul (show 1+x ≤ 2 by linarith [hx.2]) h2 h1 (by norm_num : (0:ℝ) ≤ 2)
    nlinarith

set_option maxHeartbeats 2000000 in
/-- The cell of relative length `x` at `a = 1`: the only estimate that uses the size of `k`. -/
lemma cell_const {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (η0 : 0 < η) : ∃ x0 > (0:ℝ), ∀ x ∈ Ioc (0:ℝ) x0,
    -(k*(2*k+1)/12 + η) * x^2 ≤
      (((1+x)^(k+1) - 1) / ((k+1)*x) - 1)
        - k * (((1+x)^(k+1) - 1) / ((k+1)*x))
            * (((1+x)^k * x - ((1+x)^(k+1) - 1)/(k+1)) / ((1+x)^k - 1)) := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith
  obtain ⟨Ck, Ck0, hCk⟩ := binom4 k
  obtain ⟨Cs, Cs0, hCs⟩ := binom4 (k+1)
  set ec : ℝ := η / (2*k) with hec
  have ec0 : 0 < ec := div_pos η0 (by linarith)
  set c : ℝ := (k-1)/12 + ec with hc
  have c0 : 0 ≤ c := by rw [hc]; have : (0:ℝ) ≤ (k-1)/12 := by linarith
                        linarith
  set k2 : ℝ := k*(k-1)/2 with hk2
  set k3 : ℝ := k*(k-1)*(k-2)/6 with hk3
  set Cw : ℝ := k*(k-1)/6 + Cs/(k+1) with hCw
  have k30 : 0 ≤ k3 := by
    rcases eq_or_lt_of_le hk with e | e
    · rw [hk3, ← e]; norm_num
    · have : (2:ℝ) ≤ k := by exact_mod_cast e
      rw [hk3]
      have : 0 ≤ (k:ℝ)*(k-1)*(k-2) := mul_nonneg (mul_nonneg k0.le (by linarith)) (by linarith)
      linarith
  have k20 : 0 ≤ k2 := by
    rw [hk2]
    have : 0 ≤ (k:ℝ)*(k-1) := mul_nonneg k0.le (by linarith)
    linarith
  have Cw0 : 0 ≤ Cw := by
    rw [hCw]
    have : 0 ≤ (k:ℝ)*(k-1) := mul_nonneg k0.le (by linarith)
    have : 0 ≤ Cs/(k+1) := div_nonneg Cs0 (by positivity)
    linarith
  set A : ℝ := k*k3 + k*Ck + 1 with hA
  have A0 : 0 < A := by
    have := mul_nonneg k0.le k30
    have := mul_nonneg k0.le Ck0
    linarith
  set B : ℝ := k*(k*c/2 + Cw/2) + Cw*k*c + 1 with hB
  have B0 : 0 < B := by
    have h1 : 0 ≤ (k:ℝ)*(k*c/2 + Cw/2) :=
      mul_nonneg k0.le (add_nonneg (div_nonneg (mul_nonneg k0.le c0) two_pos.le)
        (div_nonneg Cw0 two_pos.le))
    have h2 : 0 ≤ Cw*k*c := mul_nonneg (mul_nonneg Cw0 k0.le) c0
    linarith
  set x1 : ℝ := k*(k+1)*ec/A with hx1
  have x10 : 0 < x1 := div_pos (mul_pos (mul_pos k0 (by linarith)) ec0) A0
  set x2 : ℝ := η/(2*B) with hx2
  have x20 : 0 < x2 := div_pos η0 (by linarith)
  refine ⟨min 1 (min x1 x2), lt_min one_pos (lt_min x10 x20), fun x hx => ?_⟩
  have x0 := hx.1
  have xle1 : x ≤ 1 := hx.2.trans (min_le_left _ _)
  have xx1 : x ≤ x1 := hx.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have xx2 : x ≤ x2 := hx.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have xI : x ∈ Icc (0:ℝ) 1 := ⟨x0.le, xle1⟩
  set y := (1+x)^k with hy
  set w1 := ((1+x)^(k+1) - 1) / ((k+1)*x) with hw1
  set I1 := (y * x - ((1+x)^(k+1) - 1)/(k+1)) / (y - 1) with hI1
  have y1 : 0 < y - 1 := by
    have : 1 < y := one_lt_pow₀ (by linarith) (by omega)
    linarith
  have kx : (k:ℝ)+1 ≠ 0 := by positivity
  -- bounds for `w1`
  obtain ⟨s1, s2⟩ := hCs x xI
  set rs := (1+x)^(k+1) - (1 + ((k+1 : ℕ):ℝ)*x + ((k+1 : ℕ):ℝ)*(((k+1 : ℕ):ℝ)-1)/2*x^2
    + ((k+1 : ℕ):ℝ)*(((k+1 : ℕ):ℝ)-1)*(((k+1 : ℕ):ℝ)-2)/6*x^3) with hrs
  have w1e : w1 = 1 + k*x/2 + k*(k-1)/6*x^2 + rs/((k+1)*x) := by
    have e : (1+x)^(k+1) - 1 = (k+1)*x * (1 + k*x/2 + k*(k-1)/6*x^2) + rs := by
      rw [hrs]; push_cast; ring
    rw [hw1, e, add_div, mul_div_cancel_left₀]
    exact mul_ne_zero kx x0.ne'
  have rsw0 : 0 ≤ rs/((k+1)*x) := div_nonneg s1 (mul_nonneg (by positivity) x0.le)
  have rsw1 : rs/((k+1)*x) ≤ Cs/(k+1) * x^2 := by
    rw [div_le_iff₀ (mul_pos (by positivity) x0)]
    have e : Cs/(k+1) * x^2 * ((k+1)*x) = Cs * x^3 := by field_simp
    rw [e]
    refine s2.trans (mul_le_mul_of_nonneg_left ?_ Cs0)
    exact pow_le_pow_of_le_one x0.le xle1 (by norm_num)
  have wlo : 1 + k*x/2 + k*(k-1)/6*x^2 ≤ w1 := by rw [w1e]; linarith
  have whi : w1 ≤ 1 + k*x/2 + Cw*x^2 := by
    have e : Cw * x^2 = k*(k-1)/6*x^2 + Cs/(k+1)*x^2 := by rw [hCw]; ring
    rw [w1e, e]; linarith
  have w10 : 0 ≤ w1 := by
    have h1 : 0 ≤ (k:ℝ)*x/2 := div_nonneg (mul_nonneg k0.le x0.le) two_pos.le
    have h2 : 0 ≤ (k:ℝ)*(k-1)/6*x^2 :=
      mul_nonneg (div_nonneg (mul_nonneg k0.le (by linarith)) (by norm_num)) (sq_nonneg _)
    linarith
  -- bound for `I1`
  have I1le : I1 ≤ x/2 + c*x^2 := by
    rw [hI1, div_le_iff₀ y1]
    obtain ⟨t1, t2⟩ := hCk x xI
    set r := y - (1 + (k:ℝ)*x + k*(k-1)/2*x^2 + k*(k-1)*(k-2)/6*x^3) with hr
    have ye : y = 1 + k*x + k2*x^2 + k3*x^3 + r := by rw [hr, hk2, hk3]; ring
    have pe : (1+x)^(k+1) = y * (1+x) := by rw [hy, pow_succ]
    rw [pe]
    have main : (k+1) * (y*x) - (y*(1+x) - 1) ≤ (k+1) * ((x/2 + c*x^2) * (y-1)) := by
      have diff : (k+1) * ((x/2 + c*x^2) * (y-1)) - ((k+1) * (y*x) - (y*(1+x) - 1))
          = k*(k+1)*ec*x^3 - k*k3*x^4 + (k+1)*(k3/2 + c*k2)*x^4 + (k+1)*c*k3*x^5
            + (k+1)*r*(x/2 + c*x^2) + r*(1 - k*x) := by
        have hcc : c = (k-1)/12 + ec := hc
        rw [ye, hcc, hk2, hk3]; ring
      have x4 : 0 ≤ x^4 := by positivity
      have x5 : 0 ≤ x^5 := by positivity
      have h1 : 0 ≤ (k+1)*(k3/2 + c*k2)*x^4 :=
        mul_nonneg (mul_nonneg (by positivity) (add_nonneg (by linarith) (mul_nonneg c0 k20))) x4
      have h2 : 0 ≤ (k+1)*c*k3*x^5 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) c0) k30) x5
      have h3 : 0 ≤ (k+1)*r*(x/2 + c*x^2) :=
        mul_nonneg (mul_nonneg (by positivity) t1)
          (add_nonneg (by linarith) (mul_nonneg c0 (sq_nonneg _)))
      have h4 : -(k*Ck*x^4) ≤ r*(1 - k*x) := by
        have a : r * (k*x) ≤ Ck*x^4 * (k*x) :=
          mul_le_mul_of_nonneg_right t2 (mul_nonneg k0.le x0.le)
        have b : Ck*x^4 * (k*x) ≤ k*Ck*x^4 := by
          have := mul_le_mul_of_nonneg_left xle1 (mul_nonneg (mul_nonneg k0.le Ck0) x4)
          have e1 : Ck*x^4 * (k*x) = k*Ck*x^4*x := by ring
          rw [e1]; linarith only [this]
        have e2 : r*(1 - k*x) = r - r*(k*x) := by ring
        rw [e2]; linarith only [a, b, t1]
      have h5 : (k*k3 + k*Ck)*x^4 ≤ k*(k+1)*ec*x^3 := by
        have a : A * x ≤ k*(k+1)*ec := by
          have := (le_div_iff₀ A0).1 xx1
          rw [mul_comm]; exact this
        have b : (k*k3 + k*Ck) * x ≤ k*(k+1)*ec := by
          refine le_trans (mul_le_mul_of_nonneg_right ?_ x0.le) a
          rw [hA]; linarith only []
        have := mul_le_mul_of_nonneg_right b (show 0 ≤ x^3 by positivity)
        have e1 : (k*k3 + k*Ck) * x * x^3 = (k*k3 + k*Ck) * x^4 := by ring
        rwa [e1] at this
      have e3 : (k*k3 + k*Ck)*x^4 = k*k3*x^4 + k*Ck*x^4 := by ring
      linarith only [diff, h1, h2, h3, h4, h5, e3]
    have e1 : y * x - (y*(1+x) - 1)/(k+1) = ((k+1) * (y*x) - (y*(1+x) - 1)) / (k+1) := by
      field_simp
    rw [e1, div_le_iff₀ (by positivity : (0:ℝ) < k+1)]
    linarith
  have I10 : 0 ≤ k * w1 := mul_nonneg k0.le w10
  have prod : k * w1 * I1 ≤ k * (1 + k*x/2 + Cw*x^2) * (x/2 + c*x^2) := by
    refine (mul_le_mul_of_nonneg_left I1le I10).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left whi k0.le)
      (add_nonneg (by linarith) (mul_nonneg c0 (sq_nonneg _)))
  have small : (k*(k*c/2 + Cw/2))*x^3 + (Cw*k*c)*x^4 ≤ η/2*x^2 := by
    have a : B * x ≤ η/2 := by
      have := (le_div_iff₀ (show (0:ℝ) < 2*B by linarith only [B0])).1 xx2
      have e : B*x = x*(2*B)/2 := by ring
      rw [e]; linarith only [this]
    have x43 : x^4 ≤ x^3 := pow_le_pow_of_le_one x0.le xle1 (by norm_num)
    have h2 : 0 ≤ Cw*k*c := mul_nonneg (mul_nonneg Cw0 k0.le) c0
    have h3 := mul_le_mul_of_nonneg_left x43 h2
    have h4 : (k*(k*c/2 + Cw/2) + Cw*k*c) * x ≤ η/2 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ x0.le) a
      rw [hB]; linarith only []
    have := mul_le_mul_of_nonneg_right h4 (sq_nonneg x)
    have e1 : (k*(k*c/2 + Cw/2) + Cw*k*c) * x * x^2
        = (k*(k*c/2 + Cw/2))*x^3 + (Cw*k*c)*x^3 := by ring
    linarith only [this, e1, h3]
  have kec : (k:ℝ)*ec = η/2 := by rw [hec]; field_simp
  have expand : k*x/2 + k*(k-1)/6*x^2 - k * (1 + k*x/2 + Cw*x^2) * (x/2 + c*x^2)
      = -(k*(2*k+1)/12 + k*ec)*x^2 - ((k*(k*c/2 + Cw/2))*x^3 + (Cw*k*c)*x^4) := by
    have hcc : c = (k-1)/12 + ec := hc
    rw [hcc]; ring
  rw [kec] at expand
  have lhs : -(k*(2*k+1)/12 + η)*x^2
      = -(k*(2*k+1)/12 + η/2)*x^2 - η/2*x^2 := by ring
  rw [lhs]
  linarith only [prod, small, wlo, expand]

end B88

/-! ## 3. One cell -/

namespace B88
open B73

variable {v : ℝ → ℝ} {k : ℕ}

/-- `g(t) = (v(t) - β(t))/t`, so that `β' = k g`. -/
noncomputable def gq (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := (v t - beta v k t) / t

/-- `D(t) = w (v(t) - mean bid) - t^k (v(t) - β(t))`: following in the cell `[a,b]` minus
the equilibrium payoff. -/
noncomputable def Dc (v : ℝ → ℝ) (k : ℕ) (a b t : ℝ) : ℝ :=
  wsh k a b * (v t - bbar v k a b) - t^k * (v t - bb v k t)

lemma mem01 {Y0 Y1 r : ℝ} (hY0 : 0 < Y0) (hY1 : Y1 < 1) (hr : r ∈ Icc Y0 Y1) : r ∈ Ioo (0:ℝ) 1 :=
  ⟨hY0.trans_le hr.1, hr.2.trans_lt hY1⟩

set_option maxHeartbeats 1000000 in
/-- **The exact cell inequality** (in place of the second-order expansion). -/
lemma cell_bound (h : Law v) (hk : 1 ≤ k) {Y0 Y1 al ga t p1 P Q Q1 x0 β : ℝ}
    (hY0 : 0 < Y0) (hY1 : Y1 < 1) (alY : Y0 ≤ al) (gaY : ga ≤ Y1) (alga : al < ga)
    (ht : t ∈ Icc al ga) (p10 : 0 ≤ p1) (p1P : p1 ≤ P) (Q10 : 0 ≤ Q1)
    (PQ : P ≤ (k+1)*Q) (β0 : 0 ≤ β)
    (L : ∀ x y, Y0 ≤ x → x ≤ y → y ≤ Y1 → p1*(y-x) ≤ v y - v x ∧ v y - v x ≤ P*(y-x))
    (Gr : ∀ r ∈ Icc Y0 Y1, Q ≤ gq v k r ∧ gq v k r ≤ Q1)
    (xs : ga - al ≤ x0 * al)
    (hc : ∀ x ∈ Ioc (0:ℝ) x0, -β * x^2 ≤
      (((1+x)^(k+1) - 1) / ((k+1)*x) - 1)
        - k * (((1+x)^(k+1) - 1) / ((k+1)*x))
            * (((1+x)^k * x - ((1+x)^(k+1) - 1)/(k+1)) / ((1+x)^k - 1))) :
    (ga-al)^2 * (al^(k-1) * (al * k * (((k+1)*Q - P)/Y1) / 6 - β * Q1) - (P - p1) * k * ga^(k-1))
      + p1 * k * al^(k-1) / 2 * ((t-al)*(ga-t)) ≤ Dc v k al ga t := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith
  set l := ga - al with hl
  have l0 : 0 < l := by rw [hl]; linarith
  have al0 : 0 < al := hY0.trans_le alY
  have ga0 : 0 < ga := al0.trans alga
  have alI : al ∈ Ioo (0:ℝ) 1 := mem01 hY0 hY1 ⟨alY, alga.le.trans gaY⟩
  have gaI : ga ∈ Ioo (0:ℝ) 1 := mem01 hY0 hY1 ⟨alY.trans alga.le, gaY⟩
  have tI : t ∈ Ioo (0:ℝ) 1 := mem01 hY0 hY1 ⟨alY.trans ht.1, ht.2.trans gaY⟩
  have t0 := tI.1
  have inI : ∀ r ∈ Icc al ga, r ∈ Ioo (0:ℝ) 1 := fun r hr =>
    mem01 hY0 hY1 ⟨alY.trans hr.1, hr.2.trans gaY⟩
  have u01 : uIcc al ga = Icc al ga := uIcc_of_le alga.le
  set Δ := ga^k - al^k with hΔ
  have Δ0 : 0 < Δ := by rw [hΔ]; exact sub_pos.2 (pow_lt_pow_left₀ alga al0.le (by omega))
  -- continuity on the cell
  have cβ : ContinuousOn (beta v k) (Icc al ga) := (h.beta_cont hk).mono (fun r hr => inI r hr)
  have cg : ContinuousOn (gq v k) (Icc al ga) :=
    ((h.cont.mono (fun r hr => inI r hr)).sub cβ).div continuousOn_id
      (fun r hr => (inI r hr).1.ne')
  have cpow : ∀ n : ℕ, ContinuousOn (fun u : ℝ => u^n) (Icc al ga) := fun n => continuousOn_pow n
  have iic : ∀ f : ℝ → ℝ, ContinuousOn f (Icc al ga) → IntervalIntegrable f volume al ga := by
    intro f hf
    exact ContinuousOn.intervalIntegrable (by rwa [u01])
  -- change of variables: the mean bid
  have bbarE : bbar v k al ga = ∫ u in al..ga, beta v k u * (k * u^(k-1) / Δ) := by
    have e0 : bbar v k al ga = ∫ w in (0:ℝ)..1, bb v k (U k al ga w) := by
      rw [bbar, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      rfl
    have dφ : ∀ u ∈ uIcc al ga, HasDerivAt (fun u : ℝ => (u^k - al^k)/Δ) (k * u^(k-1) / Δ) u :=
      fun u _ => ((hasDerivAt_pow k u).sub_const _).div_const _
    have cφ : ContinuousOn (fun u : ℝ => k * u^(k-1) / Δ) (uIcc al ga) :=
      ((continuous_const.mul (continuous_pow _)).div_const _).continuousOn
    have Uc : Continuous (fun w => U k al ga w) := by
      unfold U
      exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (inv_nonneg.2 k0.le))
    have img : (fun u : ℝ => (u^k - al^k)/Δ) '' uIcc al ga ⊆ Icc 0 1 := by
      rintro _ ⟨u, hu, rfl⟩
      rw [u01] at hu
      have h1 : al^k ≤ u^k := pow_le_pow_left₀ al0.le hu.1 _
      have h2 : u^k ≤ ga^k := pow_le_pow_left₀ (al0.le.trans hu.1) hu.2 _
      exact ⟨div_nonneg (by linarith) Δ0.le, (div_le_one Δ0).2 (by rw [hΔ]; linarith)⟩
    have Um : ∀ w ∈ Icc (0:ℝ) 1, U k al ga w ∈ Ioo (0:ℝ) 1 := fun w hw =>
      inI _ (U_mem hk al0.le alga.le hw.1 hw.2)
    have cf : ContinuousOn (fun w => beta v k (U k al ga w))
        ((fun u : ℝ => (u^k - al^k)/Δ) '' uIcc al ga) :=
      (h.beta_cont hk).comp Uc.continuousOn (fun w hw => Um w (img hw))
    have cv := intervalIntegral.integral_comp_mul_deriv' dφ cφ cf
    have a0' : (al^k - al^k)/Δ = 0 := by rw [sub_self, zero_div]
    have a1' : (ga^k - al^k)/Δ = 1 := by rw [← hΔ, div_self Δ0.ne']
    rw [a0', a1'] at cv
    have lhs : ∫ u in al..ga, ((fun w => beta v k (U k al ga w)) ∘ fun u => (u^k - al^k)/Δ) u
          * (k * u^(k-1) / Δ) = ∫ u in al..ga, beta v k u * (k * u^(k-1) / Δ) := by
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [u01] at hu
      have u0 : 0 ≤ u := al0.le.trans hu.1
      have e : U k al ga ((u^k - al^k)/Δ) = u := by
        unfold U
        rw [← hΔ, div_mul_cancel₀ _ Δ0.ne', add_sub_cancel]
        exact Real.pow_rpow_inv_natCast u0 (by omega)
      simp only [Function.comp_apply, e]
    rw [lhs] at cv
    rw [e0, cv]
    refine intervalIntegral.integral_congr (fun w hw => ?_)
    rw [uIcc_of_le zero_le_one] at hw
    exact bb_eq (Um w hw)
  -- integration by parts
  set ψ : ℝ → ℝ := fun u => (ga^k - u^k)/Δ with hψ
  have cψ : ContinuousOn ψ (Icc al ga) := (continuousOn_const.sub (cpow k)).div_const _
  have dmass : ∫ u in al..ga, k * u^(k-1) / Δ = 1 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
    have e : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have e2 : ((k-1 : ℕ):ℝ) + 1 = k := by exact_mod_cast e
    rw [e, e2, ← hΔ]
    have := k0.ne'; have := Δ0.ne'
    field_simp
  have cd : ContinuousOn (fun u : ℝ => k * u^(k-1) / Δ) (Icc al ga) :=
    ((continuous_const.mul (continuous_pow _)).div_const _).continuousOn
  set E := ∫ u in al..ga, k * gq v k u * ψ u with hE
  have parts : bbar v k al ga - beta v k al = E := by
    have dF : ∀ u ∈ uIcc al ga, HasDerivAt (fun u => -(ψ u) * (beta v k u - beta v k al))
        (beta v k u * (k * u^(k-1) / Δ) - beta v k al * (k * u^(k-1) / Δ) - k * gq v k u * ψ u) u := by
      intro u hu
      rw [u01] at hu
      have d1 : HasDerivAt ψ (-(k * u^(k-1)) / Δ) u :=
        ((hasDerivAt_pow k u).const_sub _).div_const _
      have d2 := (h.beta_deriv hk (inI u hu)).sub_const (beta v k al)
      refine (d1.neg.mul d2).congr_deriv ?_
      simp only [gq, Pi.neg_apply]; ring
    have i1 := iic (fun u => beta v k u * (k * u^(k-1) / Δ)) (cβ.mul cd)
    have i2 := iic (fun u => beta v k al * (k * u^(k-1) / Δ)) (continuousOn_const.mul cd)
    have i3 := iic (fun u => k * gq v k u * ψ u) ((continuousOn_const.mul cg).mul cψ)
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt dF ((i1.sub i2).sub i3)
    rw [intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, dmass, mul_one, ← bbarE, ← hE] at ftc
    have z1 : ψ ga = 0 := by simp [hψ]
    have z2 : beta v k al - beta v k al = 0 := sub_self _
    rw [z1, z2] at ftc
    simp only [neg_zero, zero_mul, mul_zero, sub_zero] at ftc
    linarith
  -- the weights `ψ`
  have ψ01 : ∀ u ∈ Icc al ga, 0 ≤ ψ u := by
    intro u hu
    have : u^k ≤ ga^k := pow_le_pow_left₀ (al0.le.trans hu.1) hu.2 _
    exact div_nonneg (by linarith) Δ0.le
  have ψlow : ∀ u ∈ Icc al ga, (ga - u)/l ≤ ψ u := by
    intro u hu
    have cv := (convexOn_pow (𝕜 := ℝ) k).2 (show al ∈ Ici (0:ℝ) from al0.le)
      (show ga ∈ Ici (0:ℝ) from ga0.le)
      (show 0 ≤ (ga-u)/l from div_nonneg (by linarith only [hu.2]) l0.le)
      (show 0 ≤ (u-al)/l from div_nonneg (by linarith only [hu.1]) l0.le)
      (show (ga-u)/l + (u-al)/l = 1 by
        have := l0.ne'; rw [← add_div, div_eq_one_iff_eq this, hl]; ring)
    simp only [smul_eq_mul] at cv
    have e : (ga-u)/l * al + (u-al)/l * ga = u := by
      have := l0.ne'; field_simp; rw [hl]; ring
    rw [e] at cv
    have e2 : (u-al)/l = 1 - (ga-u)/l := by
      have := l0.ne'; field_simp; rw [hl]; ring
    rw [e2] at cv
    show (ga - u)/l ≤ (ga^k - u^k)/Δ
    rw [le_div_iff₀ Δ0, hΔ]; nlinarith
  set I := ∫ u in al..ga, ψ u with hI
  set I2 := ∫ u in al..ga, (u - al) * ψ u with hI2
  have I2low : l^2/6 ≤ I2 := by
    have c1 : ContinuousOn (fun u => (u - al) * ((ga - u)/l)) (Icc al ga) := by
      exact (continuousOn_id.sub continuousOn_const).mul
        ((continuousOn_const.sub continuousOn_id).div_const _)
    have mono := intervalIntegral.integral_mono_on alga.le (iic _ c1)
      (iic (fun u => (u - al) * ψ u) ((continuousOn_id.sub continuousOn_const).mul cψ))
      (fun u hu => mul_le_mul_of_nonneg_left (ψlow u hu) (by linarith [hu.1]))
    have val : ∫ u in al..ga, (u - al) * ((ga - u)/l) = l^2/6 := by
      have d : ∀ u ∈ uIcc al ga, HasDerivAt (fun u => (l*(u-al)^2/2 - (u-al)^3/3)/l)
          ((u - al) * ((ga - u)/l)) u := by
        intro u _
        have d0 := (hasDerivAt_id u).sub_const al
        refine ((((d0.pow 2).const_mul l).div_const 2).sub ((d0.pow 3).div_const 3)
          |>.div_const l).congr_deriv ?_
        have := l0.ne'
        simp only [id_eq, Pi.pow_apply, Nat.add_one_sub_one, pow_one, mul_one]
        push_cast
        rw [hl] at this ⊢; field_simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (iic _ c1), ← hl]
      have := l0.ne'
      field_simp; ring
    rw [val] at mono
    exact mono
  -- `g` is decreasing
  set κ := ((k+1)*Q - P)/Y1 with hκ
  have Y10 : 0 < Y1 := al0.trans (alga.trans_le gaY)
  have κ0 : 0 ≤ κ := div_nonneg (by linarith) Y10.le
  have gal := Gr al ⟨alY, alga.le.trans gaY⟩
  have gdec : ∀ r ∈ Icc al ga, gq v k r ≤ gq v k al - κ * (r - al) := by
    intro r hr
    have rI := inI r hr
    have s0 : 0 ≤ r - al := by linarith [hr.1]
    have βdiff : (k:ℝ) * Q * (r - al) ≤ beta v k r - beta v k al := by
      have cr : Icc al r ⊆ Icc al ga := Icc_subset_Icc le_rfl hr.2
      have ur : uIcc al r = Icc al r := uIcc_of_le hr.1
      have cgr : IntervalIntegrable (fun u => (k:ℝ) * gq v k u) volume al r :=
        ContinuousOn.intervalIntegrable (by rw [ur]; exact continuousOn_const.mul (cg.mono cr))
      have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := beta v k)
        (f' := fun u => (k:ℝ) * gq v k u) (fun u hu => by
          rw [ur] at hu; exact h.beta_deriv hk (inI u (cr hu))) cgr
      have mono := intervalIntegral.integral_mono_on hr.1 (intervalIntegrable_const (c := (k:ℝ)*Q))
        cgr (fun u hu => mul_le_mul_of_nonneg_left
          (Gr u ⟨alY.trans hu.1, hu.2.trans (hr.2.trans gaY)⟩).1 k0.le)
      rw [intervalIntegral.integral_const, smul_eq_mul, ftc] at mono
      linarith
    have vdiff := (L al r alY hr.1 (hr.2.trans gaY)).2
    have e : gq v k r - gq v k al
        = ((v r - v al) - (beta v k r - beta v k al) - gq v k al * (r - al)) / r := by
      have := rI.1.ne'; have := al0.ne'
      unfold gq; field_simp; ring
    have m := mul_le_mul_of_nonneg_right gal.1 s0
    have le : gq v k r - gq v k al ≤ -(((k+1)*Q - P) * (r - al)) / r := by
      rw [e]
      exact div_le_div_of_nonneg_right (by nlinarith) rI.1.le
    have le2 : -(((k+1)*Q - P) * (r - al)) / r ≤ -(κ * (r - al)) := by
      rw [neg_div]
      refine neg_le_neg ?_
      have e2 : κ * (r - al) = ((k+1)*Q - P) * (r - al) / Y1 := by rw [hκ]; ring
      rw [e2]
      exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) s0) rI.1 (hr.2.trans gaY)
    linarith
  have Eup : E ≤ k * gq v k al * I - k * κ * I2 := by
    have i1 := iic (fun u => k * gq v k al * ψ u) (continuousOn_const.mul cψ)
    have i2 := iic (fun u => k * κ * ((u - al) * ψ u))
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul cψ))
    have mono := intervalIntegral.integral_mono_on alga.le
      (iic (fun u => k * gq v k u * ψ u) ((continuousOn_const.mul cg).mul cψ)) (i1.sub i2)
      (fun u hu => by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (gdec u hu) k0.le) (ψ01 u hu)
        nlinarith)
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← hE, ← hI, ← hI2] at mono
    exact mono
  -- the win probability
  set w := wsh k al ga with hw
  have wm := wsh_mem (k := k) al0.le alga.le
  rw [← hw] at wm
  have w0 : 0 ≤ w := (pow_nonneg al0.le _).trans wm.1
  have pk : al^k = al^(k-1) * al := by rw [← pow_succ, Nat.sub_add_cancel hk]
  -- value at the left end
  have Dal : al^(k-1) * (al * k * κ / 6 - β * Q1) * l^2 ≤ Dc v k al ga al := by
    have e1 : Dc v k al ga al = (w - al^k) * (al * gq v k al) - w * E := by
      have : al * gq v k al = v al - beta v k al := by
        unfold gq; rw [mul_div_cancel₀ _ al0.ne']
      rw [Dc, ← hw, bb_eq alI, ← parts, this]; ring
    have e2 : al * (w - al^k) - w * k * I = al^(k+1) * (((((1+l/al)^(k+1) - 1) / ((k+1)*(l/al)) - 1)
        - k * (((1+l/al)^(k+1) - 1) / ((k+1)*(l/al)))
            * (((1+l/al)^k * (l/al) - ((1+l/al)^(k+1) - 1)/(k+1)) / ((1+l/al)^k - 1)))) := by
      set x := l/al with hx
      have x0' : 0 < x := div_pos l0 al0
      have gax : ga = al * (1+x) := by
        rw [hx]; have := al0.ne'; field_simp; rw [hl]; ring
      have lx : l = al * x := by rw [hx]; have := al0.ne'; field_simp
      have y1 : 0 < (1+x)^k - 1 := by
        have : 1 < (1+x)^k := one_lt_pow₀ (by linarith) (by omega)
        linarith
      have wE : w = al^k * (((1+x)^(k+1) - 1) / ((k+1)*x)) := by
        rw [hw, wsh_eq k alga.ne, ← hl, lx, gax, mul_pow, pow_succ al k]
        have := al0.ne'; have := x0'.ne'
        have : (k:ℝ)+1 ≠ 0 := by positivity
        field_simp
      have IE : I = al * (((1+x)^k * x - ((1+x)^(k+1) - 1)/(k+1)) / ((1+x)^k - 1)) := by
        have i1 : ∫ u in al..ga, ψ u = (ga^k * (ga - al) - (ga^(k+1) - al^(k+1))/(k+1)) / Δ := by
          rw [hψ]
          simp only
          rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
            intervalIntegrable_const (iic _ (cpow k)), intervalIntegral.integral_const,
            integral_pow, smul_eq_mul, mul_comm (ga - al)]
        have D : Δ = al^k * ((1+x)^k - 1) := by rw [hΔ, gax, mul_pow]; ring
        rw [hI, i1, D, ← hl, lx, gax, mul_pow, mul_pow al (1+x) (k+1), pow_succ al k]
        have := al0.ne'; have := y1.ne'
        have : (k:ℝ)+1 ≠ 0 := by positivity
        have := (pow_pos al0 k).ne'
        field_simp
      rw [wE, IE, pow_succ al k]; ring
    have xI : l/al ∈ Ioc (0:ℝ) x0 := ⟨div_pos l0 al0, (div_le_iff₀ al0).2 xs⟩
    have B := hc _ xI
    have Blow : -(β * al^(k-1) * l^2) ≤ al * (w - al^k) - w * k * I := by
      rw [e2]
      have := mul_le_mul_of_nonneg_left B (pow_nonneg al0.le (k+1))
      refine le_trans (le_of_eq ?_) this
      have p1' : al^(k+1) = al^(k-1) * al^2 := by
        rw [← pow_add]; congr 1; omega
      rw [p1']; have := al0.ne'; field_simp
    have gal0 : 0 ≤ gq v k al :=
      div_nonneg (by have := h.beta_lt hk alI; linarith) al0.le
    have t1 : -(Q1 * (β * al^(k-1) * l^2))
        ≤ gq v k al * (al * (w - al^k) - w * k * I) := by
      have a := mul_le_mul_of_nonneg_left Blow gal0
      have b : gq v k al * (β * al^(k-1) * l^2) ≤ Q1 * (β * al^(k-1) * l^2) :=
        mul_le_mul_of_nonneg_right gal.2
          (mul_nonneg (mul_nonneg β0 (pow_nonneg al0.le _)) (sq_nonneg _))
      linarith
    have t2 : al^k * (k * κ * (l^2/6)) ≤ w * (k * κ * I2) := by
      refine mul_le_mul wm.1 (mul_le_mul_of_nonneg_left I2low (mul_nonneg k0.le κ0))
        (mul_nonneg (mul_nonneg k0.le κ0) (by positivity)) w0
    have t3 := mul_le_mul_of_nonneg_left Eup w0
    rw [e1]
    have e3 : al^(k-1) * (al * k * κ / 6 - β * Q1) * l^2
        = al^k * (k * κ * (l^2/6)) - Q1 * (β * al^(k-1) * l^2) := by rw [pk]; ring
    rw [e3]
    have e4 : gq v k al * (al * (w - al^k) - w * k * I) + w * (k * κ * I2)
        = (w - al^k) * (al * gq v k al) - w * (k * gq v k al * I - k * κ * I2) := by ring
    linarith
  -- from the left end to `t`
  set s := t - al with hs
  have s0 : 0 ≤ s := by rw [hs]; linarith [ht.1]
  have sl : s ≤ l := by rw [hs, hl]; linarith [ht.2]
  have gat : ga - t = l - s := by rw [hl, hs]; ring
  have step : p1 * k * al^(k-1) / 2 * (s * (ga - t)) - (P - p1) * k * ga^(k-1) * l^2
      ≤ Dc v k al ga t - Dc v k al ga al := by
    have cr : Icc al t ⊆ Icc al ga := Icc_subset_Icc le_rfl ht.2
    have ur : uIcc al t = Icc al t := uIcc_of_le ht.1
    have ct : ∀ f : ℝ → ℝ, ContinuousOn f (Icc al t) → IntervalIntegrable f volume al t :=
      fun f hf => ContinuousOn.intervalIntegrable (by rwa [ur])
    have cv : ContinuousOn v (Icc al t) := h.cont.mono (fun r hr => inI r (cr hr))
    have ck : Continuous (fun r : ℝ => (k:ℝ) * r^(k-1)) := by fun_prop
    set Iv := ∫ r in al..t, (k:ℝ) * r^(k-1) * (v r - v al) with hIv
    have e1 : Dc v k al ga t - Dc v k al ga al = (w - t^k) * (v t - v al) + Iv := by
      have eI : Iv = (J v k t - J v k al) - v al * (t^k - al^k) := by
        rw [h.J_sub alI tI, ← Law.int_kpow hk al t (v al), hIv,
          ← intervalIntegral.integral_sub (h.ii2 alI tI)
            (ct (fun r => (k:ℝ) * r^(k-1) * v al) (ck.mul continuous_const).continuousOn)]
        exact intervalIntegral.integral_congr (fun r _ => by ring)
      have Jt : J v k t = t^k * beta v k t := by
        rw [beta_eq v k t0.le]; have := (pow_pos t0 k).ne'; field_simp
      have Ja : J v k al = al^k * beta v k al := by
        rw [beta_eq v k al0.le]; have := (pow_pos al0 k).ne'; field_simp
      rw [Dc, Dc, ← hw, bb_eq tI, bb_eq alI, eI, Jt, Ja]; ring
    have Δv := L al t alY ht.1 (ht.2.trans gaY)
    rw [← hs] at Δv
    have tk : t^k ∈ Icc (al^k) (ga^k) :=
      ⟨pow_le_pow_left₀ al0.le ht.1 _, pow_le_pow_left₀ t0.le ht.2 _⟩
    have absw : |w - t^k| ≤ k * ga^(k-1) * l := by
      have d := pow_sub_le k al0.le alga.le
      rw [← hl] at d
      rw [abs_le]
      exact ⟨by linarith [wm.1, tk.2], by linarith [wm.2, tk.1]⟩
    have first : (w - t^k) * (p1 * s) - (P - p1) * k * ga^(k-1) * l^2 ≤ (w - t^k) * (v t - v al) := by
      set d := v t - v al - p1 * s with hd
      have d0 : 0 ≤ d := by rw [hd]; linarith [Δv.1]
      have d1 : d ≤ (P - p1) * l := by
        have e1 : (P - p1) * s = P*s - p1*s := by ring
        have h1 : d ≤ (P - p1) * s := by rw [hd, e1]; linarith only [Δv.2]
        exact h1.trans (mul_le_mul_of_nonneg_left sl (by linarith only [p1P]))
      have e : v t - v al = p1 * s + d := by rw [hd]; ring
      have m : |(w - t^k) * d| ≤ (k * ga^(k-1) * l) * ((P - p1) * l) := by
        rw [abs_mul, abs_of_nonneg d0]
        exact mul_le_mul absw d1 d0
          (mul_nonneg (mul_nonneg k0.le (pow_nonneg ga0.le _)) l0.le)
      have := (abs_le.1 m).1
      rw [e, mul_add]
      nlinarith
    have second : p1 * (∫ r in al..t, (k:ℝ) * r^(k-1) * (r - al)) ≤ Iv := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1
        (ct (fun r => p1 * ((k:ℝ) * r^(k-1) * (r - al)))
          (continuous_const.mul (ck.mul (continuous_id.sub continuous_const))).continuousOn)
        (ct (fun r => (k:ℝ) * r^(k-1) * (v r - v al))
          (ck.continuousOn.mul (cv.sub continuousOn_const))) (fun r hr => ?_)
      have := (L al r alY hr.1 (hr.2.trans (ht.2.trans gaY))).1
      have r0 : 0 ≤ r := al0.le.trans hr.1
      have := mul_le_mul_of_nonneg_left this
        (mul_nonneg k0.le (pow_nonneg r0 (k-1)))
      linarith
    have byparts : ∫ r in al..t, (k:ℝ) * r^(k-1) * (r - al)
        = t^k * s - ∫ z in (0:ℝ)..1, (al + z*s)^k * s := by
      have d : ∀ r ∈ uIcc al t, HasDerivAt (fun r : ℝ => r^k * (r - al))
          ((k:ℝ) * r^(k-1) * (r - al) + r^k) r := by
        intro r _
        refine ((hasDerivAt_pow k r).mul ((hasDerivAt_id r).sub_const al)).congr_deriv ?_
        simp
      have i1 := ct (fun r => (k:ℝ) * r^(k-1) * (r - al))
        (ck.mul (continuous_id.sub continuous_const)).continuousOn
      have i2 := ct (fun r => r^k) (continuous_pow k).continuousOn
      have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt d (i1.add i2)
      rw [intervalIntegral.integral_add i1 i2, sub_self, mul_zero, sub_zero, ← hs] at ftc
      have sub : ∫ z in (0:ℝ)..1, (al + z*s)^k * s = ∫ r in al..t, r^k := by
        rw [intervalIntegral.integral_mul_const]
        have e : ∫ z in (0:ℝ)..1, (al + z*s)^k = ∫ z in (0:ℝ)..1, (s*z + al)^k :=
          intervalIntegral.integral_congr (fun z _ => by ring)
        have := intervalIntegral.mul_integral_comp_mul_add (f := fun x : ℝ => x^k)
          (a := (0:ℝ)) (b := 1) s al
        rw [mul_zero, zero_add, mul_one] at this
        rw [e, mul_comm, this]
        congr 1
        rw [hs]; ring
      rw [sub]; linarith
    have conv : k * al^(k-1) * (l - s)/2 * s ≤ w * s - ∫ z in (0:ℝ)..1, (al + z*s)^k * s := by
      have c1 : Continuous (fun z : ℝ => (al + z*l)^k) := by fun_prop
      have c2 : Continuous (fun z : ℝ => (al + z*s)^k) := by fun_prop
      have mono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (Continuous.intervalIntegrable (μ := volume)
          (show Continuous (fun z : ℝ => (k:ℝ) * al^(k-1) * (l - s) * z) by fun_prop) 0 1)
        ((c1.intervalIntegrable (μ := volume) 0 1).sub (c2.intervalIntegrable 0 1)) (fun z hz => by
          have b0 : 0 ≤ al + z*s := add_nonneg al0.le (mul_nonneg hz.1 s0)
          have ab : al + z*s ≤ al + z*l := by linarith [mul_le_mul_of_nonneg_left sl hz.1]
          have h1 := pow_sub_ge k b0 ab
          have h2 : al^(k-1) ≤ (al + z*s)^(k-1) :=
            pow_le_pow_left₀ al0.le (by linarith [mul_nonneg hz.1 s0]) _
          have h3 : 0 ≤ z * (l - s) := mul_nonneg hz.1 (by linarith)
          have e : al + z*l - (al + z*s) = z * (l - s) := by ring
          rw [e] at h1
          refine le_trans ?_ h1
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 k0.le) h3
          linarith)
      rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_sub
        (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)] at mono
      have we : w = ∫ z in (0:ℝ)..1, (al + z*l)^k := by rw [hw, hl]; rfl
      rw [← we] at mono
      rw [intervalIntegral.integral_mul_const]
      have := mul_le_mul_of_nonneg_right mono s0
      nlinarith
    rw [e1]
    have m := mul_le_mul_of_nonneg_left conv p10
    have third : p1 * k * al^(k-1) / 2 * (s * (ga - t)) ≤ (w - t^k) * (p1 * s) + Iv := by
      rw [byparts] at second
      rw [gat]
      nlinarith
    linarith
  have e : l^2 * (al^(k-1) * (al * k * κ / 6 - β * Q1) - (P - p1) * k * ga^(k-1))
        + p1 * k * al^(k-1) / 2 * (s * (ga - t))
      = al^(k-1) * (al * k * κ / 6 - β * Q1) * l^2
        + (p1 * k * al^(k-1) / 2 * (s * (ga - t)) - (P - p1) * k * ga^(k-1) * l^2) := by ring
  rw [e]
  linarith

end B88

/-! ## 4. The play: random cells with a public draw and a small private draw -/

namespace B88
open B73

variable {v : ℝ → ℝ} {k : ℕ}

/-- The logistic map of the line onto `(X0,X1)`. -/
noncomputable def sig (X0 X1 z : ℝ) : ℝ := X0 + (X1 - X0) * (Real.exp z / (1 + Real.exp z))
noncomputable def sigd (X0 X1 z : ℝ) : ℝ := (X1 - X0) * (Real.exp z / (1 + Real.exp z)^2)
noncomputable def Gl (X0 X1 t : ℝ) : ℝ := Real.log ((t - X0) / (X1 - t))

section grid
variable {X0 X1 : ℝ} (X01 : X0 < X1)
include X01

lemma sig_deriv (z : ℝ) : HasDerivAt (sig X0 X1) (sigd X0 X1 z) z := by
  have e := Real.exp_pos z
  have h := ((Real.hasDerivAt_exp z).div ((Real.hasDerivAt_exp z).const_add 1)
    (by linarith : (1:ℝ) + Real.exp z ≠ 0)).const_mul (X1 - X0)
  refine (h.const_add X0).congr_deriv ?_
  unfold sigd; congr 1; congr 1; ring

lemma sigd_pos (z : ℝ) : 0 < sigd X0 X1 z := by
  have e := Real.exp_pos z
  exact mul_pos (by linarith) (div_pos e (by positivity))

lemma sig_strict : StrictMono (sig X0 X1) :=
  strictMono_of_deriv_pos (fun z => by rw [(sig_deriv X01 z).deriv]; exact sigd_pos X01 z)

lemma sig_mem (z : ℝ) : sig X0 X1 z ∈ Ioo X0 X1 := by
  have e := Real.exp_pos z
  have q0 : 0 < Real.exp z / (1 + Real.exp z) := div_pos e (by linarith)
  have q1 : Real.exp z / (1 + Real.exp z) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  unfold sig
  exact ⟨by linarith [mul_pos (sub_pos.2 X01) q0],
    by linarith [mul_lt_of_lt_one_right (sub_pos.2 X01) q1]⟩

lemma sig_Gl {t : ℝ} (ht : t ∈ Ioo X0 X1) : sig X0 X1 (Gl X0 X1 t) = t := by
  have a : 0 < t - X0 := by linarith [ht.1]
  have b : 0 < X1 - t := by linarith [ht.2]
  unfold sig Gl
  rw [Real.exp_log (div_pos a b)]
  have : X1 - X0 ≠ 0 := by linarith
  have := b.ne'
  have e : 1 + (t - X0)/(X1 - t) = (X1 - X0)/(X1 - t) := by field_simp; ring
  rw [e]; field_simp; ring

/-- `sigd` changes by at most a factor `e^h` over a distance `h`. -/
lemma sigd_ratio {z u h : ℝ} (hu : |u - z| ≤ h) :
    sigd X0 X1 z * Real.exp (-h) ≤ sigd X0 X1 u ∧ sigd X0 X1 u ≤ sigd X0 X1 z * Real.exp h := by
  have key : ∀ a b : ℝ, a ≤ b → sigd X0 X1 b ≤ sigd X0 X1 a * Real.exp (b - a) ∧
      sigd X0 X1 a ≤ sigd X0 X1 b * Real.exp (b - a) := by
    intro a b ab
    have ea := Real.exp_pos a
    have eb := Real.exp_pos b
    have eab : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 ab
    have ex : Real.exp (b - a) = Real.exp b / Real.exp a := Real.exp_sub b a
    have L : 0 ≤ X1 - X0 := by linarith
    have s1 : (1 + Real.exp a)^2 ≤ (1 + Real.exp b)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have s2 : Real.exp a * (1 + Real.exp b) ≤ Real.exp b * (1 + Real.exp a) := by nlinarith
    have s3 : (Real.exp a)^2 * (1 + Real.exp b)^2 ≤ (Real.exp b)^2 * (1 + Real.exp a)^2 := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) s2 2
    unfold sigd
    rw [ex]
    constructor
    · have : Real.exp b / (1 + Real.exp b)^2
          ≤ Real.exp a / (1 + Real.exp a)^2 * (Real.exp b / Real.exp a) := by
        have e : Real.exp a / (1 + Real.exp a)^2 * (Real.exp b / Real.exp a)
            = Real.exp b / (1 + Real.exp a)^2 := by
          have := ea.ne'; field_simp
        rw [e]
        exact div_le_div_of_nonneg_left eb.le (by positivity) s1
      have := mul_le_mul_of_nonneg_left this L
      linarith
    · have : Real.exp a / (1 + Real.exp a)^2
          ≤ Real.exp b / (1 + Real.exp b)^2 * (Real.exp b / Real.exp a) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have := mul_le_mul_of_nonneg_left this L
      linarith
  have s0 := sigd_pos X01 z
  have su := sigd_pos X01 u
  have h0 : 0 ≤ h := (abs_nonneg _).trans hu
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have up : sigd X0 X1 u ≤ sigd X0 X1 z * Real.exp h ∧ sigd X0 X1 z ≤ sigd X0 X1 u * Real.exp h := by
    rcases le_total z u with c | c
    · obtain ⟨a, b⟩ := key z u c
      have m : Real.exp (u - z) ≤ Real.exp h := Real.exp_le_exp.2 h2
      exact ⟨a.trans (mul_le_mul_of_nonneg_left m s0.le),
        b.trans (mul_le_mul_of_nonneg_left m su.le)⟩
    · obtain ⟨a, b⟩ := key u z c
      have m : Real.exp (z - u) ≤ Real.exp h := Real.exp_le_exp.2 (by linarith)
      exact ⟨b.trans (mul_le_mul_of_nonneg_left m s0.le),
        a.trans (mul_le_mul_of_nonneg_left m su.le)⟩
  refine ⟨?_, up.1⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos h)]
  exact up.2

lemma sig_incr {z h a b : ℝ} (ha : z - h ≤ a) (ab : a ≤ b) (hb : b ≤ z + h) :
    sigd X0 X1 z * Real.exp (-h) * (b - a) ≤ sig X0 X1 b - sig X0 X1 a ∧
    sig X0 X1 b - sig X0 X1 a ≤ sigd X0 X1 z * Real.exp h * (b - a) := by
  have d : ∀ x, HasDerivAt (sig X0 X1) (sigd X0 X1 x) x := sig_deriv X01
  have c : ContinuousOn (sig X0 X1) (Icc a b) := fun x _ => (d x).continuousAt.continuousWithinAt
  have df : DifferentiableOn ℝ (sig X0 X1) (interior (Icc a b)) :=
    fun x _ => (d x).differentiableAt.differentiableWithinAt
  have mem : ∀ x ∈ interior (Icc a b), |x - z| ≤ h := by
    intro x hx
    rw [interior_Icc] at hx
    exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  constructor
  · exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv c df
      (fun x hx => by rw [(d x).deriv]; exact (sigd_ratio X01 (mem x hx)).1)
      a (left_mem_Icc.2 ab) b (right_mem_Icc.2 ab) ab
  · exact (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le c df
      (fun x hx => by rw [(d x).deriv]; exact (sigd_ratio X01 (mem x hx)).2)
      a (left_mem_Icc.2 ab) b (right_mem_Icc.2 ab) ab

end grid

/-- Lower end of the cell of type `t` (the type itself outside the window). -/
noncomputable def lo (X0 X1 hh θ t : ℝ) : ℝ :=
  if t ∈ Ioo X0 X1 then sig X0 X1 (((⌊Gl X0 X1 t / hh - θ⌋ : ℝ) + θ) * hh) else t
/-- Upper end of the cell. -/
noncomputable def hi (X0 X1 hh θ t : ℝ) : ℝ :=
  if t ∈ Ioo X0 X1 then sig X0 X1 (((⌊Gl X0 X1 t / hh - θ⌋ : ℝ) + 1 + θ) * hh) else t
/-- The public draw of the cell. -/
noncomputable def up (k : ℕ) (X0 X1 hh θ w t : ℝ) : ℝ :=
  U k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) w
/-- Public draw plus the small private draw `V`. -/
noncomputable def bidv (k : ℕ) (X0 X1 hh θ w t V : ℝ) : ℝ :=
  up k X0 X1 hh θ w t
    + (hi X0 X1 hh θ t - lo X0 X1 hh θ t)^2 * (hi X0 X1 hh θ t - up k X0 X1 hh θ w t) * V

structure Win (X0 X1 hh : ℝ) : Prop where
  X0pos : 0 < X0
  X01 : X0 < X1
  X1lt : X1 < 1
  hpos : 0 < hh

variable {X0 X1 hh : ℝ}

lemma lo_hi_in (w : Win X0 X1 hh) {θ t : ℝ} (ht : t ∈ Ioo X0 X1) :
    X0 < lo X0 X1 hh θ t ∧ lo X0 X1 hh θ t ≤ t ∧ t < hi X0 X1 hh θ t ∧ hi X0 X1 hh θ t < X1 ∧
      lo X0 X1 hh θ t < hi X0 X1 hh θ t := by
  have m := sig_strict w.X01
  set n := ⌊Gl X0 X1 t / hh - θ⌋ with hn
  have f1 : (n:ℝ) ≤ Gl X0 X1 t / hh - θ := Int.floor_le _
  have f2 : Gl X0 X1 t / hh - θ < n + 1 := Int.lt_floor_add_one _
  have e : Gl X0 X1 t / hh * hh = Gl X0 X1 t := div_mul_cancel₀ _ w.hpos.ne'
  have g1 : ((n:ℝ) + θ) * hh ≤ Gl X0 X1 t := by
    have := mul_le_mul_of_nonneg_right (show (n:ℝ) + θ ≤ Gl X0 X1 t / hh by linarith) w.hpos.le
    rwa [e] at this
  have g2 : Gl X0 X1 t < ((n:ℝ) + 1 + θ) * hh := by
    have := mul_lt_mul_of_pos_right (show Gl X0 X1 t / hh < (n:ℝ) + 1 + θ by linarith) w.hpos
    rwa [e] at this
  have le1 : lo X0 X1 hh θ t ≤ t := by
    rw [lo, if_pos ht, ← hn]
    exact (m.monotone g1).trans_eq (sig_Gl w.X01 ht)
  have lt2 : t < hi X0 X1 hh θ t := by
    rw [hi, if_pos ht, ← hn]
    exact (sig_Gl w.X01 ht).symm.trans_lt (m g2)
  refine ⟨?_, le1, lt2, ?_, le1.trans_lt lt2⟩
  · rw [lo, if_pos ht]; exact (sig_mem w.X01 _).1
  · rw [hi, if_pos ht]; exact (sig_mem w.X01 _).2

lemma lo_hi_out {θ t : ℝ} (ht : t ∉ Ioo X0 X1) :
    lo X0 X1 hh θ t = t ∧ hi X0 X1 hh θ t = t := by
  unfold lo hi
  exact ⟨if_neg ht, if_neg ht⟩

lemma lo_hi_01 (w : Win X0 X1 hh) {θ t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < lo X0 X1 hh θ t ∧ lo X0 X1 hh θ t ≤ hi X0 X1 hh θ t ∧ hi X0 X1 hh θ t < 1 := by
  by_cases c : t ∈ Ioo X0 X1
  · obtain ⟨a, _, _, d, e⟩ := lo_hi_in w (θ := θ) c
    exact ⟨w.X0pos.trans a, e.le, d.trans w.X1lt⟩
  · obtain ⟨a, b⟩ := lo_hi_out (hh := hh) (θ := θ) c
    rw [a, b]; exact ⟨ht.1, le_rfl, ht.2⟩

/-- Types in one cell have the same cell. -/
lemma same_cell (w : Win X0 X1 hh) {θ t s : ℝ} (ht : t ∈ Ioo X0 X1)
    (h1 : lo X0 X1 hh θ t ≤ s) (h2 : s < hi X0 X1 hh θ t) :
    s ∈ Ioo X0 X1 ∧ lo X0 X1 hh θ s = lo X0 X1 hh θ t ∧ hi X0 X1 hh θ s = hi X0 X1 hh θ t := by
  obtain ⟨a, _, _, d, _⟩ := lo_hi_in w (θ := θ) ht
  have sI : s ∈ Ioo X0 X1 := ⟨a.trans_le h1, h2.trans d⟩
  have m := sig_strict w.X01
  rw [lo, if_pos ht, ← sig_Gl w.X01 sI, m.le_iff_le] at h1
  rw [hi, if_pos ht, ← sig_Gl w.X01 sI, m.lt_iff_lt] at h2
  have e : ⌊Gl X0 X1 s / hh - θ⌋ = ⌊Gl X0 X1 t / hh - θ⌋ := by
    rw [Int.floor_eq_iff]
    have q : Gl X0 X1 s / hh * hh = Gl X0 X1 s := div_mul_cancel₀ _ w.hpos.ne'
    constructor
    · have : (⌊Gl X0 X1 t / hh - θ⌋:ℝ) + θ ≤ Gl X0 X1 s / hh := by
        rw [le_div_iff₀ w.hpos]; exact h1
      linarith
    · have : Gl X0 X1 s / hh < (⌊Gl X0 X1 t / hh - θ⌋:ℝ) + 1 + θ := by
        rw [div_lt_iff₀ w.hpos]; exact h2
      linarith
  refine ⟨sI, ?_, ?_⟩
  · rw [lo, lo, if_pos sI, if_pos ht, e]
  · rw [hi, hi, if_pos sI, if_pos ht, e]

lemma bidv_props (w : Win X0 X1 hh) (hk : 1 ≤ k) {θ ω t V : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (ω0 : ω ∈ Ioo (0:ℝ) 1) (V0 : V ∈ Ioo (0:ℝ) 1) :
    lo X0 X1 hh θ t ≤ up k X0 X1 hh θ ω t ∧ up k X0 X1 hh θ ω t ≤ bidv k X0 X1 hh θ ω t V ∧
    bidv k X0 X1 hh θ ω t V ≤ hi X0 X1 hh θ t ∧
    (lo X0 X1 hh θ t < hi X0 X1 hh θ t → lo X0 X1 hh θ t < up k X0 X1 hh θ ω t ∧
      up k X0 X1 hh θ ω t < hi X0 X1 hh θ t ∧ bidv k X0 X1 hh θ ω t V < hi X0 X1 hh θ t) ∧
    bidv k X0 X1 hh θ ω t V ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨l0, lh, h1⟩ := lo_hi_01 w (θ := θ) ht
  unfold bidv up
  set a := lo X0 X1 hh θ t with ha
  set b := hi X0 X1 hh θ t with hb
  have um := U_mem hk l0.le lh ω0.1.le ω0.2.le
  set u := U k a b ω
  have d1 : (b - a)^2 < 1 := by
    have : b - a < 1 := by linarith
    exact pow_lt_one₀ (by linarith) this two_ne_zero
  have pos : 0 ≤ (b-a)^2 * (b - u) * V :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [um.2])) V0.1.le
  have less : (b-a)^2 * V < 1 := by
    have := mul_le_of_le_one_right (sq_nonneg (b-a)) V0.2.le
    linarith
  have upb : (b-a)^2 * (b - u) * V ≤ b - u := by
    have e : (b-a)^2 * (b - u) * V = ((b-a)^2 * V) * (b-u) := by ring
    rw [e]
    exact mul_le_of_le_one_left (by linarith [um.2]) less.le
  refine ⟨um.1, by linarith, by linarith, fun c => ?_, by linarith [um.1], by linarith⟩
  have uo := U_mem_open hk l0.le c ω0.1 ω0.2
  refine ⟨uo.1, uo.2, ?_⟩
  have e : (b-a)^2 * (b - u) * V = ((b-a)^2 * V) * (b-u) := by ring
  have : ((b-a)^2 * V) * (b-u) < 1 * (b-u) := mul_lt_mul_of_pos_right less (by linarith [uo.2])
  rw [e]; linarith

/-- Who bids more: `s` with draw `V'` bids less than `t` with draw `V` iff `P`, and otherwise
strictly more.  So there are no ties. -/
lemma order (w : Win X0 X1 hh) (hk : 1 ≤ k) {θ ω t V s V' : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) (ω0 : ω ∈ Ioo (0:ℝ) 1) (V0 : V ∈ Ioo (0:ℝ) 1) (V0' : V' ∈ Ioo (0:ℝ) 1)
    (st : s ≠ t) (VV : V' ≠ V) :
    ((s < lo X0 X1 hh θ t ∨ (lo X0 X1 hh θ t ≤ s ∧ s < hi X0 X1 hh θ t ∧ V' < V)) →
        bidv k X0 X1 hh θ ω s V' < bidv k X0 X1 hh θ ω t V) ∧
    (¬(s < lo X0 X1 hh θ t ∨ (lo X0 X1 hh θ t ≤ s ∧ s < hi X0 X1 hh θ t ∧ V' < V)) →
        bidv k X0 X1 hh θ ω t V < bidv k X0 X1 hh θ ω s V') := by
  obtain ⟨t1, t2, t3, t4, _⟩ := bidv_props (θ := θ) w hk ht ω0 V0
  obtain ⟨s1, s2, s3, s4, _⟩ := bidv_props (θ := θ) w hk hs ω0 V0'
  -- types below the cell of `t`
  have below : s < lo X0 X1 hh θ t → bidv k X0 X1 hh θ ω s V' < lo X0 X1 hh θ t := by
    intro c
    by_cases cs : s ∈ Ioo X0 X1
    · have his : hi X0 X1 hh θ s ≤ lo X0 X1 hh θ t := by
        by_contra hc
        push Not at hc
        obtain ⟨_, _, _, _, ls⟩ := lo_hi_in w (θ := θ) cs
        by_cases ct : t ∈ Ioo X0 X1
        · obtain ⟨_, _, _, _, lt'⟩ := lo_hi_in w (θ := θ) ct
          obtain ⟨_, ls_le, _, _, _⟩ := lo_hi_in w (θ := θ) cs
          -- `lo t` lies in the cell of `s`
          have := same_cell w cs (s := lo X0 X1 hh θ t) (ls_le.trans c.le) hc
          have h2 := same_cell w ct (s := lo X0 X1 hh θ t) le_rfl lt'
          have e : lo X0 X1 hh θ s = lo X0 X1 hh θ t := this.2.1.symm.trans h2.2.1
          linarith
        · obtain ⟨a, b⟩ := lo_hi_out (hh := hh) (θ := θ) ct
          rw [a] at c hc
          exact ct ⟨cs.1.trans c, hc.trans (lo_hi_in w (θ := θ) cs).2.2.2.1⟩
      exact (s4 (lo_hi_in w (θ := θ) cs).2.2.2.2).2.2.trans_le his
    · obtain ⟨a, b⟩ := lo_hi_out (hh := hh) (θ := θ) cs
      rw [b] at s3
      exact s3.trans_lt c
  -- types above
  have above : hi X0 X1 hh θ t ≤ s → hi X0 X1 hh θ t < bidv k X0 X1 hh θ ω s V' := by
    intro c
    by_cases cs : s ∈ Ioo X0 X1
    · obtain ⟨_, ls_le, _, _, ls⟩ := lo_hi_in w (θ := θ) cs
      have los : hi X0 X1 hh θ t ≤ lo X0 X1 hh θ s := by
        by_contra hc
        push Not at hc
        by_cases ct : t ∈ Ioo X0 X1
        · obtain ⟨_, lt_le, t_lt, _, _⟩ := lo_hi_in w (θ := θ) ct
          have mono : lo X0 X1 hh θ t ≤ lo X0 X1 hh θ s := by
            by_contra hc2
            push Not at hc2
            have h1 := same_cell w cs (s := lo X0 X1 hh θ t) hc2.le
              (lt_of_le_of_lt (lt_le.trans (t_lt.le.trans c)) (lo_hi_in w (θ := θ) cs).2.2.1)
            have h2 := same_cell w ct (s := lo X0 X1 hh θ t) le_rfl
              (lo_hi_in w (θ := θ) ct).2.2.2.2
            have e : lo X0 X1 hh θ s = lo X0 X1 hh θ t := h1.2.1.symm.trans h2.2.1
            linarith
          have h1 := same_cell w ct (s := lo X0 X1 hh θ s) mono hc
          have h2 := same_cell w cs (s := lo X0 X1 hh θ s) le_rfl ls
          have e : hi X0 X1 hh θ s = hi X0 X1 hh θ t := h2.2.2.symm.trans h1.2.2
          linarith [(lo_hi_in w (θ := θ) cs).2.2.1]
        · obtain ⟨a, b⟩ := lo_hi_out (hh := hh) (θ := θ) ct
          rw [b] at c hc
          exact ct ⟨(lo_hi_in w (θ := θ) cs).1.trans hc, c.trans_lt cs.2⟩
      exact los.trans_lt ((s4 ls).1.trans_le s2)
    · obtain ⟨a, b⟩ := lo_hi_out (hh := hh) (θ := θ) cs
      rw [a] at s1
      rcases eq_or_lt_of_le c with e | e
      · exfalso
        by_cases ct : t ∈ Ioo X0 X1
        · obtain ⟨x0, x1, x2, x3, _⟩ := lo_hi_in w (θ := θ) ct
          exact cs ⟨e ▸ ct.1.trans x2, e ▸ x3⟩
        · obtain ⟨_, b'⟩ := lo_hi_out (hh := hh) (θ := θ) ct
          rw [b'] at e; exact st e.symm
      · exact e.trans_le (s1.trans s2)
  constructor
  · rintro (c | ⟨c1, c2, c3⟩)
    · exact (below c).trans_le (t1.trans t2)
    · have ct : t ∈ Ioo X0 X1 := by
        by_contra ct
        obtain ⟨a, b⟩ := lo_hi_out (hh := hh) (θ := θ) ct
        rw [a] at c1; rw [b] at c2; linarith
      obtain ⟨_, _, _, _, lt'⟩ := lo_hi_in w (θ := θ) ct
      obtain ⟨_, el, eh⟩ := same_cell w ct c1 c2
      have eu : up k X0 X1 hh θ ω s = up k X0 X1 hh θ ω t := by rw [up, up, el, eh]
      have pos : 0 < (hi X0 X1 hh θ t - lo X0 X1 hh θ t)^2
          * (hi X0 X1 hh θ t - up k X0 X1 hh θ ω t) :=
        mul_pos (pow_pos (sub_pos.2 lt') 2) (sub_pos.2 (t4 lt').2.1)
      unfold bidv
      rw [el, eh, eu]
      linarith [mul_lt_mul_of_pos_left c3 pos]
  · intro c
    push Not at c
    obtain ⟨c1, c2⟩ := c
    by_cases ch : s < hi X0 X1 hh θ t
    swap
    · exact t3.trans_lt (above (not_lt.1 ch))
    have c3 := c2 c1 ch
    have VlV : V < V' := lt_of_le_of_ne c3 (Ne.symm VV)
    have ct : t ∈ Ioo X0 X1 := by
      by_contra ct
      obtain ⟨a, b⟩ := lo_hi_out (hh := hh) (θ := θ) ct
      rw [a] at c1; rw [b] at ch; linarith
    obtain ⟨_, _, _, _, lt'⟩ := lo_hi_in w (θ := θ) ct
    obtain ⟨_, el, eh⟩ := same_cell w ct c1 ch
    have eu : up k X0 X1 hh θ ω s = up k X0 X1 hh θ ω t := by rw [up, up, el, eh]
    have pos : 0 < (hi X0 X1 hh θ t - lo X0 X1 hh θ t)^2
        * (hi X0 X1 hh θ t - up k X0 X1 hh θ ω t) :=
      mul_pos (pow_pos (sub_pos.2 lt') 2) (sub_pos.2 (t4 lt').2.1)
    unfold bidv
    rw [el, eh, eu]
    linarith [mul_lt_mul_of_pos_left VlV pos]

end B88

/-! ## 5. Win probability, payment, rivals' bids -/

namespace B88
open B73

variable {v : ℝ → ℝ} {k : ℕ} {X0 X1 hh : ℝ}

/-- The common signal: the offset of the grid and the public draw. -/
noncomputable abbrev σ2 : Measure (ℝ × ℝ) := (τ.prod τ : Measure (ℝ × ℝ))

/-- The bid: `β` of the perturbed pooled type. -/
noncomputable def bid (v : ℝ → ℝ) (k : ℕ) (X0 X1 hh : ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  bb v k (bidv k X0 X1 hh y.1.1 y.1.2 y.2.1 y.2.2)

lemma Gl_m : Measurable (Gl X0 X1) :=
  Real.measurable_log.comp ((measurable_id.sub_const _).div (measurable_id.const_sub _))

lemma sig_m : Measurable (sig X0 X1) :=
  (measurable_const.add (measurable_const.mul
    (Real.measurable_exp.div (measurable_const.add Real.measurable_exp))))

lemma lohi_m : Measurable (fun p : ℝ × ℝ => lo X0 X1 hh p.1 p.2) ∧
    Measurable (fun p : ℝ × ℝ => hi X0 X1 hh p.1 p.2) := by
  have s : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo X0 X1} := measurable_snd measurableSet_Ioo
  have n : Measurable (fun p : ℝ × ℝ => (⌊Gl X0 X1 p.2 / hh - p.1⌋ : ℝ)) :=
    (measurable_of_countable (fun z : ℤ => (z:ℝ))).comp
      (((Gl_m.comp measurable_snd).div_const _).sub measurable_fst).floor
  constructor
  · exact Measurable.ite s (sig_m.comp ((n.add measurable_fst).mul_const _)) measurable_snd
  · exact Measurable.ite s (sig_m.comp (((n.add_const _).add measurable_fst).mul_const _))
      measurable_snd

/-- Measurability of the draws along any measurable choice of the arguments. -/
lemma bidv_m {α : Type*} [MeasurableSpace α] {θ w t V : α → ℝ} (mθ : Measurable θ)
    (mw : Measurable w) (mt : Measurable t) (mV : Measurable V) :
    Measurable (fun a => lo X0 X1 hh (θ a) (t a)) ∧
    Measurable (fun a => hi X0 X1 hh (θ a) (t a)) ∧
    Measurable (fun a => up k X0 X1 hh (θ a) (w a) (t a)) ∧
    Measurable (fun a => bidv k X0 X1 hh (θ a) (w a) (t a) (V a)) := by
  have l : Measurable (fun a => lo X0 X1 hh (θ a) (t a)) := lohi_m.1.comp (mθ.prodMk mt)
  have h : Measurable (fun a => hi X0 X1 hh (θ a) (t a)) := lohi_m.2.comp (mθ.prodMk mt)
  have u : Measurable (fun a => up k X0 X1 hh (θ a) (w a) (t a)) := by
    unfold up U
    exact ((l.pow_const _).add (mw.mul ((h.pow_const _).sub (l.pow_const _)))).pow_const _
  exact ⟨l, h, u, u.add ((((h.sub l).pow_const 2).mul (h.sub u)).mul mV)⟩

lemma bid_m (hv : Law v) (hk : 1 ≤ k) : Measurable (bid v k X0 X1 hh) := by
  have m1 : Measurable (fun y : (ℝ × ℝ) × (ℝ × ℝ) => y.1.1) := measurable_fst.comp measurable_fst
  have m2 : Measurable (fun y : (ℝ × ℝ) × (ℝ × ℝ) => y.1.2) := measurable_snd.comp measurable_fst
  have m3 : Measurable (fun y : (ℝ × ℝ) × (ℝ × ℝ) => y.2.1) := measurable_fst.comp measurable_snd
  have m4 : Measurable (fun y : (ℝ × ℝ) × (ℝ × ℝ) => y.2.2) := measurable_snd.comp measurable_snd
  exact (bb_m hv hk).comp (bidv_m m1 m2 m3 m4).2.2.2

lemma σ2_mem : ∀ᵐ s ∂σ2, s.1 ∈ Ioo (0:ℝ) 1 ∧ s.2 ∈ Ioo (0:ℝ) 1 := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := τ)).ae τ_ae_mem
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := τ) (ν := τ)).ae τ_ae_mem
  exact h1.and h2

lemma τ_ne (a : ℝ) : ∀ᵐ x ∂τ, x ≠ a := by
  unfold τ; exact ae_restrict_of_ae (Measure.ae_ne volume _)

lemma τ_singleton (a : ℝ) : τ {a} = 0 := by
  unfold τ
  rw [Measure.restrict_apply (measurableSet_singleton a)]
  exact measure_mono_null inter_subset_left (measure_singleton a)

lemma ν2_ne2 (a : ℝ) : ∀ᵐ y ∂(ν τ), y.2 ≠ a :=
  (Measure.quasiMeasurePreserving_snd (μ := τ) (ν := τ)).ae (τ_ne a)
lemma ν2_mem : ∀ᵐ y ∂(ν τ), y.1 ∈ Ioo (0:ℝ) 1 ∧ y.2 ∈ Ioo (0:ℝ) 1 := σ2_mem

/-- One coordinate singled out, with a "rectangle" depending on the whole of it. -/
lemma split2 (m : Fin (k+1)) (φ : ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ)
    (A : ℝ × ℝ → Set (ℝ × ℝ))
    (hA : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | q.2 ∈ A q.1}) :
    ∫⁻ x, {x : Fin (k+1) → ℝ × ℝ | ∀ j, j ≠ m → x j ∈ A (x m)}.indicator
        (fun x => φ (x m)) x ∂(π τ k)
      = ∫⁻ y, φ y * (ν τ (A y))^k ∂(ν τ) := by
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν τ) m
  set E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ × ℝ) m
  set g : (ℝ × ℝ) × (Fin k → ℝ × ℝ) → ℝ≥0∞ := fun p =>
    {p : (ℝ × ℝ) × (Fin k → ℝ × ℝ) | ∀ j', p.2 j' ∈ A p.1}.indicator (fun p => φ p.1) p with hg
  have ms : MeasurableSet {p : (ℝ × ℝ) × (Fin k → ℝ × ℝ) | ∀ j', p.2 j' ∈ A p.1} := by
    simp only [setOf_forall]
    refine MeasurableSet.iInter (fun j' => ?_)
    have h : Measurable (fun p : (ℝ × ℝ) × (Fin k → ℝ × ℝ) => (p.1, p.2 j')) :=
      measurable_fst.prodMk ((measurable_pi_apply j').comp measurable_snd)
    exact h hA
  have gm : Measurable g := (hφ.comp measurable_fst).indicator ms
  have e1 : ∀ x : Fin (k+1) → ℝ × ℝ, {x : Fin (k+1) → ℝ × ℝ | ∀ j, j ≠ m → x j ∈ A (x m)}.indicator
      (fun x => φ (x m)) x = g (E x) := by
    intro x
    have e2 : E x = (x m, fun j' => x (m.succAbove j')) := rfl
    have iff : (∀ j, j ≠ m → x j ∈ A (x m)) ↔ ∀ j', x (m.succAbove j') ∈ A (x m) := by
      constructor
      · intro h j'; exact h _ (m.succAbove_ne j')
      · intro h j hj
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        exact h j'
    rw [e2]
    simp only [hg]
    classical
    rw [Set.indicator_apply, Set.indicator_apply]
    exact if_congr iff rfl rfl
  simp only [e1]
  rw [π, mp.lintegral_comp gm, lintegral_prod _ gm.aemeasurable]
  refine lintegral_congr (fun y => ?_)
  have e3 : (fun z : Fin k → ℝ × ℝ => g (y, z))
      = (univ.pi (fun _ : Fin k => A y)).indicator (fun _ => φ y) := by
    funext z
    by_cases h : ∀ j', z j' ∈ A y
    · rw [indicator_of_mem (show z ∈ univ.pi (fun _ : Fin k => A y) from fun j' _ => h j')]
      exact indicator_of_mem (show (y, z) ∈ {p : (ℝ × ℝ) × (Fin k → ℝ × ℝ) |
        ∀ j', p.2 j' ∈ A p.1} from h) _
    · rw [indicator_of_notMem (show z ∉ univ.pi (fun _ : Fin k => A y) from
        fun h' => h (fun j' => h' j' trivial))]
      exact indicator_of_notMem (show (y, z) ∉ {p : (ℝ × ℝ) × (Fin k → ℝ × ℝ) |
        ∀ j', p.2 j' ∈ A p.1} from h) _
  have ms' : MeasurableSet (univ.pi (fun _ : Fin k => A y)) :=
    MeasurableSet.univ_pi (fun _ => measurable_prodMk_left (x := y) hA)
  rw [e3, lintegral_indicator_const ms', Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The set of rivals' (type, draw) pairs that `t` with draw `V` beats. -/
def beat (X0 X1 hh θ t V : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 < lo X0 X1 hh θ t ∨ (lo X0 X1 hh θ t ≤ z.1 ∧ z.1 < hi X0 X1 hh θ t ∧ z.2 < V)}

lemma ν_box {a b V : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (b1 : b ≤ 1) (V0 : 0 ≤ V) (V1 : V ≤ 1) :
    ν τ {z : ℝ × ℝ | z.1 < a ∨ (a ≤ z.1 ∧ z.1 < b ∧ z.2 < V)} = ENNReal.ofReal (a + V*(b-a)) := by
  have e : {z : ℝ × ℝ | z.1 < a ∨ (a ≤ z.1 ∧ z.1 < b ∧ z.2 < V)}
      = (Iio a ×ˢ univ) ∪ (Ico a b ×ˢ Iio V) := by
    ext z; simp [and_assoc]
  have d : Disjoint (Iio a ×ˢ (univ : Set ℝ)) (Ico a b ×ˢ Iio V) := by
    rw [Set.disjoint_left]
    rintro z ⟨h1, _⟩ ⟨h2, _⟩
    exact absurd h2.1 (not_le.2 h1)
  have t1 : τ (Iio a) = ENNReal.ofReal a := by
    have := B81N.ν_lt (R := Unit) (Measure.dirac ()) (r := a) (ab.trans b1)
    have e2 : {z : ℝ × Unit | z.1 < a} = Iio a ×ˢ univ := by ext z; simp
    rwa [e2, ν, Measure.prod_prod, measure_univ, mul_one] at this
  have t2 : τ (Iio V) = ENNReal.ofReal V := by
    have := B81N.ν_lt (R := Unit) (Measure.dirac ()) (r := V) V1
    have e2 : {z : ℝ × Unit | z.1 < V} = Iio V ×ˢ univ := by ext z; simp
    rwa [e2, ν, Measure.prod_prod, measure_univ, mul_one] at this
  have t3 : τ (Ico a b) = ENNReal.ofReal (b - a) := by
    unfold τ
    rw [Measure.restrict_apply measurableSet_Ico]
    refine le_antisymm ((measure_mono inter_subset_left).trans_eq Real.volume_Ico) ?_
    refine le_trans (le_of_eq Real.volume_Ioo.symm) (measure_mono (fun x hx => ?_))
    exact ⟨⟨hx.1.le, hx.2⟩, lt_of_le_of_lt a0 hx.1, lt_of_lt_of_le hx.2 b1⟩
  rw [e, ν, measure_union d (measurableSet_Ico.prod measurableSet_Iio), Measure.prod_prod,
    Measure.prod_prod, measure_univ, mul_one, t1, t2, t3,
    ← ENNReal.ofReal_mul (sub_nonneg.2 ab), ← ENNReal.ofReal_add a0 (mul_nonneg
      (sub_nonneg.2 ab) V0), mul_comm V]

lemma lint_wsh {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) :
    ∫⁻ V, ENNReal.ofReal ((a + V*(b-a))^k) ∂τ = ENNReal.ofReal (wsh k a b) := by
  have c : Continuous (fun V : ℝ => (a + V*(b-a))^k) := by fun_prop
  unfold wsh
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  unfold τ
  refine (ofReal_integral_eq_lintegral_ofReal
    (c.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with V hV
  exact pow_nonneg (add_nonneg a0 (mul_nonneg hV.1.le (sub_nonneg.2 ab))) _

lemma lint_snd (f : ℝ → ℝ≥0∞) (hf : Measurable f) : ∫⁻ y, f y.2 ∂(ν τ) = ∫⁻ V, f V ∂τ := by
  have hf2 : AEMeasurable (fun y : ℝ × ℝ => f y.2) (τ.prod τ) :=
    (hf.comp measurable_snd).aemeasurable
  rw [ν, lintegral_prod _ hf2]
  simp only [lintegral_const, measure_univ, mul_one]

lemma beat_m : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | q.2 ∈ beat X0 X1 hh θ t q.1.2} := by
  have z1 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1) := measurable_fst.comp measurable_snd
  have z2 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.2) := measurable_snd.comp measurable_snd
  have y2 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2) := measurable_snd.comp measurable_fst
  exact (measurableSet_lt z1 measurable_const).union
    ((measurableSet_le measurable_const z1).inter
      ((measurableSet_lt z1 measurable_const).inter (measurableSet_lt z2 y2)))

/-- Draws differ: the private draw of a rival is a.s. not the one of bidder `i`, and no type is
the given `t`. -/
lemma draws_ae (i : Fin (k+1)) (t : ℝ) : ∀ᵐ x ∂(π τ k),
    (∀ j, (x j).1 ∈ Ioo (0:ℝ) 1 ∧ (x j).2 ∈ Ioo (0:ℝ) 1) ∧ (∀ j, (x j).1 ≠ t) ∧
    (∀ j, j ≠ i → (x j).2 ≠ (x i).2) := by
  have h1 : ∀ᵐ x ∂(π τ k), ∀ j, ((x j).1 ∈ Ioo (0:ℝ) 1 ∧ (x j).2 ∈ Ioo (0:ℝ) 1) ∧ (x j).1 ≠ t := by
    rw [ae_all_iff]; intro j
    have a : ∀ᵐ y ∂(ν τ), (y.1 ∈ Ioo (0:ℝ) 1 ∧ y.2 ∈ Ioo (0:ℝ) 1) ∧ y.1 ≠ t :=
      ν2_mem.and ((Measure.quasiMeasurePreserving_fst (μ := τ) (ν := τ)).ae (τ_ne t))
    exact (measurePreserving_eval (fun _ : Fin (k+1) => ν τ) j).quasiMeasurePreserving.ae a
  have h2 : ∀ᵐ x ∂(π τ k), ∀ j, j ≠ i → (x j).2 ≠ (x i).2 := by
    set A : ℝ × ℝ → Set (ℝ × ℝ) := fun y => {z | z.2 ≠ y.2} with hAd
    have hA : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | q.2 ∈ A q.1} :=
      (measurableSet_eq_fun (measurable_snd.comp measurable_snd)
        (measurable_snd.comp measurable_fst)).compl
    have h := split2 (k := k) i (fun _ => 1) measurable_const A hA
    have one : ∀ y : ℝ × ℝ, ν τ (A y) = 1 := by
      intro y
      refine (prob_compl_eq_one_iff (measurableSet_eq_fun measurable_snd measurable_const)).2 ?_
      have : {z : ℝ × ℝ | z.2 = y.2} = univ ×ˢ {y.2} := by ext z; simp
      rw [this, ν, Measure.prod_prod, τ_singleton, mul_zero]
    simp only [one, one_pow, mul_one] at h
    rw [lintegral_one, measure_univ] at h
    set E := {x : Fin (k+1) → ℝ × ℝ | ∀ j, j ≠ i → x j ∈ A (x i)} with hE
    have mE : MeasurableSet E := by
      simp only [hE, setOf_forall]
      refine MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => ?_))
      have h : Measurable (fun x : Fin (k+1) → ℝ × ℝ => (x i, x j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact h hA
    rw [show (E.indicator fun _ => (1:ℝ≥0∞)) = E.indicator 1 from rfl,
      lintegral_indicator_one mE] at h
    exact (mem_ae_iff_prob_eq_one mE).2 h
  filter_upwards [h1, h2] with x a b
  exact ⟨fun j => (a j).1, fun j => (a j).2, b⟩

section play
variable (hv : Law v) (hk : 1 ≤ k) (w : Win X0 X1 hh) (G : Play k (ℝ × ℝ) ℝ)
  (hB : ∀ i y, G.B i y = bid v k X0 X1 hh (y.1, y.2))
include hv hk w hB

/-- For any tie rule: bidder `i` wins exactly when it beats every rival (there are no ties). -/
lemma q_eq (i : Fin (k+1)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {s : ℝ × ℝ}
    (s1 : s.1 ∈ Ioo (0:ℝ) 1) (s2 : s.2 ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ x ∂(π τ k), (x i).2 ∈ Ioo (0:ℝ) 1 ∧ G.q i (upd i t (s, x))
      = {x : Fin (k+1) → ℝ × ℝ | ∀ j, j ≠ i → x j ∈ beat X0 X1 hh s.1 t (x i).2}.indicator
          (fun _ => (1:ℝ)) x := by
  classical
  filter_upwards [draws_ae i t] with x ⟨mem, nt, nV⟩
  refine ⟨(mem i).2, ?_⟩
  set ω := upd i t (s, x) with hω
  have ei : ω.2 i = (t, (x i).2) := by simp [hω, upd]
  have ej : ∀ j, j ≠ i → ω.2 j = x j := fun j hj => by simp [hω, upd, Function.update_of_ne hj]
  have es : ω.1 = s := rfl
  have bi : G.B i (ω.1, ω.2 i) = bb v k (bidv k X0 X1 hh s.1 s.2 t (x i).2) := by
    rw [hB, ei, es]; rfl
  have bj : ∀ j, j ≠ i → G.B j (ω.1, ω.2 j)
      = bb v k (bidv k X0 X1 hh s.1 s.2 (x j).1 (x j).2) := fun j hj => by
    rw [hB, ej j hj, es]; rfl
  have mt := (bidv_props (θ := s.1) w hk ht s2 (mem i).2).2.2.2.2
  have mj : ∀ j, bidv k X0 X1 hh s.1 s.2 (x j).1 (x j).2 ∈ Ioo (0:ℝ) 1 := fun j =>
    (bidv_props (θ := s.1) w hk (mem j).1 s2 (mem j).2).2.2.2.2
  have mono : ∀ a b : ℝ, a ∈ Ioo (0:ℝ) 1 → b ∈ Ioo (0:ℝ) 1 → a < b → bb v k a < bb v k b := by
    intro a b ha hb ab
    rw [bb_eq ha, bb_eq hb]; exact hv.beta_strict hk ha hb ab
  have ord : ∀ j, j ≠ i →
      (x j ∈ beat X0 X1 hh s.1 t (x i).2 → G.B j (ω.1, ω.2 j) < G.B i (ω.1, ω.2 i)) ∧
      (x j ∉ beat X0 X1 hh s.1 t (x i).2 → G.B i (ω.1, ω.2 i) < G.B j (ω.1, ω.2 j)) := by
    intro j hj
    have o := order (θ := s.1) w hk ht (mem j).1 s2 (mem i).2 (mem j).2 (nt j) (nV j hj)
    rw [bi, bj j hj]
    exact ⟨fun c => mono _ _ (mj j) mt (o.1 c), fun c => mono _ _ mt (mj j) (o.2 c)⟩
  by_cases c : ∀ j, j ≠ i → x j ∈ beat X0 X1 hh s.1 t (x i).2
  · rw [indicator_of_mem (show x ∈ {x : Fin (k+1) → ℝ × ℝ | ∀ j, j ≠ i →
      x j ∈ beat X0 X1 hh s.1 t (x i).2} from c)]
    have z : ∀ j, j ≠ i → G.q j ω = 0 := by
      intro j hj
      by_contra hne
      exact absurd (G.hqw j ω hne i) (not_le.2 ((ord j hj).1 (c j hj)))
    have h1 := G.hq1 ω
    rwa [Finset.sum_eq_single i (fun j _ hj => z j hj) (fun h => absurd (Finset.mem_univ i) h)] at h1
  · rw [indicator_of_notMem (show x ∉ {x : Fin (k+1) → ℝ × ℝ | ∀ j, j ≠ i →
      x j ∈ beat X0 X1 hh s.1 t (x i).2} from c)]
    push Not at c
    obtain ⟨j, hj, c⟩ := c
    by_contra hne
    exact absurd (G.hqw i ω hne j) (not_le.2 ((ord j hj).2 c))

/-- Integral over the rivals of `φ(own draw)` times the indicator of winning. -/
lemma cond_win (i : Fin (k+1)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {s : ℝ × ℝ}
    (s1 : s.1 ∈ Ioo (0:ℝ) 1) (s2 : s.2 ∈ Ioo (0:ℝ) 1) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x, φ (x i).2 * ENNReal.ofReal (G.q i (upd i t (s, x))) ∂(π τ k)
      = ∫⁻ V, φ V * ENNReal.ofReal ((lo X0 X1 hh s.1 t
          + V * (hi X0 X1 hh s.1 t - lo X0 X1 hh s.1 t))^k) ∂τ := by
  have h := split2 (k := k) i (fun y => φ y.2) (hφ.comp measurable_snd)
    (fun y => beat X0 X1 hh s.1 t y.2) beat_m
  have e : ∫⁻ x, φ (x i).2 * ENNReal.ofReal (G.q i (upd i t (s, x))) ∂(π τ k)
      = ∫⁻ x, {x : Fin (k+1) → ℝ × ℝ | ∀ j, j ≠ i → x j ∈ beat X0 X1 hh s.1 t (x i).2}.indicator
          (fun x => φ (x i).2) x ∂(π τ k) := by
    refine lintegral_congr_ae ?_
    filter_upwards [q_eq hv hk w G hB i ht s1 s2] with x ⟨_, hq⟩
    rw [hq]
    by_cases c : x ∈ {x : Fin (k+1) → ℝ × ℝ | ∀ j, j ≠ i → x j ∈ beat X0 X1 hh s.1 t (x i).2}
    · rw [indicator_of_mem c, indicator_of_mem c, ENNReal.ofReal_one, mul_one]
    · rw [indicator_of_notMem c, indicator_of_notMem c, ENNReal.ofReal_zero, mul_zero]
  rw [e, h]
  obtain ⟨l0, lh, h1⟩ := lo_hi_01 w (θ := s.1) ht
  have mb : Measurable (fun V => φ V * ENNReal.ofReal ((lo X0 X1 hh s.1 t
      + V * (hi X0 X1 hh s.1 t - lo X0 X1 hh s.1 t))^k)) := by fun_prop
  rw [← lint_snd _ mb]
  refine lintegral_congr_ae ?_
  filter_upwards [ν2_mem] with y ⟨_, hy⟩
  have : beat X0 X1 hh s.1 t y.2 = {z : ℝ × ℝ | z.1 < lo X0 X1 hh s.1 t ∨
      (lo X0 X1 hh s.1 t ≤ z.1 ∧ z.1 < hi X0 X1 hh s.1 t ∧ z.2 < y.2)} := rfl
  rw [this, ν_box l0.le lh h1.le hy.1.le hy.2.le, ENNReal.ofReal_pow]
  exact add_nonneg l0.le (mul_nonneg hy.1.le (sub_nonneg.2 lh))

omit hv hk w hB in
lemma int_μ {f : (ℝ × ℝ) × (Fin (k+1) → ℝ × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(μ σ2 τ k) = ∫⁻ s, ∫⁻ x, f (s, x) ∂(π τ k) ∂σ2 := by
  unfold μ; exact lintegral_prod _ hf.aemeasurable

lemma W_eq (i : Fin (k+1)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    G.W σ2 τ i t = ∫⁻ s, ENNReal.ofReal (wsh k (lo X0 X1 hh s.1 t) (hi X0 X1 hh s.1 t)) ∂σ2 := by
  have m : Measurable (fun ω => ENNReal.ofReal (G.q i (upd i t ω))) :=
    ((G.qu_meas i).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [Play.W, int_μ m]
  refine lintegral_congr_ae ?_
  filter_upwards [σ2_mem] with s ⟨s1, s2⟩
  have h := cond_win hv hk w G hB i ht s1 s2 (fun _ => 1) measurable_const
  simp only [one_mul] at h
  obtain ⟨l0, lh, _⟩ := lo_hi_01 w (θ := s.1) ht
  refine h.trans (lint_wsh l0.le lh)

/-- The payment, when the private draw raises the bid by at most `C`. -/
lemma Pay_le (i : Fin (k+1)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (C : ℝ → ℝ) (C0 : ∀ θ, 0 ≤ C θ)
    (hC : ∀ θ ω V, ω ∈ Ioo (0:ℝ) 1 → V ∈ Ioo (0:ℝ) 1 →
      bb v k (bidv k X0 X1 hh θ ω t V) ≤ bb v k (up k X0 X1 hh θ ω t) + C θ) :
    G.Pay σ2 τ i t ≤ ∫⁻ s, ENNReal.ofReal ((bb v k (up k X0 X1 hh s.1 s.2 t) + C s.1)
      * wsh k (lo X0 X1 hh s.1 t) (hi X0 X1 hh s.1 t)) ∂σ2 := by
  have m : Measurable (fun ω => ENNReal.ofReal (G.q i (upd i t ω) * G.b i (upd i t ω))) :=
    (((G.qu_meas i).comp (measurable_const.prodMk measurable_id)).mul
      ((G.bu_meas i).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  rw [Play.Pay, int_μ m]
  refine lintegral_mono_ae ?_
  filter_upwards [σ2_mem] with s ⟨s1, s2⟩
  obtain ⟨l0, lh, _⟩ := lo_hi_01 w (θ := s.1) ht
  have mφ : Measurable (fun V => ENNReal.ofReal (bb v k (bidv k X0 X1 hh s.1 s.2 t V))) :=
    ((bb_m hv hk).comp (bidv_m (k := k) (θ := fun _ => s.1) (w := fun _ => s.2) (t := fun _ => t)
      measurable_const measurable_const measurable_const measurable_id).2.2.2).ennreal_ofReal
  have e : ∀ x : Fin (k+1) → ℝ × ℝ,
      ENNReal.ofReal (G.q i (upd i t (s, x)) * G.b i (upd i t (s, x)))
      = ENNReal.ofReal (bb v k (bidv k X0 X1 hh s.1 s.2 t (x i).2))
          * ENNReal.ofReal (G.q i (upd i t (s, x))) := by
    intro x
    have : G.b i (upd i t (s, x)) = bb v k (bidv k X0 X1 hh s.1 s.2 t (x i).2) := by
      show G.B i (s, (upd i t (s, x)).2 i) = _
      have ei : (upd i t (s, x)).2 i = (t, (x i).2) := by simp [upd]
      rw [ei, hB]; rfl
    rw [this, mul_comm, ENNReal.ofReal_mul (bb_nonneg hv _)]
  simp only [e]
  rw [cond_win hv hk w G hB i ht s1 s2 _ mφ]
  have wn : 0 ≤ wsh k (lo X0 X1 hh s.1 t) (hi X0 X1 hh s.1 t) :=
    (pow_nonneg l0.le _).trans (wsh_mem l0.le lh).1
  have c0 : 0 ≤ bb v k (up k X0 X1 hh s.1 s.2 t) + C s.1 := add_nonneg (bb_nonneg hv _) (C0 _)
  rw [ENNReal.ofReal_mul c0, ← lint_wsh l0.le lh, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [τ_ae_mem] with V hV
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hC _ _ _ s2 hV)) le_rfl

/-- **Rivals**: a fixed bid `β(y)` beats one rival bid with probability at most `y^(N-1)`. -/
lemma rivals_le (i : Fin (k+1)) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    (μ σ2 τ k) {ω | G.M hk i ω < bb v k y} ≤ ENNReal.ofReal (y^k) := by
  set c : ℝ → ℝ → ℝ := fun θ ω => if up k X0 X1 hh θ ω y < y then hi X0 X1 hh θ y
    else lo X0 X1 hh θ y with hc
  have ms : MeasurableSet {ω | G.M hk i ω < bb v k y} :=
    measurableSet_lt (G.Mm hk i) measurable_const
  have step1 : ∀ᵐ s ∂σ2, (π τ k) (Prod.mk s ⁻¹' {ω | G.M hk i ω < bb v k y})
      ≤ ENNReal.ofReal ((c s.1 s.2)^k) := by
    filter_upwards [σ2_mem] with s ⟨s1, s2⟩
    obtain ⟨l0, lh, h1⟩ := lo_hi_01 w (θ := s.1) hy
    have c0 : 0 ≤ c s.1 s.2 := by
      simp only [hc]; split
      · exact l0.le.trans lh
      · exact l0.le
    have c1 : c s.1 s.2 ≤ 1 := by
      simp only [hc]; split
      · exact h1.le
      · exact lh.trans h1.le
    set A : ℝ × ℝ → Set (ℝ × ℝ) := fun _ => {z | z.1 < c s.1 s.2} with hA
    have mA : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | q.2 ∈ A q.1} :=
      measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const
    have h := split2 (k := k) i (fun _ => 1) measurable_const A mA
    have eν : ∀ y' : ℝ × ℝ, ν τ (A y') = ENNReal.ofReal (c s.1 s.2) := fun _ => B81N.ν_lt τ c1
    simp only [eν, one_mul, lintegral_const, measure_univ, mul_one] at h
    set E := {x : Fin (k+1) → ℝ × ℝ | ∀ j, j ≠ i → x j ∈ A (x i)} with hE
    have mE : MeasurableSet E := by
      simp only [hE, setOf_forall]
      refine MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => ?_))
      have h : Measurable (fun x : Fin (k+1) → ℝ × ℝ => (x i, x j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact h mA
    rw [show (E.indicator fun _ => (1:ℝ≥0∞)) = E.indicator 1 from rfl,
      lintegral_indicator_one mE] at h
    rw [ENNReal.ofReal_pow c0, ← h]
    refine measure_mono_ae ?_
    filter_upwards [draws_ae i y] with x ⟨mem, ny, _⟩
    intro hx j hj
    have hbid : G.b j (s, x) < bb v k y :=
      lt_of_le_of_lt (Finset.le_sup' (fun j => G.b j (s, x))
        (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)) hx
    have eb : G.b j (s, x) = bb v k (bidv k X0 X1 hh s.1 s.2 (x j).1 (x j).2) := by
      show G.B j (s, x j) = _
      rw [hB]; rfl
    obtain ⟨p1, p2, p3, p4, p5⟩ := bidv_props (θ := s.1) w hk (mem j).1 s2 (mem j).2
    have lt : bidv k X0 X1 hh s.1 s.2 (x j).1 (x j).2 < y := by
      rw [eb, bb_eq p5, bb_eq hy] at hbid
      exact (hv.beta_strict hk).lt_iff_lt p5 hy |>.1 hbid
    show (x j).1 < c s.1 s.2
    set z := (x j).1 with hz
    have zy : z ≠ y := ny j
    have lo_c : lo X0 X1 hh s.1 y ≤ c s.1 s.2 := by
      simp only [hc]; split
      · exact lh
      · exact le_rfl
    by_cases c1' : z < lo X0 X1 hh s.1 y
    · exact c1'.trans_le lo_c
    push Not at c1'
    by_cases c2 : z < hi X0 X1 hh s.1 y
    · have cy : y ∈ Ioo X0 X1 := by
        by_contra cy
        obtain ⟨a, b⟩ := lo_hi_out (hh := hh) (θ := s.1) cy
        rw [a] at c1'; rw [b] at c2; linarith
      obtain ⟨_, el, eh⟩ := same_cell w cy c1' c2
      have eu : up k X0 X1 hh s.1 s.2 z = up k X0 X1 hh s.1 s.2 y := by rw [up, up, el, eh]
      have : up k X0 X1 hh s.1 s.2 y < y := by rw [← eu]; exact p2.trans_lt lt
      simp only [hc, if_pos this]; exact c2
    exfalso
    push Not at c2
    have yhi : y ≤ hi X0 X1 hh s.1 y := by
      by_cases cy : y ∈ Ioo X0 X1
      · exact (lo_hi_in w (θ := s.1) cy).2.2.1.le
      · exact (lo_hi_out (hh := hh) (θ := s.1) cy).2.ge
    by_cases cz : z ∈ Ioo X0 X1
    · obtain ⟨_, _, zhi, _, lt'⟩ := lo_hi_in w (θ := s.1) cz
      have loz : lo X0 X1 hh s.1 z < y := (p4 lt').1.trans_le p2 |>.trans lt
      obtain ⟨_, _, eh⟩ := same_cell w cz (s := y) loz.le
        (lt_of_le_of_lt (yhi.trans c2) zhi)
      have : y < hi X0 X1 hh s.1 y := by
        refine lt_of_le_of_ne yhi (fun e => ?_)
        rw [eh] at e
        linarith [yhi.trans c2]
      linarith
    · obtain ⟨a, b⟩ := lo_hi_out (hh := hh) (θ := s.1) cz
      rw [a] at p1
      have : y ≤ z := yhi.trans c2
      exact zy (le_antisymm ((p1.trans p2).trans lt.le) this)
  unfold μ
  rw [Measure.prod_apply ms]
  refine (lintegral_mono_ae step1).trans ?_
  have mc : Measurable (fun s : ℝ × ℝ => ENNReal.ofReal ((c s.1 s.2)^k)) := by
    have b := bidv_m (X0 := X0) (X1 := X1) (hh := hh) (k := k) (α := ℝ × ℝ) (θ := Prod.fst)
      (w := Prod.snd) (t := fun _ => y) (V := fun _ => 0) measurable_fst measurable_snd
      measurable_const measurable_const
    exact ((Measurable.ite (measurableSet_lt b.2.2.1 measurable_const) b.2.1 b.1).pow_const
      _).ennreal_ofReal
  rw [show (σ2 : Measure (ℝ × ℝ)) = τ.prod τ from rfl, lintegral_prod _ mc.aemeasurable]
  have each : ∀ᵐ θ ∂τ, ∫⁻ ω, ENNReal.ofReal ((c θ ω)^k) ∂τ ≤ ENNReal.ofReal (y^k) := by
    refine Eventually.of_forall (fun θ => ?_)
    obtain ⟨l0, lh, h1⟩ := lo_hi_01 w (θ := θ) hy
    by_cases cy : y ∈ Ioo X0 X1
    swap
    · obtain ⟨a, b⟩ := lo_hi_out (hh := hh) (θ := θ) cy
      have : ∀ ω, c θ ω = y := fun ω => by simp only [hc, a, b, ite_self]
      simp only [this, lintegral_const, measure_univ, mul_one, le_refl]
    obtain ⟨_, le1, lt2, _, lt'⟩ := lo_hi_in w (θ := θ) cy
    set a := lo X0 X1 hh θ y with ha
    set b := hi X0 X1 hh θ y with hb
    have D0 : 0 < b^k - a^k := sub_pos.2 (pow_lt_pow_left₀ lt' l0.le (by omega))
    set ρr := (y^k - a^k)/(b^k - a^k) with hρ
    have ρ0 : 0 ≤ ρr := div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ l0.le le1 _)) D0.le
    have ρ1 : ρr ≤ 1 := (div_le_one D0).2 (by
      linarith [pow_le_pow_left₀ hy.1.le lt2.le k])
    have bnd : ∀ᵐ ω ∂τ, ENNReal.ofReal ((c θ ω)^k) ≤ ENNReal.ofReal (a^k)
        + (Iio ρr).indicator (fun _ => ENNReal.ofReal (b^k - a^k)) ω := by
      filter_upwards [τ_ae_mem] with ω hω
      by_cases cu : up k X0 X1 hh θ ω y < y
      · have e : c θ ω = b := by simp only [hc, if_pos cu, ← hb]
        have ωρ : ω ∈ Iio ρr := by
          have p := U_pow hk l0.le lh hω.1.le
          have : (up k X0 X1 hh θ ω y)^k < y^k :=
            pow_lt_pow_left₀ cu (U_nonneg l0.le lh hω.1.le) (by omega)
          rw [up, ← ha, ← hb, p] at this
          show ω < ρr
          rw [hρ, lt_div_iff₀ D0]; linarith
        rw [e, indicator_of_mem ωρ, ← ENNReal.ofReal_add (pow_nonneg l0.le _) D0.le,
          add_sub_cancel]
      · have e : c θ ω = a := by simp only [hc, if_neg cu, ← ha]
        rw [e]; exact le_self_add
    refine (lintegral_mono_ae bnd).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_indicator_const measurableSet_Iio]
    have τI : τ (Iio ρr) = ENNReal.ofReal ρr := by
      have h := B81N.ν_lt (R := Unit) (Measure.dirac ()) (r := ρr) ρ1
      have e2 : {z : ℝ × Unit | z.1 < ρr} = Iio ρr ×ˢ univ := by ext z; simp
      rwa [e2, ν, Measure.prod_prod, measure_univ, mul_one] at h
    rw [τI, ← ENNReal.ofReal_mul D0.le, ← ENNReal.ofReal_add (pow_nonneg l0.le _)
      (mul_nonneg D0.le ρ0), hρ, mul_div_cancel₀ _ D0.ne', add_sub_cancel]
  refine (lintegral_mono_ae each).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

omit w hB in
/-- Best reply against rivals that are beaten by `β(y)` with probability `y^(N-1)`. -/
lemma best_reply {t y : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    (v t - bb v k y) * y^k ≤ t^k * (v t - bb v k t) := by
  rw [bb_eq ht, bb_eq hy]
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have J1 : y^k * beta v k y = J v k y := by
    rw [beta_eq v k hy.1.le]; have := (pow_pos hy.1 k).ne'; field_simp
  have J2 : t^k * beta v k t = J v k t := by
    rw [beta_eq v k ht.1.le]; have := (pow_pos ht.1 k).ne'; field_simp
  have key : J v k t - J v k y ≤ v t * (t^k - y^k) := by
    rw [hv.J_sub hy ht, ← Law.int_kpow hk y t (v t)]
    have ci : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ => (k:ℝ) * r^(k-1) * v t) volume a b :=
      fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
    have mem : ∀ a b : ℝ, a ∈ Ioo (0:ℝ) 1 → b ∈ Ioo (0:ℝ) 1 → ∀ r ∈ Icc a b, r ∈ Ioo (0:ℝ) 1 :=
      fun a b ha hb r hr => ⟨ha.1.trans_le hr.1, hr.2.trans_lt hb.2⟩
    rcases le_total y t with c | c
    · refine intervalIntegral.integral_mono_on c (hv.ii2 hy ht) (ci _ _) (fun r hr => ?_)
      have rI := mem y t hy ht r hr
      exact mul_le_mul_of_nonneg_left (hv.mono.monotoneOn rI ht hr.2)
        (mul_nonneg k0 (pow_nonneg rI.1.le _))
    · rw [intervalIntegral.integral_symm t y, intervalIntegral.integral_symm
        (f := fun r => (k:ℝ) * r^(k-1) * v t) t y]
      refine neg_le_neg (intervalIntegral.integral_mono_on c (ci _ _) (hv.ii2 ht hy)
        (fun r hr => ?_))
      have rI := mem t y ht hy r hr
      exact mul_le_mul_of_nonneg_left (hv.mono.monotoneOn ht rI hr.1)
        (mul_nonneg k0 (pow_nonneg rI.1.le _))
  have e1 : (v t - beta v k y) * y^k = v t * y^k - J v k y := by rw [← J1]; ring
  have e2 : t^k * (v t - beta v k t) = v t * t^k - J v k t := by rw [← J2]; ring
  rw [e1, e2]; linarith

/-- No fixed bid does better than the equilibrium payoff. -/
lemma fixed_bid (i : Fin (k+1)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (d : ℝ) :
    (v t - d) * B81N.H σ2 τ hk G i d ≤ t^k * (v t - bb v k t) := by
  set Wt := t^k * (v t - bb v k t) with hW
  have W0 : 0 ≤ Wt := by
    rw [hW, bb_eq ht]
    exact mul_nonneg (pow_nonneg ht.1.le _) (by linarith [hv.beta_lt hk ht])
  have H0 : 0 ≤ B81N.H σ2 τ hk G i d := measureReal_nonneg
  have H1 : B81N.H σ2 τ hk G i d ≤ 1 := measureReal_le_one
  rcases le_or_gt (v t - d) 0 with c | c
  · exact (mul_nonpos_of_nonpos_of_nonneg c H0).trans W0
  have Hy : ∀ y ∈ Ioo (0:ℝ) 1, d ≤ bb v k y → B81N.H σ2 τ hk G i d ≤ y^k := by
    intro y hy dy
    have m : (μ σ2 τ k) {ω | G.M hk i ω < d} ≤ ENNReal.ofReal (y^k) :=
      (measure_mono (show {ω | G.M hk i ω < d} ⊆ {ω | G.M hk i ω < bb v k y} from
        fun ω h => lt_of_lt_of_le h dy)).trans (rivals_le hv hk w G hB i hy)
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top m
    rwa [ENNReal.toReal_ofReal (pow_nonneg hy.1.le _)] at this
  have half : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have cont : ContinuousOn (bb v k) (Ioo 0 1) :=
    (hv.beta_cont hk).congr (fun u hu => bb_eq hu)
  by_cases hex : ∃ y ∈ Ioo (0:ℝ) 1, bb v k y = d
  · obtain ⟨y, hy, e⟩ := hex
    have h1 := mul_le_mul_of_nonneg_left (Hy y hy e.ge) c.le
    have h2 := best_reply hv hk ht hy
    rw [e] at h2
    exact h1.trans h2
  have side : (∀ y ∈ Ioo (0:ℝ) 1, d < bb v k y) ∨ (∀ y ∈ Ioo (0:ℝ) 1, bb v k y < d) := by
    by_contra h
    push Not at h
    obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ := h
    have ivt := (isPreconnected_Ioo (a := (0:ℝ)) (b := 1)).intermediate_value ha hb cont
    obtain ⟨y, hy, e⟩ := ivt ⟨h1, h2⟩
    exact hex ⟨y, hy, e⟩
  rcases side with below | above
  · have z : B81N.H σ2 τ hk G i d ≤ 0 := by
      have lim : Tendsto (fun y : ℝ => y^k) (𝓝[>] 0) (𝓝 0) := by
        have h : Tendsto (fun y : ℝ => y^k) (𝓝 0) (𝓝 ((0:ℝ)^k)) := (continuous_pow k).tendsto 0
        rw [zero_pow (by omega)] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with y hy
      exact Hy y hy (below y hy).le
    have : B81N.H σ2 τ hk G i d = 0 := le_antisymm z H0
    rw [this, mul_zero]; exact W0
  · have lim : Tendsto (fun y : ℝ => (v t - d) * y^k) (𝓝[<] 1) (𝓝 (v t - d)) := by
      have h : Tendsto (fun y : ℝ => (v t - d) * y^k) (𝓝 1) (𝓝 ((v t - d) * 1^k)) :=
        (continuous_const.mul (continuous_pow k)).tendsto 1
      rw [one_pow, mul_one] at h
      exact h.mono_left nhdsWithin_le_nhds
    have le : v t - d ≤ Wt := by
      refine le_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with y hy
      refine le_trans ?_ (best_reply hv hk ht hy)
      exact mul_le_mul_of_nonneg_right (by linarith [above y hy]) (pow_nonneg hy.1.le _)
    exact (mul_le_of_le_one_right c.le H1).trans le

/-- Each rival bid has no atom. -/
lemma bid_atomless (j : Fin (k+1)) (d : ℝ) : (μ σ2 τ k) {ω | G.b j ω = d} = 0 := by
  have mp : MeasurePreserving (fun ω : (ℝ × ℝ) × (Fin (k+1) → ℝ × ℝ) => (ω.1, ω.2 j))
      (μ σ2 τ k) (σ2.prod (ν τ)) :=
    (MeasurePreserving.id σ2).prod (measurePreserving_eval (fun _ : Fin (k+1) => ν τ) j)
  have ms : MeasurableSet {y : (ℝ × ℝ) × (ℝ × ℝ) | bid v k X0 X1 hh y = d} :=
    measurableSet_eq_fun (bid_m hv hk) measurable_const
  have e : {ω | G.b j ω = d} = (fun ω : (ℝ × ℝ) × (Fin (k+1) → ℝ × ℝ) => (ω.1, ω.2 j)) ⁻¹'
      {y | bid v k X0 X1 hh y = d} := by
    ext ω
    have : G.b j ω = bid v k X0 X1 hh (ω.1, ω.2 j) := hB j _
    simp only [mem_setOf_eq, mem_preimage, this]
  rw [e, mp.measure_preimage ms.nullMeasurableSet, Measure.prod_apply ms]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [σ2_mem] with s ⟨s1, s2⟩
  show (ν τ) (Prod.mk s ⁻¹' {y | bid v k X0 X1 hh y = d}) = 0
  have ms' := measurable_prodMk_left (x := s) ms
  rw [ν, Measure.prod_apply ms']
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  have excl : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1 → t ∉ Ioo X0 X1 → bb v k t ≠ d := by
    by_cases h : ∃ t' ∈ Ioo (0:ℝ) 1, bb v k t' = d
    · obtain ⟨t', ht', e'⟩ := h
      filter_upwards [τ_ne t'] with t ne ht _ c
      rw [← e', bb_eq ht, bb_eq ht'] at c
      exact ne ((hv.beta_strict hk).injOn ht ht' c)
    · exact Eventually.of_forall (fun t ht _ c => h ⟨t, ht, c⟩)
  filter_upwards [τ_ae_mem, excl] with t ht ex
  show τ (Prod.mk t ⁻¹' (Prod.mk s ⁻¹' {y | bid v k X0 X1 hh y = d})) = 0
  set E := Prod.mk t ⁻¹' (Prod.mk s ⁻¹' {y | bid v k X0 X1 hh y = d}) with hE
  have sub : (E ∩ Ioo 0 1).Subsingleton := by
    intro V hV V' hV'
    have e1 : bb v k (bidv k X0 X1 hh s.1 s.2 t V) = d := hV.1
    have e2 : bb v k (bidv k X0 X1 hh s.1 s.2 t V') = d := hV'.1
    have p := (bidv_props (θ := s.1) w hk ht s2 hV.2).2.2.2
    have p' := (bidv_props (θ := s.1) w hk ht s2 hV'.2).2.2.2.2
    by_cases c : t ∈ Ioo X0 X1
    · have lt' := (lo_hi_in w (θ := s.1) c).2.2.2.2
      have eq : bidv k X0 X1 hh s.1 s.2 t V = bidv k X0 X1 hh s.1 s.2 t V' := by
        rw [bb_eq p.2] at e1
        rw [bb_eq p'] at e2
        exact (hv.beta_strict hk).injOn p.2 p' (e1.trans e2.symm)
      have pos : 0 < (hi X0 X1 hh s.1 t - lo X0 X1 hh s.1 t)^2
          * (hi X0 X1 hh s.1 t - up k X0 X1 hh s.1 s.2 t) :=
        mul_pos (pow_pos (sub_pos.2 lt') 2) (sub_pos.2 (p.1 lt').2.1)
      unfold bidv at eq
      exact mul_left_cancel₀ pos.ne' (add_left_cancel eq)
    · obtain ⟨a, b⟩ := lo_hi_out (hh := hh) (θ := s.1) c
      have : bidv k X0 X1 hh s.1 s.2 t V = t := by
        unfold bidv up; rw [a, b, U_self hk ht.1.le]; ring
      rw [this] at e1
      exact absurd e1 (ex ht c)
  have z : τ (E ∩ Ioo 0 1) = 0 := by
    rcases sub.eq_empty_or_singleton with e | ⟨a, e⟩ <;> rw [e]
    exacts [measure_empty, τ_singleton a]
  refine measure_mono_null_ae ?_ z
  filter_upwards [τ_ae_mem] with V hV h
  exact ⟨h, hV⟩

/-- Hence a fixed bid ties with the highest rival bid with probability 0. -/
lemma M_atomless (i : Fin (k+1)) (d : ℝ) : (μ σ2 τ k) {ω | G.M hk i ω = d} = 0 := by
  have sub : {ω | G.M hk i ω = d} ⊆ ⋃ j, {ω | G.b j ω = d} := by
    intro ω h
    obtain ⟨j, _, e⟩ := Finset.exists_mem_eq_sup' (Play.others_nonempty hk i) (fun j => G.b j ω)
    exact mem_iUnion.2 ⟨j, e.symm.trans h⟩
  exact measure_mono_null sub (measure_iUnion_null (fun j => bid_atomless hv hk w G hB j d))

/-- No two bidders tie. -/
lemma no_ties : ∀ᵐ ω ∂(μ σ2 τ k), ∀ i j, i ≠ j → G.b i ω ≠ G.b j ω := by
  have types : ∀ᵐ x ∂(π τ k), ∀ i j : Fin (k+1), i ≠ j → (x j).1 ≠ (x i).1 := by
    rw [ae_all_iff]; intro i
    set A : ℝ × ℝ → Set (ℝ × ℝ) := fun y => {z | z.1 ≠ y.1} with hAd
    have hA : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | q.2 ∈ A q.1} :=
      (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
        (measurable_fst.comp measurable_fst)).compl
    have h := split2 (k := k) i (fun _ => 1) measurable_const A hA
    have one : ∀ y : ℝ × ℝ, ν τ (A y) = 1 := by
      intro y
      refine (prob_compl_eq_one_iff (measurableSet_eq_fun measurable_fst measurable_const)).2 ?_
      have : {z : ℝ × ℝ | z.1 = y.1} = {y.1} ×ˢ univ := by ext z; simp
      rw [this, ν, Measure.prod_prod, τ_singleton, zero_mul]
    simp only [one, one_pow, mul_one] at h
    rw [lintegral_one, measure_univ] at h
    set E := {x : Fin (k+1) → ℝ × ℝ | ∀ j, j ≠ i → x j ∈ A (x i)} with hE
    have mE : MeasurableSet E := by
      simp only [hE, setOf_forall]
      refine MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => ?_))
      have h : Measurable (fun x : Fin (k+1) → ℝ × ℝ => (x i, x j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact h hA
    rw [show (E.indicator fun _ => (1:ℝ≥0∞)) = E.indicator 1 from rfl,
      lintegral_indicator_one mE] at h
    filter_upwards [(mem_ae_iff_prob_eq_one mE).2 h] with x hx j hj
    exact hx j hj.symm
  have rest : ∀ᵐ x ∂(π τ k), ∀ i j : Fin (k+1), i ≠ j → ((x i).1 ∈ Ioo (0:ℝ) 1 ∧
      (x j).1 ∈ Ioo (0:ℝ) 1 ∧ (x i).2 ∈ Ioo (0:ℝ) 1 ∧ (x j).2 ∈ Ioo (0:ℝ) 1 ∧
      (x j).2 ≠ (x i).2) := by
    rw [ae_all_iff]; intro i
    filter_upwards [draws_ae i 0] with x ⟨mem, _, nV⟩ j hj
    exact ⟨(mem i).1, (mem j).1, (mem i).2, (mem j).2, nV j hj.symm⟩
  have both := types.and rest
  have lift : ∀ᵐ ω ∂(μ σ2 τ k), ω.1.1 ∈ Ioo (0:ℝ) 1 ∧ ω.1.2 ∈ Ioo (0:ℝ) 1 := by
    unfold μ
    exact (Measure.quasiMeasurePreserving_fst (μ := σ2) (ν := π τ k)).ae σ2_mem
  have lift2 : ∀ᵐ ω ∂(μ σ2 τ k), (∀ i j : Fin (k+1), i ≠ j → (ω.2 j).1 ≠ (ω.2 i).1) ∧
      (∀ i j : Fin (k+1), i ≠ j → ((ω.2 i).1 ∈ Ioo (0:ℝ) 1 ∧
      (ω.2 j).1 ∈ Ioo (0:ℝ) 1 ∧ (ω.2 i).2 ∈ Ioo (0:ℝ) 1 ∧ (ω.2 j).2 ∈ Ioo (0:ℝ) 1 ∧
      (ω.2 j).2 ≠ (ω.2 i).2)) := by
    unfold μ
    exact (Measure.quasiMeasurePreserving_snd (μ := σ2) (ν := π τ k)).ae both
  filter_upwards [lift, lift2] with ω ⟨s1, s2⟩ ⟨ty, re⟩ i j hij
  obtain ⟨ti, tj, Vi, Vj, nV⟩ := re i j hij
  have o := order (θ := ω.1.1) w hk ti tj s2 Vi Vj (ty i j hij) nV
  have eb : ∀ l, G.b l ω = bb v k (bidv k X0 X1 hh ω.1.1 ω.1.2 (ω.2 l).1 (ω.2 l).2) := fun l => by
    show G.B l (ω.1, ω.2 l) = _
    rw [hB]; rfl
  have mi := (bidv_props (θ := ω.1.1) w hk ti s2 Vi).2.2.2.2
  have mj := (bidv_props (θ := ω.1.1) w hk tj s2 Vj).2.2.2.2
  rw [eb i, eb j, bb_eq mi, bb_eq mj]
  intro e
  have e' := (hv.beta_strict hk).injOn mi mj e
  by_cases c : (ω.2 j).1 < lo X0 X1 hh ω.1.1 (ω.2 i).1 ∨
      (lo X0 X1 hh ω.1.1 (ω.2 i).1 ≤ (ω.2 j).1 ∧ (ω.2 j).1 < hi X0 X1 hh ω.1.1 (ω.2 i).1
        ∧ (ω.2 j).2 < (ω.2 i).2)
  · exact absurd (o.1 c) (by rw [e']; exact lt_irrefl _)
  · exact absurd (o.2 c) (by rw [e']; exact lt_irrefl _)

/-- The play never takes the equilibrium bid for a type of the window. -/
lemma not_beta (i : Fin (k+1)) :
    ∀ᵐ ω ∂(μ σ2 τ k), (ω.2 i).1 ∈ Ioo X0 X1 → G.b i ω ≠ beta v k (ω.2 i).1 := by
  have mp : MeasurePreserving (fun ω : (ℝ × ℝ) × (Fin (k+1) → ℝ × ℝ) => (ω.1, ω.2 i))
      (μ σ2 τ k) (σ2.prod (ν τ)) :=
    (MeasurePreserving.id σ2).prod (measurePreserving_eval (fun _ : Fin (k+1) => ν τ) i)
  set E : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {y | y.2.1 ∈ Ioo X0 X1 ∧ bid v k X0 X1 hh y = bb v k y.2.1} with hE
  have ms : MeasurableSet E :=
    ((measurable_fst.comp measurable_snd) measurableSet_Ioo).inter
      (measurableSet_eq_fun (bid_m hv hk)
        ((bb_m hv hk).comp (measurable_fst.comp measurable_snd)))
  have z : (σ2.prod (ν τ)) E = 0 := by
    rw [Measure.prod_apply_symm ms]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ν2_mem] with y ⟨y1, y2⟩
    show σ2 ((fun s => (s, y)) ⁻¹' E) = 0
    have ms' := measurable_prodMk_right (y := y) ms
    rw [show (σ2 : Measure (ℝ × ℝ)) = τ.prod τ from rfl, Measure.prod_apply ms']
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall (fun θ => ?_))
    set F := Prod.mk θ ⁻¹' ((fun s => (s, y)) ⁻¹' E) with hF
    have sub : (F ∩ Ioo 0 1).Subsingleton := by
      intro a ha b hb
      have c : y.1 ∈ Ioo X0 X1 := ha.1.1
      have e1 : bb v k (bidv k X0 X1 hh θ a y.1 y.2) = bb v k y.1 := ha.1.2
      have e2 : bb v k (bidv k X0 X1 hh θ b y.1 y.2) = bb v k y.1 := hb.1.2
      have pa := (bidv_props (θ := θ) w hk y1 ha.2 y2).2.2.2.2
      have pb := (bidv_props (θ := θ) w hk y1 hb.2 y2).2.2.2.2
      have eq : bidv k X0 X1 hh θ a y.1 y.2 = bidv k X0 X1 hh θ b y.1 y.2 := by
        rw [← e2, bb_eq pa, bb_eq pb] at e1
        exact (hv.beta_strict hk).injOn pa pb e1
      obtain ⟨l0, lh, h1⟩ := lo_hi_01 w (θ := θ) y1
      have lt' := (lo_hi_in w (θ := θ) c).2.2.2.2
      unfold bidv up at eq
      set l := lo X0 X1 hh θ y.1 with hl
      set h := hi X0 X1 hh θ y.1 with hh'
      have q : (h - l)^2 * y.2 < 1 := by
        have d1 : (h - l)^2 < 1 := pow_lt_one₀ (by linarith) (by linarith) two_ne_zero
        have := mul_le_of_le_one_right (sq_nonneg (h-l)) y2.2.le
        linarith
      have eU : U k l h a = U k l h b := by
        have e3 : U k l h a * (1 - (h-l)^2 * y.2) = U k l h b * (1 - (h-l)^2 * y.2) := by
          linarith [show U k l h a * (1 - (h-l)^2 * y.2)
              = U k l h a + (h-l)^2 * (h - U k l h a) * y.2 - (h-l)^2 * h * y.2 by ring,
            show U k l h b * (1 - (h-l)^2 * y.2)
              = U k l h b + (h-l)^2 * (h - U k l h b) * y.2 - (h-l)^2 * h * y.2 by ring]
        exact mul_right_cancel₀ (by linarith : (1 - (h-l)^2 * y.2) ≠ 0) e3
      have pw := congrArg (fun u => u^k) eU
      simp only [U_pow hk l0.le lh ha.2.1.le, U_pow hk l0.le lh hb.2.1.le] at pw
      have D0 : 0 < h^k - l^k := sub_pos.2 (pow_lt_pow_left₀ lt' l0.le (by omega))
      exact mul_right_cancel₀ D0.ne' (add_left_cancel pw)
    have zz : τ (F ∩ Ioo 0 1) = 0 := by
      rcases sub.eq_empty_or_singleton with e | ⟨a, e⟩ <;> rw [e]
      exacts [measure_empty, τ_singleton a]
    refine measure_mono_null_ae ?_ zz
    filter_upwards [τ_ae_mem] with a ha h
    exact ⟨h, ha⟩
  have z' : (μ σ2 τ k) ((fun ω : (ℝ × ℝ) × (Fin (k+1) → ℝ × ℝ) => (ω.1, ω.2 i)) ⁻¹' E) = 0 := by
    rw [mp.measure_preimage ms.nullMeasurableSet]; exact z
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z'] with ω h c e
  apply h
  refine ⟨c, ?_⟩
  have : G.b i ω = bid v k X0 X1 hh (ω.1, ω.2 i) := hB i _
  have cI : (ω.2 i).1 ∈ Ioo (0:ℝ) 1 := ⟨w.X0pos.trans c.1, c.2.trans w.X1lt⟩
  show bid v k X0 X1 hh (ω.1, ω.2 i) = bb v k (ω.2 i).1
  rw [← this, e, bb_eq cI]

end play

end B88

/-! ## 6. One window: no regret whenever the averaged cell surplus is nonnegative -/

namespace B88
open B73

variable {v : ℝ → ℝ} {k : ℕ} {X0 X1 hh : ℝ}

/-- `β` is Lipschitz with constant `k Q1` on a window where `(v-β)/t ≤ Q1`. -/
lemma beta_lip (hv : Law v) (hk : 1 ≤ k) (w : Win X0 X1 hh) {Q1 : ℝ}
    (Gr : ∀ r ∈ Icc X0 X1, gq v k r ≤ Q1) {x y : ℝ} (hx : X0 ≤ x) (xy : x ≤ y) (hy : y ≤ X1) :
    beta v k y - beta v k x ≤ k * Q1 * (y - x) := by
  have mem : ∀ r ∈ Icc X0 X1, r ∈ Ioo (0:ℝ) 1 := fun r hr =>
    ⟨w.X0pos.trans_le hr.1, hr.2.trans_lt w.X1lt⟩
  have d : ∀ r ∈ Icc X0 X1, HasDerivAt (beta v k) (k * gq v k r) r := fun r hr =>
    hv.beta_deriv hk (mem r hr)
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc X0 X1)
    (fun r hr => (d r hr).continuousAt.continuousWithinAt)
    (fun r hr => (d r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    (fun r hr => ?_) x ⟨hx, xy.trans hy⟩ y ⟨hx.trans xy, hy⟩ xy
  rw [(d r (interior_subset hr)).deriv]
  exact mul_le_mul_of_nonneg_left (Gr r (interior_subset hr)) (Nat.cast_nonneg _)

lemma wsh_cont : Continuous (fun p : ℝ × ℝ => wsh k p.1 p.2) := by
  unfold wsh
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

lemma bbar_m (hv : Law v) (hk : 1 ≤ k) : Measurable (fun p : ℝ × ℝ => bbar v k p.1 p.2) := by
  have h : Measurable (fun q : (ℝ × ℝ) × ℝ => bb v k (U k q.1.1 q.1.2 q.2)) := by
    refine (bb_m hv hk).comp ?_
    unfold U
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := τ)).measurable

lemma integrable_bdd {f : ℝ → ℝ} (m : Measurable f) (C : ℝ) (b : ∀ᵐ x ∂τ, ‖f x‖ ≤ C) :
    Integrable f τ :=
  Integrable.mono' (integrable_const C) m.aestronglyMeasurable b

section onewindow
attribute [local irreducible] wsh bbar bb lo hi up bidv U beta gq
variable (hv : Law v) (hk : 1 ≤ k) (w : Win X0 X1 hh)
include hv hk w

/-- Everything about the cells of one type `t`, as functions of the offset `θ`. -/
lemma cells {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Measurable (fun θ => lo X0 X1 hh θ t) ∧ Measurable (fun θ => hi X0 X1 hh θ t) ∧
    Integrable (fun θ => wsh k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t)) τ ∧
    Integrable (fun θ => bbar v k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t)
      * wsh k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t)) τ ∧
    ∀ θ, 0 ≤ wsh k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) ∧
      wsh k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) ≤ 1 ∧
      0 ≤ bbar v k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) := by
  obtain ⟨m1, m2, _, _⟩ := bidv_m (X0 := X0) (X1 := X1) (hh := hh) (k := k) (α := ℝ) (θ := id)
    (w := fun _ => 0) (t := fun _ => t) (V := fun _ => 0) measurable_id measurable_const
    measurable_const measurable_const
  have mw : Measurable (fun θ => wsh k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t)) :=
    wsh_cont.measurable.comp (m1.prodMk m2)
  have mb : Measurable (fun θ => bbar v k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t)) :=
    (bbar_m hv hk).comp (m1.prodMk m2)
  have T1 : max t X1 ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans_le (le_max_left _ _), max_lt ht.2 w.X1lt⟩
  have bnd : ∀ θ, 0 ≤ wsh k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) ∧
      wsh k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) ≤ 1 ∧
      0 ≤ bbar v k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) ∧
      bbar v k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) ≤ bb v k (max t X1) := by
    intro θ
    obtain ⟨l0, lh, h1⟩ := lo_hi_01 w (θ := θ) ht
    have m := wsh_mem (k := k) l0.le lh
    have hiT : hi X0 X1 hh θ t ≤ max t X1 := by
      by_cases c : t ∈ Ioo X0 X1
      · exact (lo_hi_in w (θ := θ) c).2.2.2.1.le.trans (le_max_right _ _)
      · rw [(lo_hi_out (hh := hh) (θ := θ) c).2]; exact le_max_left _ _
    have mU : Measurable (fun z => bb v k (U k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) z)) := by
      refine (bb_m hv hk).comp ?_
      unfold U; fun_prop
    have le : ∀ᵐ z ∂τ, bb v k (U k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) z) ≤ bb v k (max t X1) := by
      filter_upwards [τ_ae_mem] with z hz
      have u := U_mem hk l0.le lh hz.1.le hz.2.le
      have uI : U k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) z ∈ Ioo (0:ℝ) 1 :=
        ⟨l0.trans_le u.1, u.2.trans_lt h1⟩
      rw [bb_eq uI, bb_eq T1]
      exact (hv.beta_strict hk).monotoneOn uI T1 (u.2.trans hiT)
    have int : Integrable (fun z => bb v k (U k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) z)) τ := by
      refine integrable_bdd mU (bb v k (max t X1)) ?_
      filter_upwards [le] with z hz
      rwa [Real.norm_of_nonneg (bb_nonneg hv _)]
    refine ⟨(pow_nonneg l0.le _).trans m.1, m.2.trans (pow_le_one₀ (l0.le.trans lh) h1.le),
      by unfold bbar; exact integral_nonneg (fun _ => bb_nonneg hv _), ?_⟩
    have := integral_mono_ae int (integrable_const (bb v k (max t X1))) le
    simpa [bbar] using this
  refine ⟨m1, m2, integrable_bdd mw 1 (Eventually.of_forall (fun θ => ?_)),
    integrable_bdd (mb.mul mw) (bb v k (max t X1)) (Eventually.of_forall (fun θ => ?_)),
    fun θ => ⟨(bnd θ).1, (bnd θ).2.1, (bnd θ).2.2.1⟩⟩
  · rw [Real.norm_of_nonneg (bnd θ).1]; exact (bnd θ).2.1
  · obtain ⟨a, b, c, d⟩ := bnd θ
    rw [Real.norm_of_nonneg (mul_nonneg c a)]
    exact (mul_le_of_le_one_right c b).trans d

/-- **The window estimate**: a bidder of type `t` earns at least the equilibrium payoff. -/
lemma earns (G : Play k (ℝ × ℝ) ℝ)
    (hB : ∀ (i : Fin (k+1)) (y : (ℝ × ℝ) × (ℝ × ℝ)), G.B i y = bid v k X0 X1 hh (y.1, y.2))
    {Q1 : ℝ} (Q10 : 0 ≤ Q1) (Gr : ∀ r ∈ Icc X0 X1, gq v k r ≤ Q1)
    (i : Fin (k+1)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (avg : 0 ≤ ∫ θ, (Dc v k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) t
      - k * Q1 * (hi X0 X1 hh θ t - lo X0 X1 hh θ t)^3) ∂τ) :
    G.Pay σ2 τ i t ≠ ∞ ∧
      t^k * (v t - bb v k t) ≤ v t * (G.W σ2 τ i t).toReal - (G.Pay σ2 τ i t).toReal := by
  obtain ⟨m1, m2, iw, ibw, bnd⟩ := cells hv hk w ht
  set L : ℝ → ℝ := fun θ => lo X0 X1 hh θ t with hL
  set R : ℝ → ℝ := fun θ => hi X0 X1 hh θ t with hR
  set C : ℝ → ℝ := fun θ => k * Q1 * (R θ - L θ)^3 with hC
  have LR : ∀ θ, 0 < L θ ∧ L θ ≤ R θ ∧ R θ < 1 := fun θ => lo_hi_01 w (θ := θ) ht
  have C0 : ∀ θ, 0 ≤ C θ := fun θ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) Q10) (pow_nonneg (sub_nonneg.2 (LR θ).2.1) _)
  have mC : Measurable C := ((m2.sub m1).pow_const 3).const_mul _
  have C1 : ∀ θ, C θ ≤ k * Q1 := fun θ => by
    obtain ⟨a, b, c⟩ := LR θ
    exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) Q10)
      (pow_le_one₀ (sub_nonneg.2 b) (by linarith))
  have iC : Integrable C τ := integrable_bdd mC (k*Q1) (Eventually.of_forall (fun θ => by
    rw [Real.norm_of_nonneg (C0 θ)]; exact C1 θ))
  have iCw : Integrable (fun θ => C θ * wsh k (L θ) (R θ)) τ := by
    refine integrable_bdd (mC.mul (wsh_cont.measurable.comp (m1.prodMk m2))) (k*Q1)
      (Eventually.of_forall (fun θ => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (C0 θ) (bnd θ).1)]
    exact (mul_le_of_le_one_right (C0 θ) (bnd θ).2.1).trans (C1 θ)
  have hbid : ∀ θ ω V, ω ∈ Ioo (0:ℝ) 1 → V ∈ Ioo (0:ℝ) 1 →
      bb v k (bidv k X0 X1 hh θ ω t V) ≤ bb v k (up k X0 X1 hh θ ω t) + C θ := by
    intro θ ω V hω hV
    obtain ⟨_, p2, p3, _, p5⟩ := bidv_props (θ := θ) w hk ht hω hV
    by_cases c : t ∈ Ioo X0 X1
    · obtain ⟨a, _, _, d, e⟩ := lo_hi_in w (θ := θ) c
      obtain ⟨u1, u2, _⟩ := (bidv_props (θ := θ) w hk ht hω hV).2.2.2.1 e
      have uI : up k X0 X1 hh θ ω t ∈ Ioo (0:ℝ) 1 := ⟨(LR θ).1.trans u1, u2.trans (LR θ).2.2⟩
      rw [bb_eq p5, bb_eq uI]
      have lip := beta_lip hv hk w Gr (x := up k X0 X1 hh θ ω t) (y := bidv k X0 X1 hh θ ω t V)
        (a.trans u1).le p2 (p3.trans d.le)
      have le : bidv k X0 X1 hh θ ω t V - up k X0 X1 hh θ ω t ≤ (R θ - L θ)^3 := by
        unfold bidv
        rw [add_sub_cancel_left]
        have h1 : hi X0 X1 hh θ t - up k X0 X1 hh θ ω t ≤ R θ - L θ := by
          show R θ - _ ≤ R θ - L θ
          exact sub_le_sub_left u1.le _
        have h2 : 0 ≤ hi X0 X1 hh θ t - up k X0 X1 hh θ ω t := sub_nonneg.2 u2.le
        calc (R θ - L θ)^2 * (hi X0 X1 hh θ t - up k X0 X1 hh θ ω t) * V
            ≤ (R θ - L θ)^2 * (hi X0 X1 hh θ t - up k X0 X1 hh θ ω t) :=
              mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) h2) hV.2.le
          _ ≤ (R θ - L θ)^2 * (R θ - L θ) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = (R θ - L θ)^3 := by ring
      have := lip.trans (mul_le_mul_of_nonneg_left le (mul_nonneg (Nat.cast_nonneg _) Q10))
      show beta v k _ ≤ beta v k _ + k * Q1 * (R θ - L θ)^3
      linarith
    · obtain ⟨a, b⟩ := lo_hi_out (hh := hh) (θ := θ) c
      have e : bidv k X0 X1 hh θ ω t V = up k X0 X1 hh θ ω t := by
        unfold bidv; rw [a, b]; ring
      rw [e]; exact le_add_of_nonneg_right (C0 θ)
  have vt := hv.pos t ht
  -- win probability
  have eW : (G.W σ2 τ i t).toReal = ∫ θ, wsh k (L θ) (R θ) ∂τ := by
    have mw : Measurable (fun θ => ENNReal.ofReal (wsh k (L θ) (R θ))) :=
      (wsh_cont.measurable.comp (m1.prodMk m2)).ennreal_ofReal
    have e : G.W σ2 τ i t = ∫⁻ θ, ENNReal.ofReal (wsh k (L θ) (R θ)) ∂τ := by
      rw [W_eq hv hk w G hB i ht]
      have h2 : AEMeasurable (fun s : ℝ × ℝ => ENNReal.ofReal (wsh k (L s.1) (R s.1))) (τ.prod τ) :=
        (mw.comp measurable_fst).aemeasurable
      rw [show (σ2 : Measure (ℝ × ℝ)) = τ.prod τ from rfl]
      refine (lintegral_prod _ h2).trans ?_
      simp only [lintegral_const, measure_univ, mul_one]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal iw (Eventually.of_forall (fun θ => (bnd θ).1)),
      ENNReal.toReal_ofReal (integral_nonneg (fun θ => (bnd θ).1))]
  -- payment
  set P : ℝ → ℝ := fun θ => bbar v k (L θ) (R θ) * wsh k (L θ) (R θ) + C θ * wsh k (L θ) (R θ)
    with hP
  have iP : Integrable P τ := ibw.add iCw
  have P0 : ∀ θ, 0 ≤ P θ := fun θ =>
    add_nonneg (mul_nonneg (bnd θ).2.2 (bnd θ).1) (mul_nonneg (C0 θ) (bnd θ).1)
  have ePay : G.Pay σ2 τ i t ≤ ENNReal.ofReal (∫ θ, P θ ∂τ) := by
    refine (Pay_le hv hk w G hB i ht C C0 hbid).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal iP (Eventually.of_forall P0)]
    have mf : Measurable (fun s : ℝ × ℝ => ENNReal.ofReal
        ((bb v k (up k X0 X1 hh s.1 s.2 t) + C s.1) * wsh k (L s.1) (R s.1))) := by
      have b := (bidv_m (X0 := X0) (X1 := X1) (hh := hh) (k := k) (α := ℝ × ℝ) (θ := Prod.fst)
        (w := Prod.snd) (t := fun _ => t) (V := fun _ => 0) measurable_fst measurable_snd
        measurable_const measurable_const).2.2.1
      exact ((((bb_m hv hk).comp b).add (mC.comp measurable_fst)).mul
        ((wsh_cont.measurable.comp (m1.prodMk m2)).comp measurable_fst)).ennreal_ofReal
    rw [show (σ2 : Measure (ℝ × ℝ)) = τ.prod τ from rfl]
    refine (lintegral_prod _ mf.aemeasurable).le.trans (le_of_eq (lintegral_congr (fun θ => ?_)))
    obtain ⟨l0, lh, h1⟩ := LR θ
    have mU : Measurable (fun z => bb v k (U k (L θ) (R θ) z)) := by
      refine (bb_m hv hk).comp ?_
      unfold U; fun_prop
    have iU : Integrable (fun z => bb v k (U k (L θ) (R θ) z)) τ := by
      have T1 : R θ ∈ Ioo (0:ℝ) 1 := ⟨l0.trans_le lh, h1⟩
      refine integrable_bdd mU (bb v k (R θ)) ?_
      filter_upwards [τ_ae_mem] with z hz
      have u := U_mem hk l0.le lh hz.1.le hz.2.le
      have uI : U k (L θ) (R θ) z ∈ Ioo (0:ℝ) 1 := ⟨l0.trans_le u.1, u.2.trans_lt h1⟩
      rw [Real.norm_of_nonneg (bb_nonneg hv _), bb_eq uI, bb_eq T1]
      exact (hv.beta_strict hk).monotoneOn uI T1 u.2
    have iU' : Integrable (fun z => (bb v k (U k (L θ) (R θ) z) + C θ) * wsh k (L θ) (R θ)) τ :=
      (iU.add (integrable_const _)).mul_const _
    unfold up
    show ∫⁻ z, ENNReal.ofReal ((bb v k (U k (L θ) (R θ) z) + C θ) * wsh k (L θ) (R θ)) ∂τ
      = ENNReal.ofReal (P θ)
    rw [← ofReal_integral_eq_lintegral_ofReal iU' (Eventually.of_forall (fun z =>
      mul_nonneg (add_nonneg (bb_nonneg hv _) (C0 θ)) (bnd θ).1)), integral_mul_const,
      integral_add iU (integrable_const _), integral_const]
    simp only [probReal_univ, one_smul]
    simp only [hP]
    unfold bbar
    rw [add_mul]
  have fin : G.Pay σ2 τ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ePay
  refine ⟨fin, ?_⟩
  have pR : (G.Pay σ2 τ i t).toReal ≤ ∫ θ, P θ ∂τ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top ePay
    rwa [ENNReal.toReal_ofReal (integral_nonneg P0)] at this
  set Wt := t^k * (v t - bb v k t) with hWt
  have iD : Integrable (fun θ => Dc v k (L θ) (R θ) t - C θ) τ := by
    have : (fun θ => Dc v k (L θ) (R θ) t - C θ) = fun θ =>
        (v t * wsh k (L θ) (R θ) - bbar v k (L θ) (R θ) * wsh k (L θ) (R θ)) - Wt - C θ := by
      funext θ; unfold Dc; rw [← hWt]; ring
    rw [this]
    exact (((iw.const_mul _).sub ibw).sub (integrable_const _)).sub iC
  have key : Wt + ∫ θ, (Dc v k (L θ) (R θ) t - C θ) ∂τ
      ≤ v t * (∫ θ, wsh k (L θ) (R θ) ∂τ) - ∫ θ, P θ ∂τ := by
    have e1 : Wt + ∫ θ, (Dc v k (L θ) (R θ) t - C θ) ∂τ
        = ∫ θ, (Wt + (Dc v k (L θ) (R θ) t - C θ)) ∂τ := by
      rw [integral_add (integrable_const _) iD, integral_const]
      simp only [probReal_univ, one_smul]
    rw [e1, ← integral_const_mul, ← integral_sub (iw.const_mul _) iP]
    refine integral_mono ((integrable_const _).add iD) ((iw.const_mul _).sub iP) (fun θ => ?_)
    have : C θ * wsh k (L θ) (R θ) ≤ C θ := mul_le_of_le_one_right (C0 θ) (bnd θ).2.1
    show Wt + (Dc v k (L θ) (R θ) t - C θ) ≤ v t * wsh k (L θ) (R θ) - P θ
    simp only [hP, Dc, ← hWt]
    linarith only [this, show wsh k (L θ) (R θ) * (v t - bbar v k (L θ) (R θ))
      = v t * wsh k (L θ) (R θ) - bbar v k (L θ) (R θ) * wsh k (L θ) (R θ) by ring]
  have avg' : 0 ≤ ∫ θ, (Dc v k (L θ) (R θ) t - C θ) ∂τ := avg
  rw [eW]
  linarith only [key, avg', pR]

end onewindow

/-! ## 7. The average over the offset of the grid -/

/-- A function of `fract (c - θ)`, averaged over `θ`, is its average. -/
lemma int_fract (F : ℝ → ℝ) (c : ℝ) :
    ∫ θ, F (Int.fract (c - θ)) ∂τ = ∫ x in (0:ℝ)..1, F x := by
  have e1 : ∫ θ, F (Int.fract (c - θ)) ∂τ = ∫ θ in (0:ℝ)..1, F (Int.fract (c - θ)) := by
    unfold τ
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [e1, intervalIntegral.integral_comp_sub_left (f := fun x => F (Int.fract x)), sub_zero]
  have per : Function.Periodic (fun x => F (Int.fract x)) 1 := fun x => by
    show F (Int.fract (x+1)) = F (Int.fract x)
    rw [Int.fract_add_one]
  have h := per.intervalIntegral_add_eq (c-1) 0
  rw [zero_add, sub_add_cancel] at h
  rw [h]
  refine intervalIntegral.integral_congr_ae ?_
  have ne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := Measure.ae_ne volume 1
  filter_upwards [ne] with x hx hI
  rw [uIoc_of_le zero_le_one] at hI
  show F (Int.fract x) = F x
  rw [Int.fract_eq_self.2 ⟨hI.1.le, lt_of_le_of_ne hI.2 hx⟩]

/-- The averaged surplus is nonnegative once every cell obeys the exact inequality and the
logarithmic mesh `hh` is small. -/
lemma average (hv : Law v) (hk : 1 ≤ k) (w : Win X0 X1 hh) {t c1 c2 Q1 : ℝ} (Q10 : 0 ≤ Q1)
    (c20 : 0 ≤ c2) (ht : t ∈ Ioo (0:ℝ) 1)
    (cell : ∀ al ga, X0 ≤ al → al < ga → ga ≤ X1 → al ≤ t → t ≤ ga →
      c1 * (ga - al)^2 + c2 * ((t - al) * (ga - t)) ≤ Dc v k al ga t - k * Q1 * (ga - al)^3)
    (small : 0 ≤ min (c1 * Real.exp (-hh) ^ 2) (c1 * Real.exp hh ^ 2)
      + c2 * Real.exp (-hh) ^ 2 / 6) :
    0 ≤ ∫ θ, (Dc v k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) t
      - k * Q1 * (hi X0 X1 hh θ t - lo X0 X1 hh θ t)^3) ∂τ := by
  by_cases tw : t ∈ Ioo X0 X1
  swap
  · have z : ∀ θ, Dc v k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) t
        - k * Q1 * (hi X0 X1 hh θ t - lo X0 X1 hh θ t)^3 = 0 := by
      intro θ
      obtain ⟨a, b⟩ := lo_hi_out (hh := hh) (θ := θ) tw
      have e1 : wsh k t t = t^k := wsh_self k t
      have e2 : bbar v k t t = bb v k t := by
        unfold bbar
        have : ∀ z, U k t t z = t := fun z => U_self hk ht.1.le
        simp only [this, integral_const, probReal_univ, one_smul]
      rw [a, b]; unfold Dc; rw [e1, e2]; ring
    simp only [z, integral_zero, le_refl]
  set z := Gl X0 X1 t with hz
  set M := sigd X0 X1 z with hM
  have M0 : 0 < M := sigd_pos w.X01 z
  set m0 := min (c1 * Real.exp (-hh) ^ 2) (c1 * Real.exp hh ^ 2) with hm0
  set c3 := c2 * Real.exp (-hh) ^ 2 with hc3
  have c30 : 0 ≤ c3 := mul_nonneg c20 (sq_nonneg _)
  set F : ℝ → ℝ := fun q => (M*hh)^2 * (m0 + c3 * (q * (1-q))) with hF
  have le : ∀ θ, F (Int.fract (z/hh - θ)) ≤ Dc v k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) t
      - k * Q1 * (hi X0 X1 hh θ t - lo X0 X1 hh θ t)^3 := by
    intro θ
    set q := Int.fract (z/hh - θ) with hq
    have q0 : 0 ≤ q := Int.fract_nonneg _
    have q1 : q < 1 := Int.fract_lt_one _
    obtain ⟨a, b, c, d, e⟩ := lo_hi_in w (θ := θ) tw
    have h0 := w.hpos
    have el : lo X0 X1 hh θ t = sig X0 X1 (z - q*hh) := by
      unfold lo
      rw [if_pos tw, ← hz]
      congr 1
      have : (⌊z/hh - θ⌋ : ℝ) = z/hh - θ - q := by rw [hq, Int.fract]; ring
      rw [this]; field_simp; ring
    have eh : hi X0 X1 hh θ t = sig X0 X1 (z - q*hh + hh) := by
      unfold hi
      rw [if_pos tw, ← hz]
      congr 1
      have : (⌊z/hh - θ⌋ : ℝ) = z/hh - θ - q := by rw [hq, Int.fract]; ring
      rw [this]; field_simp; ring
    have et : t = sig X0 X1 z := (sig_Gl w.X01 tw).symm
    have qh0 : 0 ≤ q*hh := mul_nonneg q0 h0.le
    have qh1 : q*hh ≤ hh := mul_le_of_le_one_left h0.le q1.le
    have i1 := sig_incr w.X01 (z := z) (h := hh) (a := z - q*hh) (b := z - q*hh + hh)
      (by linarith) (by linarith) (by linarith)
    have i2 := sig_incr w.X01 (z := z) (h := hh) (a := z - q*hh) (b := z)
      (by linarith) (by linarith) (by linarith)
    have i3 := sig_incr w.X01 (z := z) (h := hh) (a := z) (b := z - q*hh + hh)
      (by linarith) (by linarith) (by linarith)
    rw [← el, ← eh, ← hM, show z - q*hh + hh - (z - q*hh) = hh by ring] at i1
    rw [← el, ← et, ← hM, show z - (z - q*hh) = q*hh by ring] at i2
    rw [← eh, ← et, ← hM, show z - q*hh + hh - z = (1-q)*hh by ring] at i3
    have C := cell (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) a.le e d.le b c.le
    refine le_trans ?_ C
    set ℓ := hi X0 X1 hh θ t - lo X0 X1 hh θ t with hℓ
    set Em := Real.exp (-hh) with hEm
    set Ep := Real.exp hh with hEp
    have Em0 : 0 < Em := Real.exp_pos _
    have low : 0 ≤ M * Em * hh := mul_nonneg (mul_nonneg M0.le Em0.le) h0.le
    have l1 : M * Em * hh ≤ ℓ := i1.1
    have l2 : ℓ ≤ M * Ep * hh := i1.2
    have A : (M*hh)^2 * m0 ≤ c1 * ℓ^2 := by
      rcases le_or_gt 0 c1 with s | s
      · calc (M*hh)^2 * m0 ≤ (M*hh)^2 * (c1 * Em^2) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
          _ = c1 * (M*Em*hh)^2 := by ring
          _ ≤ c1 * ℓ^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low l1 2) s
      · calc (M*hh)^2 * m0 ≤ (M*hh)^2 * (c1 * Ep^2) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
          _ = c1 * (M*Ep*hh)^2 := by ring
          _ ≤ c1 * ℓ^2 := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (low.trans l1) l2 2) s.le
    have B : (M*hh)^2 * (c3 * (q * (1-q)))
        ≤ c2 * ((t - lo X0 X1 hh θ t) * (hi X0 X1 hh θ t - t)) := by
      have h1 : M * Em * (q*hh) ≤ t - lo X0 X1 hh θ t := i2.1
      have h2 : M * Em * ((1-q)*hh) ≤ hi X0 X1 hh θ t - t := i3.1
      have n1 : 0 ≤ M * Em * (q*hh) := mul_nonneg (mul_nonneg M0.le Em0.le) qh0
      have n2 : 0 ≤ M * Em * ((1-q)*hh) :=
        mul_nonneg (mul_nonneg M0.le Em0.le) (mul_nonneg (by linarith) h0.le)
      calc (M*hh)^2 * (c3 * (q * (1-q))) = c2 * ((M * Em * (q*hh)) * (M * Em * ((1-q)*hh))) := by
            rw [hc3]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 n2 (n1.trans h1)) c20
    show (M*hh)^2 * (m0 + c3 * (q * (1-q))) ≤ _
    rw [mul_add]
    exact add_le_add A B
  have iF : Integrable (fun θ => F (Int.fract (z/hh - θ))) τ := by
    refine integrable_bdd ?_ ((M*hh)^2 * (|m0| + c3)) (Eventually.of_forall (fun θ => ?_))
    · have : Measurable (fun θ : ℝ => Int.fract (z/hh - θ)) :=
        measurable_fract.comp (measurable_id.const_sub _)
      simp only [hF]; fun_prop
    · have q0 : 0 ≤ Int.fract (z/hh - θ) := Int.fract_nonneg _
      have q1 : Int.fract (z/hh - θ) < 1 := Int.fract_lt_one _
      set q := Int.fract (z/hh - θ)
      have p0 : 0 ≤ q*(1-q) := mul_nonneg q0 (by linarith)
      have p1 : q*(1-q) ≤ 1 := mul_le_one₀ q1.le (by linarith) (by linarith)
      simp only [hF]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (M*hh))]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
        (sq_nonneg _)
      rw [abs_of_nonneg (mul_nonneg c30 p0)]
      exact mul_le_of_le_one_right c30 p1
  have iG : Integrable (fun θ => Dc v k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) t
      - k * Q1 * (hi X0 X1 hh θ t - lo X0 X1 hh θ t)^3) τ := by
    obtain ⟨m1, m2, iw, ibw, _⟩ := cells hv hk w ht
    have : (fun θ => Dc v k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) t
        - k * Q1 * (hi X0 X1 hh θ t - lo X0 X1 hh θ t)^3) = fun θ =>
        (v t * wsh k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t)
          - bbar v k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t)
              * wsh k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t))
          - t^k * (v t - bb v k t)
          - k * Q1 * (hi X0 X1 hh θ t - lo X0 X1 hh θ t)^3 := by
      funext θ; unfold Dc; ring
    rw [this]
    refine (((iw.const_mul _).sub ibw).sub (integrable_const _)).sub ?_
    refine integrable_bdd (((m2.sub m1).pow_const 3).const_mul _) (k*Q1)
      (Eventually.of_forall (fun θ => ?_))
    obtain ⟨l0, lh, h1⟩ := lo_hi_01 w (θ := θ) ht
    have p0 : 0 ≤ (hi X0 X1 hh θ t - lo X0 X1 hh θ t)^3 := pow_nonneg (sub_nonneg.2 lh) _
    have kq : 0 ≤ (k:ℝ) * Q1 := mul_nonneg (Nat.cast_nonneg _) Q10
    rw [Real.norm_of_nonneg (mul_nonneg kq p0)]
    exact mul_le_of_le_one_right kq (pow_le_one₀ (sub_nonneg.2 lh) (by linarith))
  refine le_trans ?_ (integral_mono iF iG le)
  rw [int_fract]
  have e : ∫ x in (0:ℝ)..1, F x = (M*hh)^2 * (m0 + c3/6) := by
    have d : ∀ x : ℝ, HasDerivAt (fun x => (M*hh)^2 * (m0 * x + c3 * (x^2/2 - x^3/3))) (F x) x := by
      intro x
      have h := (((hasDerivAt_id x).const_mul m0).add ((((hasDerivAt_pow 2 x).div_const 2).sub
        ((hasDerivAt_pow 3 x).div_const 3)).const_mul c3)).const_mul ((M*hh)^2)
      refine h.congr_deriv ?_
      simp only [hF]; push_cast; ring
    have cF : Continuous F := by simp only [hF]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (cF.intervalIntegrable _ _)]
    ring
  rw [e]
  exact mul_nonneg (sq_nonneg _) small

end B88

/-! ## 8. Theorem 2 -/

namespace B88
open B73

variable {v : ℝ → ℝ} {k : ℕ}

/-- The window: its ends and the mesh of the logarithmic grid, such that every cell obeys the
exact inequality and the average over the offset is nonnegative. -/
lemma window (hv : Law v) (hk : 1 ≤ k) {t0 p : ℝ} (ht0 : t0 ∈ Ioo (0:ℝ) 1)
    (hd : HasStrictDerivAt v p t0) (hlt : p * t0 < v t0 - beta v k t0) :
    ∃ X0 X1 hh Q1 : ℝ, Win X0 X1 hh ∧ 0 ≤ Q1 ∧ (∀ r ∈ Icc X0 X1, gq v k r ≤ Q1) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ ∫ θ, (Dc v k (lo X0 X1 hh θ t) (hi X0 X1 hh θ t) t
        - k * Q1 * (hi X0 X1 hh θ t - lo X0 X1 hh θ t)^3) ∂τ := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith
  have T0 := ht0.1
  set g0 := gq v k t0 with hg0
  have pg : p < g0 := by
    rw [hg0, gq, lt_div_iff₀ T0]; exact hlt
  have strict : ∀ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ x y : ℝ, |x - t0| < δ → |y - t0| < δ →
      |v y - v x - (y - x) * p| ≤ c * |y - x| := by
    intro c c0
    have h := (hd.hasStrictFDerivAt.isLittleO).def c0
    rw [Metric.eventually_nhds_iff] at h
    obtain ⟨δ, δ0, h⟩ := h
    refine ⟨δ, δ0, fun x y hx hy => ?_⟩
    have : dist ((y, x) : ℝ × ℝ) (t0, t0) < δ := by
      rw [Prod.dist_eq]; exact max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq])
    have h' := h this
    simpa [Real.norm_eq_abs] using h'
  have p0 : 0 ≤ p := by
    by_contra neg
    push Not at neg
    obtain ⟨δ, δ0, h⟩ := strict (-p/2) (by linarith)
    set s := min (δ/2) ((1-t0)/2) with hs
    have s0 : 0 < s := lt_min (by linarith) (by linarith [ht0.2])
    have s1 : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have s2 : s ≤ (1-t0)/2 := min_le_right _ _
    have h' := h t0 (t0+s) (by simpa using δ0) (by
      rw [add_sub_cancel_left, abs_of_pos s0]; exact s1)
    have mono : v t0 < v (t0+s) :=
      hv.mono ht0 ⟨by linarith, by linarith [ht0.2]⟩ (by linarith)
    rw [show t0 + s - t0 = s by ring, abs_of_pos s0] at h'
    have := (abs_le.1 h').2
    nlinarith [mul_neg_of_pos_of_neg s0 neg]
  have g00 : 0 < g0 := p0.trans_lt pg
  set β0 : ℝ := k*(2*k+1)/12 with hβ0
  have β00 : 0 ≤ β0 := by rw [hβ0]; positivity
  set Fs : ℝ := t0^(k-1) * (k * (g0 - 2*p)) / 12 with hFs
  set Gs : ℝ := p * k * t0^(k-1) / 2 with hGs
  have S0 : 0 < Fs + Gs/6 := by
    have : Fs + Gs/6 = t0^(k-1) * (k * (g0 - p)) / 12 := by rw [hFs, hGs]; ring
    rw [this]
    exact div_pos (mul_pos (pow_pos T0 _) (mul_pos k0 (sub_pos.2 pg))) (by norm_num)
  set m : ℝ := (Fs + Gs/6)/4 with hm
  have m0 : 0 < m := by rw [hm]; linarith
  set Φ : ℝ × ℝ × ℝ → ℝ := fun q =>
    q.2.1^(k-1) * (q.2.1 * k * ((((k:ℝ)+1)*(g0-q.1) - (p+q.1))/(t0+q.1))/6 - (β0+q.1)*(g0+q.1))
      - (p+q.1 - max (p-q.1) 0) * k * q.2.2^(k-1) - k*(g0+q.1)*(2*q.1) with hΦ
  set Ψ : ℝ × ℝ × ℝ → ℝ := fun q => max (p-q.1) 0 * k * q.2.1^(k-1) / 2 with hΨ
  have c1 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1) (0, t0, t0) := continuous_fst.continuousAt
  have c2 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) (0, t0, t0) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have c3 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2) (0, t0, t0) :=
    (continuous_snd.comp continuous_snd).continuousAt
  have cΦ : ContinuousAt Φ (0, t0, t0) := by
    have den : ContinuousAt (fun q : ℝ × ℝ × ℝ =>
        (((k:ℝ)+1)*(g0-q.1) - (p+q.1))/(t0+q.1)) (0, t0, t0) :=
      ContinuousAt.div₀ (((continuousAt_const.sub c1).const_smul ((k:ℝ)+1)).sub
        (continuousAt_const.add c1)) (continuousAt_const.add c1) (by simpa using T0.ne')
    exact (((c2.pow _).mul ((((c2.mul continuousAt_const).mul den).div_const 6).sub
        ((continuousAt_const.add c1).mul (continuousAt_const.add c1)))).sub
      ((((continuousAt_const.add c1).sub ((continuousAt_const.sub c1).max
        continuousAt_const)).mul continuousAt_const).mul (c3.pow _))).sub
      ((continuousAt_const.mul (continuousAt_const.add c1)).mul (continuousAt_const.mul c1))
  have cΨ : ContinuousAt Ψ (0, t0, t0) :=
    ((((continuousAt_const.sub c1).max continuousAt_const).mul continuousAt_const).mul
      (c2.pow _)).div_const 2
  have vΦ : Φ (0, t0, t0) = Fs := by
    simp only [hΦ, hFs, hβ0, sub_zero, add_zero, mul_zero, max_eq_left p0, sub_self, zero_mul]
    have := T0.ne'
    field_simp
    ring
  have vΨ : Ψ (0, t0, t0) = Gs := by
    simp only [hΨ, hGs, sub_zero, max_eq_left p0]
  have ev : ∀ᶠ q in 𝓝 ((0:ℝ), t0, t0), Fs - m < Φ q ∧ Gs - m < Ψ q :=
    (cΦ.eventually (lt_mem_nhds (by rw [vΦ]; linarith))).and
      (cΨ.eventually (lt_mem_nhds (by rw [vΨ]; linarith)))
  rw [Metric.eventually_nhds_iff] at ev
  obtain ⟨δ1, δ10, ev⟩ := ev
  set e := min (δ1/2) ((g0-p)/4) with he
  have e0 : 0 < e := lt_min (by linarith) (by linarith)
  have eδ : e < δ1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have eg : e ≤ (g0-p)/4 := min_le_right _ _
  obtain ⟨x0, x00, hx0⟩ := cell_const hk e0
  obtain ⟨δ2, δ20, hs⟩ := strict e e0
  have cg : ContinuousAt (gq v k) t0 := by
    have n := Ioo_mem_nhds ht0.1 ht0.2
    exact ContinuousAt.div₀ ((hv.cont.continuousAt n).sub ((hv.beta_cont hk).continuousAt n))
      continuousAt_id T0.ne'
  obtain ⟨δ3, δ30, hg⟩ := Metric.continuousAt_iff.1 cg e e0
  set r := min e (min (δ2/2) (min (δ3/2) (min (t0/2) (min ((1-t0)/2) (x0*t0/4))))) with hr
  have r0 : 0 < r := lt_min e0 (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
    (lt_min (by linarith [ht0.2]) (div_pos (mul_pos x00 T0) (by norm_num))))))
  have re : r ≤ e := min_le_left _ _
  have r2 : r ≤ δ2/2 := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r ≤ δ3/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have r4 : r ≤ t0/2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have r5 : r ≤ (1-t0)/2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have r6 : r ≤ x0*t0/4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  set X0 := t0 - r with hX0
  set X1 := t0 + r with hX1
  set c1' := Fs - m with hc1
  set c2' := max (Gs - m) 0 with hc2
  have pos : 0 < c1' + c2'/6 := by
    have : Gs - m ≤ c2' := le_max_left _ _
    rw [hc1]; linarith
  have sm : ∃ hh > (0:ℝ), 0 ≤ min (c1' * Real.exp (-hh) ^ 2) (c1' * Real.exp hh ^ 2)
      + c2' * Real.exp (-hh) ^ 2 / 6 := by
    set f : ℝ → ℝ := fun hh => min (c1' * Real.exp (-hh) ^ 2) (c1' * Real.exp hh ^ 2)
      + c2' * Real.exp (-hh) ^ 2 / 6 with hf
    have cf : Continuous f := by simp only [hf]; fun_prop
    have f0 : 0 < f 0 := by
      simp only [hf, neg_zero, Real.exp_zero, one_pow, mul_one, min_self]; exact pos
    have h := cf.continuousAt.eventually (lt_mem_nhds f0)
    rw [Metric.eventually_nhds_iff] at h
    obtain ⟨δ, δ0, h⟩ := h
    refine ⟨δ/2, by linarith, (h (show dist (δ/2) 0 < δ from ?_)).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  obtain ⟨hh, hh0, hsm⟩ := sm
  have w : Win X0 X1 hh := ⟨by linarith, by linarith, by linarith [ht0.2], hh0⟩
  have near : ∀ y, X0 ≤ y → y ≤ X1 → |y - t0| ≤ r := fun y a b =>
    abs_le.2 ⟨by linarith, by linarith⟩
  have Gr : ∀ z ∈ Icc X0 X1, g0 - e ≤ gq v k z ∧ gq v k z ≤ g0 + e := by
    intro z hz
    have h := hg (show dist z t0 < δ3 by
      rw [Real.dist_eq]; exact lt_of_le_of_lt (near z hz.1 hz.2) (by linarith))
    rw [Real.dist_eq, abs_lt] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  set Q1 := g0 + e with hQ1
  have Q10 : 0 ≤ Q1 := by linarith
  refine ⟨X0, X1, hh, Q1, w, Q10, fun z hz => (Gr z hz).2, fun t ht => ?_⟩
  refine average hv hk w Q10 (le_max_right _ _ : 0 ≤ c2') ht ?_ hsm
  intro al ga a b c d f
  set p1 := max (p - e) 0 with hp1
  have p10 : 0 ≤ p1 := le_max_right _ _
  have p1P : p1 ≤ p + e := max_le (by linarith) (by linarith)
  have PQ : p + e ≤ ((k:ℝ)+1)*(g0 - e) := by
    have h1 : ((k:ℝ)+2)*e ≤ ((k:ℝ)+2)*(g0/4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ((k:ℝ)+2)*(g0/4) ≤ (k:ℝ)*g0 := by
      have := mul_nonneg (show (0:ℝ) ≤ 3*k - 2 by linarith) g00.le
      linarith only [this]
    have : ((k:ℝ)+1)*(g0 - e) = (p+e) + ((g0 - p) + ((k:ℝ)*g0 - ((k:ℝ)+2)*e)) := by ring
    rw [this]; linarith
  have L : ∀ x y, X0 ≤ x → x ≤ y → y ≤ X1 → p1*(y-x) ≤ v y - v x ∧ v y - v x ≤ (p+e)*(y-x) := by
    intro x y hx xy hy
    have h := hs x y (lt_of_le_of_lt (near x hx (xy.trans hy)) (by linarith))
      (lt_of_le_of_lt (near y (hx.trans xy) hy) (by linarith))
    rw [abs_of_nonneg (sub_nonneg.2 xy), abs_le] at h
    have mono : v x ≤ v y := hv.mono.monotoneOn
      ⟨w.X0pos.trans_le hx, (xy.trans hy).trans_lt w.X1lt⟩
      ⟨w.X0pos.trans_le (hx.trans xy), hy.trans_lt w.X1lt⟩ xy
    constructor
    · rw [hp1]
      rcases max_cases (p-e) 0 with ⟨u, _⟩ | ⟨u, _⟩ <;> rw [u]
      · linarith only [h.1]
      · linarith only [mono]
    · linarith only [h.2]
  have alpos : 0 < al := w.X0pos.trans_le a
  have len : ga - al ≤ 2*r := by rw [hX0] at a; rw [hX1] at c; linarith
  have xs : ga - al ≤ x0 * al := by
    have : t0/2 ≤ al := by rw [hX0] at a; linarith
    have := mul_le_mul_of_nonneg_left this x00.le
    linarith
  have main := cell_bound (v := v) (k := k) hv hk (Y0 := X0) (Y1 := X1) (al := al) (ga := ga)
    (t := t) (p1 := p1) (P := p+e) (Q := g0-e) (Q1 := Q1) (x0 := x0) (β := β0+e) w.X0pos w.X1lt
    a c b ⟨d, f⟩ p10 p1P Q10 PQ (by linarith) L Gr xs (by
      intro x hx; exact hx0 x hx)
  have q := ev (show dist ((e, al, ga) : ℝ × ℝ × ℝ) (0, t0, t0) < δ1 by
    have h1 : |al - t0| < δ1 :=
      lt_of_le_of_lt (near al a (b.le.trans c)) (lt_of_le_of_lt re eδ)
    have h2 : |ga - t0| < δ1 :=
      lt_of_le_of_lt (near ga (a.trans b.le) c) (lt_of_le_of_lt re eδ)
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq]))
    rw [Real.dist_eq, sub_zero, abs_of_pos e0]; exact eδ)
  obtain ⟨qΦ, qΨ⟩ := q
  simp only [hΦ] at qΦ
  simp only [hΨ, ← hp1] at qΨ
  set ℓ := ga - al with hℓ
  have ℓ0 : 0 ≤ ℓ := by rw [hℓ]; linarith
  have KK : (((k:ℝ)+1)*(g0-e) - (p+e))/(t0+e) ≤ (((k:ℝ)+1)*(g0-e) - (p+e))/X1 := by
    have X10 : 0 < X1 := by rw [hX1]; linarith
    exact div_le_div_of_nonneg_left (by linarith) X10 (by rw [hX1]; linarith)
  have A : c1' + k*Q1*(2*e) ≤ al^(k-1) * (al * k * ((((k:ℝ)+1)*(g0-e) - (p+e))/X1)/6
      - (β0+e)*Q1) - (p+e - p1) * k * ga^(k-1) := by
    have mono : al^(k-1) * (al * k * ((((k:ℝ)+1)*(g0-e) - (p+e))/(t0+e))/6 - (β0+e)*Q1)
        ≤ al^(k-1) * (al * k * ((((k:ℝ)+1)*(g0-e) - (p+e))/X1)/6 - (β0+e)*Q1) := by
      refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (pow_nonneg alpos.le _)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left KK (mul_nonneg alpos.le k0.le)) (by norm_num)
    rw [← hQ1, ← hp1] at qΦ
    linarith only [qΦ, mono]
  have B : c2' ≤ p1 * k * al^(k-1) / 2 :=
    max_le qΨ.le (div_nonneg (mul_nonneg (mul_nonneg p10 k0.le) (pow_nonneg alpos.le _))
      (by norm_num))
  have C : k*Q1*ℓ^3 ≤ ℓ^2 * (k*Q1*(2*e)) := by
    have : ℓ ≤ 2*e := len.trans (by linarith)
    have := mul_le_mul_of_nonneg_left this
      (mul_nonneg (sq_nonneg ℓ) (mul_nonneg k0.le Q10))
    linarith only [this]
  have D : 0 ≤ (t-al)*(ga-t) := mul_nonneg (by linarith) (by linarith)
  have A' := mul_le_mul_of_nonneg_left A (sq_nonneg ℓ)
  have B' := mul_le_mul_of_nonneg_right B D
  linarith only [main, A', B', C]

/-- **Theorem 2.** `N = k+1 ≥ 2` identical bidders, values `v` positive, strictly
increasing and continuous on `(0,1)`.  If `v` has a strict derivative `p` at one point `t0` with
`t0 p < R(t0) = v(t0) - β(t0)`, there are bids `B` (a public offset and public draw, a private
draw of each bidder) such that for **every tie rule** the play has no ties, no bidder gains by any
fixed bid or by any actual deviation, and a set of types of length `X1 - X0 > 0` does not bid
`β(type)`. -/
theorem theorem_two (hv : Law v) (hk : 1 ≤ k) {t0 p : ℝ} (ht0 : t0 ∈ Ioo (0:ℝ) 1)
    (hd : HasStrictDerivAt v p t0) (hlt : p * t0 < v t0 - beta v k t0) :
    ∃ X0 X1 : ℝ, 0 < X0 ∧ X0 < X1 ∧ X1 < 1 ∧
    ∃ B : Fin (k+1) → (ℝ × ℝ) × (ℝ × ℝ) → ℝ, (∀ i, Measurable (B i)) ∧ (∀ i y, 0 ≤ B i y) ∧
      (∃ G : Play k (ℝ × ℝ) ℝ, G.B = B) ∧
      ∀ G : Play k (ℝ × ℝ) ℝ, G.B = B →
        (∀ᵐ ω ∂(μ σ2 τ k), ∀ i j, i ≠ j → G.b i ω ≠ G.b j ω) ∧
        (∀ i d, (μ σ2 τ k) {ω | G.M hk i ω = d} = 0) ∧
        (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, ∀ d : ℝ,
          ENNReal.ofReal ((v t - d) * B81N.H σ2 τ hk G i d) + G.Pay σ2 τ i t
            ≤ ENNReal.ofReal (v t) * G.W σ2 τ i t) ∧
        (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, ∀ d : ℝ, 0 ≤ d → ∀ G1 : Play k (ℝ × ℝ) ℝ,
          (∀ y, G1.B i y = d) → (∀ j, j ≠ i → G1.B j = G.B j) →
          ENNReal.ofReal (v t) * G1.W σ2 τ i t + G.Pay σ2 τ i t
            ≤ G1.Pay σ2 τ i t + ENNReal.ofReal (v t) * G.W σ2 τ i t) ∧
        (∀ i, ∀ᵐ ω ∂(μ σ2 τ k), (ω.2 i).1 ∈ Ioo X0 X1 → G.b i ω ≠ beta v k (ω.2 i).1) ∧
        (∀ i, ENNReal.ofReal (X1 - X0)
          ≤ (μ σ2 τ k) {ω | G.b i ω ≠ beta v k (ω.2 i).1}) := by
  obtain ⟨X0, X1, hh, Q1, w, Q10, Gr, avg⟩ := window hv hk ht0 hd hlt
  refine ⟨X0, X1, w.X0pos, w.X01, w.X1lt, ?_⟩
  set B : Fin (k+1) → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun _ y => bid v k X0 X1 hh y with hBd
  have mB : ∀ i, Measurable (B i) := fun _ => bid_m hv hk
  have B0 : ∀ i y, 0 ≤ B i y := fun _ _ => bb_nonneg hv _
  refine ⟨B, mB, B0, ⟨mkPlay B mB B0, rfl⟩, fun G hG => ?_⟩
  have hB : ∀ (i : Fin (k+1)) (y : (ℝ × ℝ) × (ℝ × ℝ)), G.B i y = bid v k X0 X1 hh (y.1, y.2) :=
    fun i y => by rw [hG]
  have noties := no_ties hv hk w G hB
  have atom := M_atomless hv hk w G hB
  have nb := not_beta hv hk w G hB
  have main : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, ∀ d : ℝ,
      G.Pay σ2 τ i t ≠ ∞ ∧
      (v t - d) * B81N.H σ2 τ hk G i d + (G.Pay σ2 τ i t).toReal
        ≤ v t * (G.W σ2 τ i t).toReal ∧
      (G.Pay σ2 τ i t).toReal ≤ v t * (G.W σ2 τ i t).toReal := by
    intro i t ht d
    obtain ⟨fin, u⟩ := earns hv hk w G hB Q10 Gr i ht (avg t ht)
    have fb := fixed_bid hv hk w G hB i ht d
    have Wt : 0 ≤ t^k * (v t - bb v k t) := by
      rw [bb_eq ht]
      exact mul_nonneg (pow_nonneg ht.1.le _) (by linarith [hv.beta_lt hk ht])
    exact ⟨fin, by linarith, by linarith⟩
  have conv : ∀ (a : ℝ) (i : Fin (k+1)) (t : ℝ), t ∈ Ioo (0:ℝ) 1 → G.Pay σ2 τ i t ≠ ∞ →
      a + (G.Pay σ2 τ i t).toReal ≤ v t * (G.W σ2 τ i t).toReal →
      (G.Pay σ2 τ i t).toReal ≤ v t * (G.W σ2 τ i t).toReal →
      ENNReal.ofReal a + G.Pay σ2 τ i t ≤ ENNReal.ofReal (v t) * G.W σ2 τ i t := by
    intro a i t ht fin h1 h2
    have fW : G.W σ2 τ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ2 τ i t)
    have vt := (hv.pos t ht).le
    have e1 : G.Pay σ2 τ i t = ENNReal.ofReal (G.Pay σ2 τ i t).toReal :=
      (ENNReal.ofReal_toReal fin).symm
    have e2 : G.W σ2 τ i t = ENNReal.ofReal (G.W σ2 τ i t).toReal :=
      (ENNReal.ofReal_toReal fW).symm
    rw [e1, e2, ← ENNReal.ofReal_mul vt]
    rcases le_total 0 a with c | c
    · rw [← ENNReal.ofReal_add c ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal h1
    · rw [ENNReal.ofReal_of_nonpos c, zero_add]
      exact ENNReal.ofReal_le_ofReal h2
  refine ⟨noties, atom, fun i t ht d => ?_, fun i t ht d d0 G1 g1 g2 => ?_, nb, fun i => ?_⟩
  · obtain ⟨fin, h1, h2⟩ := main i t ht d
    exact conv _ i t ht fin h1 h2
  · obtain ⟨fin, h1, h2⟩ := main i t ht d
    obtain ⟨HW, PW⟩ := B81N.deviation_bounds σ2 τ G hk i d0 G1 g1 g2 t
    have fW : G.W σ2 τ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ2 τ i t)
    have f1 : G1.W σ2 τ i t ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (G1.W_le_one σ2 τ i t)
    have H0 : 0 ≤ B81N.H σ2 τ hk G i d := measureReal_nonneg
    have W1H : G1.W σ2 τ i t ≤ ENNReal.ofReal (B81N.H σ2 τ hk G i d) := by
      have ms : MeasurableSet {ω : (ℝ × ℝ) × (Fin (k+1) → ℝ × ℝ) | G.M hk i ω ≤ d} :=
        measurableSet_le (G.Mm hk i) measurable_const
      have le : G1.W σ2 τ i t ≤ (μ σ2 τ k) {ω | G.M hk i ω ≤ d} := by
        rw [Play.W, ← lintegral_indicator_one ms]
        refine lintegral_mono (fun ω => ?_)
        by_cases z : G1.q i (upd i t ω) = 0
        · rw [z, ENNReal.ofReal_zero]; exact zero_le
        have mem : G.M hk i ω ≤ d := by
          refine Finset.sup'_le _ _ (fun j hj => ?_)
          have ne := (Finset.mem_erase.1 hj).1
          have h := G1.hqw i _ z j
          have e1 : G1.B i ((upd i t ω).1, (upd i t ω).2 i) = d := g1 _
          have e2 : (upd i t ω).2 j = ω.2 j := by simp [upd, Function.update_of_ne ne]
          rw [e1, g2 j ne, e2] at h
          exact h
        rw [indicator_of_mem (show ω ∈ {ω | G.M hk i ω ≤ d} from mem), Pi.one_apply]
        refine ENNReal.ofReal_le_one.2 ?_
        have s := G1.hq1 (upd i t ω)
        rw [← s]
        exact Finset.single_le_sum (f := fun j => G1.q j (upd i t ω))
          (fun j _ => G1.hq0 j _) (Finset.mem_univ i)
      refine le.trans ?_
      have split : {ω : (ℝ × ℝ) × (Fin (k+1) → ℝ × ℝ) | G.M hk i ω ≤ d}
          ⊆ {ω | G.M hk i ω < d} ∪ {ω | G.M hk i ω = d} := fun ω h => by
        rcases lt_or_eq_of_le (show G.M hk i ω ≤ d from h) with c | c
        exacts [Or.inl c, Or.inr c]
      refine (measure_mono split).trans ((measure_union_le _ _).trans ?_)
      rw [atom i d, add_zero, B81N.H, ofReal_measureReal]
    have W1 : G1.W σ2 τ i t = ENNReal.ofReal (B81N.H σ2 τ hk G i d) := le_antisymm W1H HW
    have vt := (hv.pos t ht).le
    have e1 : G.Pay σ2 τ i t = ENNReal.ofReal (G.Pay σ2 τ i t).toReal :=
      (ENNReal.ofReal_toReal fin).symm
    have e2 : G.W σ2 τ i t = ENNReal.ofReal (G.W σ2 τ i t).toReal :=
      (ENNReal.ofReal_toReal fW).symm
    rw [PW, W1, e1, e2, ← ENNReal.ofReal_mul vt, ← ENNReal.ofReal_mul vt,
      ← ENNReal.ofReal_mul d0, ← ENNReal.ofReal_add (mul_nonneg vt H0) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (mul_nonneg d0 H0) (mul_nonneg vt ENNReal.toReal_nonneg)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total d (v t) with c | c
    · linarith only [h1, show (v t - d) * B81N.H σ2 τ hk G i d
        = v t * B81N.H σ2 τ hk G i d - d * B81N.H σ2 τ hk G i d by ring]
    · linarith only [h2, mul_le_mul_of_nonneg_right c H0]
  · have mp : MeasurePreserving (fun ω : (ℝ × ℝ) × (Fin (k+1) → ℝ × ℝ) => (ω.2 i).1)
        (μ σ2 τ k) τ := by
      have a : MeasurePreserving (fun ω : (ℝ × ℝ) × (Fin (k+1) → ℝ × ℝ) => ω.2)
          (μ σ2 τ k) (π τ k) := by unfold μ; exact measurePreserving_snd
      have b := measurePreserving_eval (fun _ : Fin (k+1) => ν τ) i
      have c : MeasurePreserving Prod.fst (ν τ) τ := by unfold ν; exact measurePreserving_fst
      exact c.comp (b.comp a)
    have meas := mp.measure_preimage (measurableSet_Ioo (a := X0) (b := X1)).nullMeasurableSet
    have τw : τ (Ioo X0 X1) = ENNReal.ofReal (X1 - X0) := by
      unfold τ
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo w.X0pos.le w.X1lt.le), Real.volume_Ioo]
    rw [← τw, ← meas]
    refine measure_mono_ae ?_
    filter_upwards [nb i] with ω h c
    exact h c

/-- The play of `theorem_two` also has `Regret 0` in the sense of the model file of B81. -/
lemma regret_zero (hk : 1 ≤ k) (G : Play k (ℝ × ℝ) ℝ)
    (h : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, ∀ d : ℝ,
      ENNReal.ofReal ((v t - d) * B81N.H σ2 τ hk G i d) + G.Pay σ2 τ i t
        ≤ ENNReal.ofReal (v t) * G.W σ2 τ i t) :
    B81N.Regret σ2 τ hk G v (fun _ _ => 0) := by
  intro i
  filter_upwards [τ_ae_mem] with t ht s _
  rw [ENNReal.ofReal_zero, add_zero]
  exact h i t ht _

end B88

/-! ## 9. The `C¹` form and the corollary -/

namespace B88
open B73

variable {v : ℝ → ℝ} {k : ℕ}

/-- A positive `C¹` function with positive derivative on `(0,1)` is a `Law`. -/
lemma law_of_C1 (meas : Measurable v) (pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < v t)
    (c1 : ContDiffOn ℝ 1 v (Ioo 0 1)) (dpos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < deriv v t) : Law v where
  meas := meas
  pos := pos
  cont := c1.continuousOn
  mono := strictMonoOn_of_deriv_pos (convex_Ioo 0 1) c1.continuousOn (fun t ht => by
    rw [interior_Ioo] at ht; exact dpos t ht)

lemma strict_of_C1 (c1 : ContDiffOn ℝ 1 v (Ioo 0 1)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasStrictDerivAt v (deriv v t) t := by
  have h := c1.contDiffAt (Ioo_mem_nhds ht.1 ht.2)
  exact h.hasStrictDerivAt' (h.differentiableAt one_ne_zero).hasDerivAt one_ne_zero

/-- **Corollary** (uniqueness forces the monotonicity). Let `v` be `C¹` with `v' > 0`. Suppose
that every play *without ties* (so the tie rule plays no role) with no regret against any fixed
bid has all bid `β(type)`. Then `(v - β) t^(N-2)` is nondecreasing on `(0,1)`. Hence uniqueness
under any one tie rule implies the monotonicity. -/
theorem corollary (meas : Measurable v) (pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < v t)
    (c1 : ContDiffOn ℝ 1 v (Ioo 0 1)) (dpos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < deriv v t) (hk : 1 ≤ k)
    (unique : ∀ G : Play k (ℝ × ℝ) ℝ,
      (∀ᵐ ω ∂(μ σ2 τ k), ∀ i j, i ≠ j → G.b i ω ≠ G.b j ω) →
      (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, ∀ d : ℝ,
          ENNReal.ofReal ((v t - d) * B81N.H σ2 τ hk G i d) + G.Pay σ2 τ i t
            ≤ ENNReal.ofReal (v t) * G.W σ2 τ i t) →
      ∀ i, ∀ᵐ ω ∂(μ σ2 τ k), G.b i ω = beta v k (ω.2 i).1) :
    MonotoneOn (fun t => (v t - beta v k t) * t^(k-1)) (Ioo 0 1) := by
  have hv := law_of_C1 meas pos c1 dpos
  have key : ∀ t ∈ Ioo (0:ℝ) 1, v t - beta v k t ≤ deriv v t * t := by
    intro t ht
    by_contra c
    push Not at c
    obtain ⟨X0, X1, _, X01, _, B, _, _, ⟨G, hG⟩, h⟩ :=
      theorem_two hv hk ht (strict_of_C1 c1 ht) c
    obtain ⟨noties, _, noreg, _, _, pos'⟩ := h G hG
    have u := unique G noties noreg 0
    have z : (μ σ2 τ k) {ω | G.b 0 ω ≠ beta v k (ω.2 0).1} = 0 := ae_iff.1 u
    have := pos' 0
    rw [z, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    linarith
  have d : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => (v t - beta v k t) * t^(k-1))
      ((deriv v t - k * gq v k t) * t^(k-1) + (v t - beta v k t) * (((k-1 : ℕ) : ℝ) * t^(k-1-1)))
      t := fun t ht =>
    (((strict_of_C1 c1 ht).hasDerivAt).sub (hv.beta_deriv hk ht)).mul (hasDerivAt_pow (k-1) t)
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => ?_)
  have ht' := interior_subset ht
  rw [(d t ht').deriv]
  have t0 := ht'.1
  have h := key t ht'
  have ek : (v t - beta v k t) * (((k-1 : ℕ) : ℝ) * t^(k-1-1))
      = t^(k-1) * (((k:ℝ) - 1) * gq v k t) := by
    rcases Nat.lt_or_ge k 2 with c | c
    · have : k = 1 := by omega
      subst this; simp
    · have e : t^(k-1) = t^(k-1-1) * t := by
        rw [← pow_succ]; congr 1; omega
      rw [e, gq, Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast
      field_simp
  rw [ek]
  have e2 : (deriv v t - k * gq v k t) * t^(k-1) + t^(k-1) * (((k:ℝ) - 1) * gq v k t)
      = t^(k-1) * (deriv v t - gq v k t) := by ring
  rw [e2]
  refine mul_nonneg (pow_nonneg t0.le _) (sub_nonneg.2 ?_)
  rw [gq, div_le_iff₀ t0]; exact h

/-- **Theorem 2** for `C¹` value functions with `v' > 0`. -/
theorem theorem_two_C1 (meas : Measurable v) (pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < v t)
    (c1 : ContDiffOn ℝ 1 v (Ioo 0 1)) (dpos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < deriv v t) (hk : 1 ≤ k)
    (ex : ∃ t ∈ Ioo (0:ℝ) 1, t * deriv v t < v t - beta v k t) :
    ∃ G : Play k (ℝ × ℝ) ℝ,
      (∀ᵐ ω ∂(μ σ2 τ k), ∀ i j, i ≠ j → G.b i ω ≠ G.b j ω) ∧
      (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, ∀ d : ℝ,
          ENNReal.ofReal ((v t - d) * B81N.H σ2 τ hk G i d) + G.Pay σ2 τ i t
            ≤ ENNReal.ofReal (v t) * G.W σ2 τ i t) ∧
      (∀ i, 0 < (μ σ2 τ k) {ω | G.b i ω ≠ beta v k (ω.2 i).1}) := by
  obtain ⟨t0, ht0, h⟩ := ex
  obtain ⟨X0, X1, _, X01, _, B, _, _, ⟨G, hG⟩, H⟩ :=
    theorem_two (law_of_C1 meas pos c1 dpos) hk ht0 (strict_of_C1 c1 ht0) (by rwa [mul_comm])
  obtain ⟨a, _, b, _, _, c⟩ := H G hG
  exact ⟨G, a, b, fun i => lt_of_lt_of_le (ENNReal.ofReal_pos.2 (sub_pos.2 X01)) (c i)⟩

end B88
