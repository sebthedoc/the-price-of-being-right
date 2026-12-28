import Mathlib

/-!
# Which value laws force the equilibrium in a first-price auction under no-regret play

`N = k+1 >= 2` bidders, types uniform on (0,1), value `v t`; any common signal, private randomness and
tie rule, the item is always sold.  The model and the pairing inequality are copied from the file for
the bounded-value distance theorem (namespaces `B73`, `B81N`); the rest is new.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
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


/-- The equilibrium bid. -/
noncomputable def beta (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  k / t^k * ∫ r in Ioo 0 t, r^(k-1) * v r
/-- `beta'`. -/
noncomputable def gg (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := k / t * (v t - beta v k t)

/-- Values: positive, strictly increasing, `v t / t` integrable. -/
structure Inc (v : ℝ → ℝ) : Prop where
  meas : Measurable v
  pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < v t
  strict : StrictMonoOn v (Ioo 0 1)
  divint : IntegrableOn (fun t => v t / t) (Ioo 0 1)

namespace Inc
variable {v : ℝ → ℝ} (hv : Inc v)
include hv
lemma nonneg : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ v t := fun t ht => (hv.pos t ht).le
lemma mono : MonotoneOn v (Ioo 0 1) := hv.strict.monotoneOn
lemma wint {k : ℕ} : IntegrableOn (fun r => r^(k-1) * v r) (Ioo 0 1) := by
  refine Integrable.mono' hv.divint ((measurable_id.pow_const _).mul hv.meas).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall (fun r hr => ?_))
  have h0 := hv.nonneg r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) h0)]
  refine (mul_le_of_le_one_left h0 (pow_le_one₀ hr.1.le hr.2.le)).trans ?_
  rw [le_div_iff₀ hr.1]
  exact mul_le_of_le_one_right h0 hr.2.le
end Inc

lemma integral_Ioo_pow {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a ≤ b) :
    ∫ r in Ioo a b, (k:ℝ) * r^(k-1) = b^k - a^k := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, integral_pow]
  have h : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have e : ((k - 1 : ℕ):ℝ) + 1 = (k:ℝ) := by exact_mod_cast h
  rw [h, e, mul_div_cancel₀]
  have : (0:ℝ) < k := by exact_mod_cast hk
  exact this.ne'

namespace Inc
variable {v : ℝ → ℝ} (hv : Inc v)
variable (hk : 1 ≤ k)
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

lemma beta_lt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h0 : (0:ℝ) < t) : beta v k t < v t := by
  have htk : 0 < t^k := pow_pos ht.1 _
  set m := ((0:ℝ) + t)/2 with hm
  have hm0t : (0:ℝ) < m := by rw [hm]; linarith
  have hm0 : 0 < m := (le_refl (0:ℝ)).trans_lt hm0t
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

lemma gg_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h0 : (0:ℝ) < t) : 0 < gg v k t := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : beta v k t < v t := hv.beta_lt hk ht h0
  have h2 : 0 < v t - beta v k t := sub_pos.2 h1
  show 0 < (k:ℝ) / t * (v t - beta v k t)
  exact mul_pos (div_pos this ht.1) h2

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

lemma beta_strict : StrictMonoOn (beta v k) (Icc ((0:ℝ)) 1) := by
  intro a ha b hb hab
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨(le_refl (0:ℝ)).trans ha.1, ha.2⟩
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨(le_refl (0:ℝ)).trans hb.1, hb.2⟩
  have h := intervalIntegral.integral_interval_sub_left (hv.gg_ii hk h0 hb') (hv.gg_ii hk h0 ha')
  rw [hv.beta_interval hk hb', hv.beta_interval hk ha'] at h
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on (hv.gg_ii hk ha' hb')
    (fun x hx => hv.gg_pos hk ⟨lt_of_le_of_lt ha'.1 hx.1, lt_of_lt_of_le hx.2 hb.2⟩
      (ha.1.trans_lt hx.1)) hab
  linarith

/-- `β a < β t ↔ a < t` when `t` is above `t0`. -/
lemma beta_lt_iff {a t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (h0 : (0:ℝ) < t) :
    beta v k a < beta v k t ↔ a < t := by
  constructor
  · intro h
    by_contra hc
    exact absurd (hv.beta_mono hk ht ha (not_lt.1 hc)) (not_le.2 h)
  · intro h
    have hm : max a ((0:ℝ)) ∈ Icc (0:ℝ) 1 :=
      ⟨ha.1.trans (le_max_left _ _), max_le ha.2 zero_le_one⟩
    refine (hv.beta_mono hk ha hm (le_max_left _ _)).trans_lt ?_
    exact hv.beta_strict hk ⟨le_max_right _ _, hm.2⟩ ⟨h0.le, ht.2⟩ (max_lt h h0)

lemma beta_pos {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h0 : (0:ℝ) < t) : 0 < beta v k t := by
  have h := (hv.beta_lt_iff hk (a := 0) ⟨le_rfl, zero_le_one⟩ ht h0).2 ((le_refl (0:ℝ)).trans_lt h0)
  rwa [hv.beta_zero hk] at h

end Inc

namespace Play
variable (G : Play k S R) (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
/-- Probability (under the tie rule) that bidder `i` with type `t` wins. -/
noncomputable def W (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω)) ∂(μ σ ρ k)
/-- Expected payment of bidder `i` with type `t`. -/
noncomputable def Pay (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω) * G.b i (upd i t ω)) ∂(μ σ ρ k)


/-- No regret value by value against fixed bids `0 ≤ d < v t`. -/
def NoRegret (hk : 1 ≤ k) (v : ℝ → ℝ) : Prop :=
  ∀ i, ∀ᵐ t ∂τ, G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) * G.W σ ρ i t ∧
    ∀ d : ℝ, 0 ≤ d → d < v t →
      ENNReal.ofReal ((v t - d) * G.H σ ρ hk i d) + G.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.W σ ρ i t

/-- Regret only against the one bid `β(t)` of the own type. -/
def NoRegretBeta (hk : 1 ≤ k) (v : ℝ → ℝ) : Prop :=
  ∀ i, ∀ᵐ t ∂τ, ENNReal.ofReal ((v t - beta v k t) * G.H σ ρ hk i (beta v k t)) + G.Pay σ ρ i t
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

end Play

variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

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
theorem usual_noRegret (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Inc v) :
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
  filter_upwards [τ_ae_mem, (show ∀ᵐ x ∂τ, x ≠ 0 from by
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
  have key0 : (0:ℝ) < t → G.W σ ρ i t = ENNReal.ofReal (t^k) ∧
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
  have hvt := hv.nonneg t ht
  have hu : G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) * G.W σ ρ i t := by
    rcases lt_or_gt_of_ne htn with h | h
    · exact absurd h (not_lt.2 ht.1.le)
    · obtain ⟨hW, hP⟩ := key0 h
      rw [hW, hP, ← ENNReal.ofReal_mul hvt]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hv.beta_le hk ht) (pow_nonneg ht.1.le _))
  refine ⟨hu, fun d hd hdv => ?_⟩
  have h0t : (0:ℝ) < t := by
    refine (lt_or_gt_of_ne htn).resolve_left fun h => ?_
    exact absurd h (not_lt.2 ht.1.le)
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

end B73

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

end B81N


open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace B81N
open B73

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]

/-! ## Theorem 1: the weight condition (P) -/

/-- A weight: positive, bounded, strictly decreasing. -/
structure Wt (a : ℝ → ℝ) (C : ℝ) : Prop where
  meas : Measurable a
  anti : StrictAntiOn a (Ioo 0 1)
  pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < a t
  le : ∀ t ∈ Ioo (0:ℝ) 1, a t ≤ C

/-- `A(z) = a(β⁻¹ z)` below `β(1)` and `0` from `β(1)` on. -/
noncomputable def Aw (v : ℝ → ℝ) (k : ℕ) (a : ℝ → ℝ) (z : ℝ) : ℝ :=
  sSup (a '' {r | r ∈ Ioo (0:ℝ) 1 ∧ z ≤ beta v k r})

/-- Condition (P). -/
def CondP (v : ℝ → ℝ) (k : ℕ) (a : ℝ → ℝ) : Prop :=
  ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, s < t → ∀ p : ℝ, 0 ≤ p →
    a s * (v s - p) / s - a t * (v t - p) / t
      < (1/t) * ∫ z in p..beta v k t, (Aw v k a z - a t)

/-- `Ψ(x) = ∫_x^∞ A`. -/
noncomputable def Psi (v : ℝ → ℝ) (k : ℕ) (a : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioi x, ENNReal.ofReal (Aw v k a z)

/-- `Q(p,t) = ∫_p^{β t} (A - a t)`. -/
noncomputable def Qf (v : ℝ → ℝ) (k : ℕ) (a : ℝ → ℝ) (p t : ℝ) : ℝ :=
  ∫ z in p..beta v k t, (Aw v k a z - a t)

section Weight
variable {v a : ℝ → ℝ} {C : ℝ} (hv : Inc v) (hk : 1 ≤ k) (ha : Wt a C)
include hv hk ha

omit hk ha in
lemma beta_meas : Measurable (beta v k) := by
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
  unfold beta
  exact (measurable_const.div (measurable_id.pow_const k)).mul h1

omit hk ha in
lemma gg_meas : Measurable (gg v k) := by
  unfold gg
  exact (measurable_const.div measurable_id).mul (hv.meas.sub (beta_meas hv))

omit ha in
lemma b1_pos : 0 < beta v k 1 := by
  have h := hv.beta_strict hk (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩) one_pos
  rwa [hv.beta_zero hk] at h

omit ha in
lemma bpos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < beta v k t := by
  have h := hv.beta_strict hk (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (Ioo_subset_Icc_self ht) ht.1
  rwa [hv.beta_zero hk] at h

omit ha in
lemma blt1 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : beta v k t < beta v k 1 :=
  hv.beta_strict hk (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ ht.2

omit ha in
lemma preimage {z : ℝ} (h0 : 0 < z) (h1 : z < beta v k 1) :
    ∃ r ∈ Ioo (0:ℝ) 1, beta v k r = z := by
  have h : z ∈ Ioo (beta v k 0) (beta v k 1) := by rw [hv.beta_zero hk]; exact ⟨h0, h1⟩
  obtain ⟨r, hr, e⟩ := intermediate_value_Ioo zero_le_one (hv.beta_cont hk) h
  exact ⟨r, hr, e⟩

omit hv hk in
lemma Abdd (z : ℝ) : BddAbove (a '' {r | r ∈ Ioo (0:ℝ) 1 ∧ z ≤ beta v k r}) :=
  ⟨C, fun x ⟨r, hr, e⟩ => e ▸ ha.le r hr.1⟩

omit hv hk in
lemma A0 (z : ℝ) : 0 ≤ Aw v k a z :=
  Real.sSup_nonneg (fun x ⟨r, hr, e⟩ => e ▸ (ha.pos r hr.1).le)

omit hv hk in
lemma Aanti : Antitone (Aw v k a) := by
  intro x y h
  by_cases hne : (a '' {r | r ∈ Ioo (0:ℝ) 1 ∧ y ≤ beta v k r}).Nonempty
  · exact csSup_le_csSup (Abdd ha x) hne (image_mono (fun r hr => ⟨hr.1, h.trans hr.2⟩))
  · have : Aw v k a y = 0 := by
      unfold Aw; rw [not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    rw [this]; exact A0 ha x

lemma A_beta {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : Aw v k a (beta v k r) = a r := by
  refine IsGreatest.csSup_eq ⟨⟨r, ⟨hr, le_rfl⟩, rfl⟩, ?_⟩
  rintro x ⟨r', hr', rfl⟩
  have h : r ≤ r' := ((hv.beta_strict hk).le_iff_le (Ioo_subset_Icc_self hr)
    (Ioo_subset_Icc_self hr'.1)).1 hr'.2
  exact ha.anti.antitoneOn hr hr'.1 h

omit ha in
lemma A_top {z : ℝ} (hz : beta v k 1 ≤ z) : Aw v k a z = 0 := by
  have : {r | r ∈ Ioo (0:ℝ) 1 ∧ z ≤ beta v k r} = ∅ := by
    refine eq_empty_of_forall_notMem (fun r hr => ?_)
    exact absurd (hr.2.trans_lt (blt1 hv hk hr.1)) (not_lt.2 hz)
  unfold Aw; rw [this, image_empty, Real.sSup_empty]

lemma A_above {z t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h0 : 0 < z) (h : z < beta v k t) :
    a t < Aw v k a z := by
  obtain ⟨r, hr, rfl⟩ := preimage hv hk h0 (h.trans (blt1 hv hk ht))
  rw [A_beta hv hk ha hr]
  exact ha.anti hr ht (((hv.beta_strict hk).lt_iff_lt (Ioo_subset_Icc_self hr)
    (Ioo_subset_Icc_self ht)).1 h)

lemma A_below {z t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h : beta v k t < z) : Aw v k a z < a t := by
  rcases lt_or_ge z (beta v k 1) with h1 | h1
  · obtain ⟨r, hr, rfl⟩ := preimage hv hk ((bpos hv hk ht).trans h) h1
    rw [A_beta hv hk ha hr]
    exact ha.anti ht hr (((hv.beta_strict hk).lt_iff_lt (Ioo_subset_Icc_self ht)
      (Ioo_subset_Icc_self hr)).1 h)
  · rw [A_top hv hk h1]; exact ha.pos t ht

omit hv hk in
lemma Aii (x y : ℝ) : IntervalIntegrable (Aw v k a) volume x y := (Aanti ha).intervalIntegrable

/-- `Q ≥ 0`, with equality only at `p = β t`. -/
lemma Q_pos {p t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hp : 0 ≤ p) :
    0 ≤ Qf v k a p t ∧ (Qf v k a p t = 0 → p = beta v k t) := by
  have hi : ∀ x y, IntervalIntegrable (fun z => Aw v k a z - a t) volume x y := fun x y =>
    (Aii ha x y).sub intervalIntegrable_const
  rcases lt_trichotomy p (beta v k t) with h | h | h
  · have : 0 < Qf v k a p t :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hi _ _)
        (fun z hz => sub_pos.2 (A_above hv hk ha ht (hp.trans_lt hz.1) hz.2)) h
    exact ⟨this.le, fun e => absurd e this.ne'⟩
  · refine ⟨?_, fun _ => h⟩
    unfold Qf; rw [h, intervalIntegral.integral_same]
  · have : 0 < ∫ z in beta v k t..p, (a t - Aw v k a z) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (intervalIntegrable_const.sub (Aii ha _ _))
        (fun z hz => sub_pos.2 (A_below hv hk ha ht hz.1)) h
    have e : Qf v k a p t = ∫ z in beta v k t..p, (a t - Aw v k a z) := by
      unfold Qf
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      simp only [neg_sub]
    rw [e]; exact ⟨this.le, fun e => absurd e this.ne'⟩

lemma Psi_real {x : ℝ} (hx : 0 ≤ x) :
    Psi v k a x = ENNReal.ofReal (∫ z in x..beta v k 1, Aw v k a z) ∧
      0 ≤ ∫ z in x..beta v k 1, Aw v k a z := by
  rcases le_or_gt x (beta v k 1) with h | h
  · have h0 : 0 ≤ ∫ z in x..beta v k 1, Aw v k a z :=
      intervalIntegral.integral_nonneg h (fun z _ => A0 ha z)
    refine ⟨?_, h0⟩
    have e : Psi v k a x = ∫⁻ z in Ioc x (beta v k 1), ENNReal.ofReal (Aw v k a z) := by
      unfold Psi
      rw [← Ioc_union_Ioi_eq_Ioi h, lintegral_union measurableSet_Ioi
        (Ioc_disjoint_Ioi le_rfl)]
      have : ∫⁻ z in Ioi (beta v k 1), ENNReal.ofReal (Aw v k a z) = 0 := by
        refine setLIntegral_eq_zero measurableSet_Ioi (fun z hz => ?_)
        rw [A_top hv hk (le_of_lt hz), ENNReal.ofReal_zero]; rfl
      rw [this, add_zero]
    rw [e, intervalIntegral.integral_of_le h]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 (Aii ha _ _))
      (Eventually.of_forall (fun z => A0 ha z))).symm
  · have e : ∫ z in x..beta v k 1, Aw v k a z = 0 := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le h.le,
        setIntegral_eq_zero_of_forall_eq_zero (fun z (hz : z ∈ Ioc (beta v k 1) x) => A_top hv hk hz.1.le),
        neg_zero]
    refine ⟨?_, e.ge⟩
    rw [e, ENNReal.ofReal_zero]
    refine setLIntegral_eq_zero measurableSet_Ioi (fun z hz => ?_)
    rw [A_top hv hk (h.trans hz).le, ENNReal.ofReal_zero]; rfl

lemma Q_identity {p t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hp : 0 ≤ p) :
    ENNReal.ofReal (Qf v k a p t) + ENNReal.ofReal (a t * beta v k t) + Psi v k a (beta v k t)
      = Psi v k a p + ENNReal.ofReal (a t * p) := by
  have hb := (bpos hv hk ht).le
  have hat := (ha.pos t ht).le
  obtain ⟨e1, n1⟩ := Psi_real hv hk ha hb
  obtain ⟨e2, n2⟩ := Psi_real hv hk ha hp
  have q0 := (Q_pos hv hk ha ht hp).1
  rw [e1, e2, ← ENNReal.ofReal_add q0 (mul_nonneg hat hb),
    ← ENNReal.ofReal_add (add_nonneg q0 (mul_nonneg hat hb)) n1,
    ← ENNReal.ofReal_add n2 (mul_nonneg hat hp)]
  congr 1
  have h1 : Qf v k a p t = (∫ z in p..beta v k t, Aw v k a z) - a t * (beta v k t - p) := by
    unfold Qf
    rw [intervalIntegral.integral_sub (Aii ha _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have h2 := intervalIntegral.integral_add_adjacent_intervals (Aii (v := v) (k := k) ha p
    (beta v k t)) (Aii ha (beta v k t) (beta v k 1))
  rw [h1, ← h2]; ring

omit hk ha in
lemma Qm (hm : Measurable a) (hA : Antitone (Aw v k a)) :
    Measurable (fun w : ℝ × ℝ => Qf v k a w.1 w.2) := by
  have hi : ∀ x y, IntervalIntegrable (Aw v k a) volume x y := fun x y => hA.intervalIntegrable
  have hc : Continuous (fun y => ∫ z in (0:ℝ)..y, Aw v k a z) :=
    intervalIntegral.continuous_primitive hi 0
  have e : (fun w : ℝ × ℝ => Qf v k a w.1 w.2)
      = fun w => ((∫ z in (0:ℝ)..beta v k w.2, Aw v k a z) - ∫ z in (0:ℝ)..w.1, Aw v k a z)
          - (beta v k w.2 - w.1) * a w.2 := by
    funext w
    unfold Qf
    rw [intervalIntegral.integral_sub (hi _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
  rw [e]
  have hb : Measurable (fun w : ℝ × ℝ => beta v k w.2) := (beta_meas hv).comp measurable_snd
  exact ((hc.measurable.comp hb).sub (hc.measurable.comp measurable_fst)).sub
    ((hb.sub measurable_fst).mul (hm.comp measurable_snd))

/-- Change of variables `z = β r`. -/
lemma lint_beta (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z in Ioo 0 (beta v k 1), F z
      = ∫⁻ r in Ioo 0 1, ENNReal.ofReal (gg v k r) * F (beta v k r) := by
  set m : Measure ℝ := (volume.restrict (Ioo (0:ℝ) 1)).withDensity
    (fun r => ENNReal.ofReal (gg v k r)) with hm
  have hgm : Measurable (fun r => ENNReal.ofReal (gg v k r)) := (gg_meas hv).ennreal_ofReal
  have mass : ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∫⁻ r in Ioo 0 c, ENNReal.ofReal (gg v k r) = ENNReal.ofReal (beta v k c) := by
    intro c h0 h1
    obtain ⟨i, e⟩ := hv.integral_gg hk h0 h1
    rw [← e, ofReal_integral_eq_lintegral_ofReal i]
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall
      (fun r hr => hv.gg_nonneg hk ⟨hr.1, hr.2.trans_le h1⟩))
  have app : ∀ E : Set ℝ, MeasurableSet E →
      m E = ∫⁻ r in E ∩ Ioo 0 1, ENNReal.ofReal (gg v k r) := by
    intro E hE
    rw [hm, withDensity_apply _ hE, Measure.restrict_restrict hE]
  have : IsFiniteMeasure m := ⟨by
    rw [app _ .univ, univ_inter, mass 1 one_pos le_rfl]; exact ENNReal.ofReal_lt_top⟩
  have key : Measure.map (beta v k) m = volume.restrict (Ioo 0 (beta v k 1)) := by
    refine Measure.ext_of_Iic _ _ (fun x => ?_)
    rw [Measure.map_apply (beta_meas hv) measurableSet_Iic,
      app _ (beta_meas hv measurableSet_Iic), Measure.restrict_apply measurableSet_Iic]
    rcases le_or_gt (beta v k 1) x with h1 | h1
    · have e1 : beta v k ⁻¹' Iic x ∩ Ioo 0 1 = Ioo 0 1 :=
        inter_eq_right.2 (fun r hr => (blt1 hv hk hr).le.trans h1)
      have e2 : Iic x ∩ Ioo 0 (beta v k 1) = Ioo 0 (beta v k 1) :=
        inter_eq_right.2 (fun z hz => hz.2.le.trans h1)
      rw [e1, e2, mass 1 one_pos le_rfl, Real.volume_Ioo, sub_zero]
    have e2 : Iic x ∩ Ioo 0 (beta v k 1) = Ioc 0 x := by
      ext z
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_lt h1⟩⟩
    rw [e2, Real.volume_Ioc, sub_zero]
    rcases le_or_gt x 0 with h0 | h0
    · have e1 : beta v k ⁻¹' Iic x ∩ Ioo 0 1 = ∅ := by
        refine eq_empty_of_forall_notMem (fun r hr => ?_)
        exact absurd (le_trans (show beta v k r ≤ x from hr.1) h0) (not_le.2 (bpos hv hk hr.2))
      rw [e1, setLIntegral_empty, ENNReal.ofReal_of_nonpos h0]
    obtain ⟨c, hc, rfl⟩ := preimage hv hk h0 h1
    have e1 : beta v k ⁻¹' Iic (beta v k c) ∩ Ioo 0 1 = Ioc 0 c := by
      ext r
      constructor
      · rintro ⟨h, hr⟩
        exact ⟨hr.1, ((hv.beta_strict hk).le_iff_le (Ioo_subset_Icc_self hr)
          (Ioo_subset_Icc_self hc)).1 h⟩
      · intro h
        have hr : r ∈ Ioo (0:ℝ) 1 := ⟨h.1, h.2.trans_lt hc.2⟩
        exact ⟨((hv.beta_strict hk).le_iff_le (Ioo_subset_Icc_self hr)
          (Ioo_subset_Icc_self hc)).2 h.2, hr⟩
    rw [e1, ← setLIntegral_congr Ioo_ae_eq_Ioc, mass c hc.1 hc.2.le]
  rw [← key, lintegral_map hF (beta_meas hv), hm,
    lintegral_withDensity_eq_lintegral_mul _ hgm (g := fun r => F (beta v k r))
      (hF.comp (beta_meas hv))]
  rfl

/-- `∫_0^∞ A G = ∫_0^1 β'(r) a(r) G(β r) dr`. -/
lemma lint_A (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z in Ioi 0, ENNReal.ofReal (Aw v k a z) * F z
      = ∫⁻ r in Ioo 0 1, ENNReal.ofReal (gg v k r) * (ENNReal.ofReal (a r) * F (beta v k r)) := by
  have hAm : Measurable (fun z => ENNReal.ofReal (Aw v k a z) * F z) :=
    (Aanti ha).measurable.ennreal_ofReal.mul hF
  have e : ∫⁻ z in Ioi 0, ENNReal.ofReal (Aw v k a z) * F z
      = ∫⁻ z in Ioo 0 (beta v k 1), ENNReal.ofReal (Aw v k a z) * F z := by
    have h1 := (b1_pos hv hk).le
    rw [← Ioc_union_Ioi_eq_Ioi h1, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have : ∫⁻ z in Ioi (beta v k 1), ENNReal.ofReal (Aw v k a z) * F z = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioi (fun z hz => ?_)
      rw [A_top hv hk (le_of_lt hz), ENNReal.ofReal_zero, zero_mul]; rfl
    rw [this, add_zero, setLIntegral_congr Ioo_ae_eq_Ioc]
  rw [e, lint_beta hv hk ha _ hAm]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
  simp only [A_beta hv hk ha hr]

omit hv hk in
lemma Psi_anti : Antitone (Psi v k a) := fun x y h =>
  lintegral_mono_set (Ioi_subset_Ioi h)

omit hv hk in
lemma Psi_ind {x : ℝ} (hx : 0 ≤ x) :
    Psi v k a x = ∫⁻ z in Ioi 0, ENNReal.ofReal (Aw v k a z) * (Ioi x).indicator 1 z := by
  have e : ∀ z, ENNReal.ofReal (Aw v k a z) * (Ioi x).indicator 1 z
      = (Ioi x).indicator (fun z => ENNReal.ofReal (Aw v k a z)) z := fun z => by
    by_cases h : z ∈ Ioi x <;> simp [h]
  simp only [e]
  rw [setLIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_of_le_left hx]
  rfl

/-- `∫ t^(k-1) Ψ(β t) dt = ∫ t^(k-1) a (v - β) dt`. -/
lemma identity_Psi : ∫⁻ t, ENNReal.ofReal (t^(k-1)) * Psi v k a (beta v k t) ∂τ
    = ∫⁻ t, ENNReal.ofReal (t^(k-1) * (a t * (v t - beta v k t))) ∂τ := by
  set h : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (gg v k r) * ENNReal.ofReal (a r) with hh
  have hm : Measurable h := (gg_meas hv).ennreal_ofReal.mul ha.meas.ennreal_ofReal
  have e1 : ∀ t ∈ Ioo (0:ℝ) 1, Psi v k a (beta v k t) = ∫⁻ r, (Ioi t).indicator h r ∂τ := by
    intro t ht
    rw [Psi_ind ha (bpos hv hk ht).le, lint_A hv hk ha _ (measurable_one.indicator measurableSet_Ioi)]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
    have hiff : beta v k r ∈ Ioi (beta v k t) ↔ r ∈ Ioi t :=
      (hv.beta_strict hk).lt_iff_lt (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hr)
    by_cases c : r ∈ Ioi t
    · simp only [indicator_of_mem c, indicator_of_mem (hiff.2 c), Pi.one_apply, mul_one, hh]
    · simp only [indicator_of_notMem c, indicator_of_notMem (mt hiff.1 c), mul_zero]
  have hF : Measurable (fun w : ℝ × ℝ => ENNReal.ofReal (w.1^(k-1)) * (Ioi w.1).indicator h w.2) := by
    have e : (fun w : ℝ × ℝ => (Ioi w.1).indicator h w.2)
        = {w : ℝ × ℝ | w.1 < w.2}.indicator (fun w => h w.2) := by
      funext w; simp [indicator, Set.mem_Ioi]
    refine (measurable_fst.pow_const _).ennreal_ofReal.mul ?_
    rw [e]; exact (hm.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  have e2 : ∫⁻ t, ENNReal.ofReal (t^(k-1)) * Psi v k a (beta v k t) ∂τ
      = ∫⁻ t, ∫⁻ r, ENNReal.ofReal (t^(k-1)) * (Ioi t).indicator h r ∂τ ∂τ := by
    refine lintegral_congr_ae ?_
    filter_upwards [τ_ae_mem] with t ht
    rw [e1 t ht, lintegral_const_mul _ (hm.indicator measurableSet_Ioi)]
  rw [e2, lintegral_lintegral_swap hF.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [τ_ae_mem] with r hr
  have e3 : ∫⁻ t, ENNReal.ofReal (t^(k-1)) * (Ioi t).indicator h r ∂τ
      = h r * ∫⁻ t, (Iio r).indicator (fun t => ENNReal.ofReal (t^(k-1))) t ∂τ := by
    rw [← lintegral_const_mul _ (show Measurable ((Iio r).indicator
      (fun t : ℝ => ENNReal.ofReal (t^(k-1)))) from
      (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Iio)]
    refine lintegral_congr (fun t => ?_)
    by_cases c : t < r
    · rw [indicator_of_mem (show r ∈ Ioi t from c), indicator_of_mem (show t ∈ Iio r from c),
        mul_comm]
    · rw [indicator_of_notMem (show r ∉ Ioi t from c), indicator_of_notMem (show t ∉ Iio r from c),
        mul_zero, mul_zero]
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have e4 : ∫⁻ t, (Iio r).indicator (fun t => ENNReal.ofReal (t^(k-1))) t ∂τ
      = ENNReal.ofReal (r^k / k) := by
    have hi : IntegrableOn (fun t : ℝ => t^(k-1)) (Ioo 0 r) :=
      (continuous_pow (k-1)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [lintegral_indicator measurableSet_Iio, τ, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioo_inter_Iio, min_eq_right hr.2.le,
      ← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall (fun t ht => pow_nonneg ht.1.le _))),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1.le, integral_pow,
      Nat.sub_add_cancel hk, zero_pow (by omega), sub_zero]
    congr 2
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [e3, e4]
  have g0 := hv.gg_nonneg hk hr
  simp only [hh]
  rw [← ENNReal.ofReal_mul g0, ← ENNReal.ofReal_mul (mul_nonneg g0 (ha.pos r hr).le)]
  congr 1
  have e5 : r^k = r^(k-1) * r := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have := hr.1.ne'
  rw [gg, e5]; field_simp

end Weight

/-! ### The largest type -/

noncomputable def tmx (ω : S × (Fin (k+1) → ℝ × R)) : ℝ :=
  tm (Finset.univ_nonempty (α := Fin (k+1))) ω.2

lemma tmx_m : Measurable (tmx : S × (Fin (k+1) → ℝ × R) → ℝ) := (tm_meas _).comp measurable_snd
lemma le_tmx (ω : S × (Fin (k+1) → ℝ × R)) (i) : (ω.2 i).1 ≤ tmx ω :=
  Finset.le_sup' (fun j => (ω.2 j).1) (Finset.mem_univ i)
lemma tmx_mem (ω : S × (Fin (k+1) → ℝ × R)) (h : ∀ i, (ω.2 i).1 ∈ Ioo (0:ℝ) 1) :
    tmx ω ∈ Ioo (0:ℝ) 1 := by
  refine ⟨(h 0).1.trans_le (le_tmx ω 0), ?_⟩
  unfold tmx tm
  exact (Finset.sup'_lt_iff _).2 (fun i _ => (h i).2)

variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

lemma lint_max (hk : 1 ≤ k) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (tm (Finset.univ_nonempty (α := Fin (k+1))) x)
        * ENNReal.ofReal (tm (Finset.univ_nonempty (α := Fin (k+1))) x)⁻¹ ∂(π ρ k)
      = (k+1 : ℕ) * ∫⁻ t, ENNReal.ofReal (t^(k-1)) * f t ∂τ := by
  set g : ℝ → ℝ≥0∞ := fun t => f t * ENNReal.ofReal t⁻¹ with hg
  have gm : Measurable g := hf.mul measurable_inv.ennreal_ofReal
  have hd : Measurable (fun t : ℝ => ENNReal.ofReal
      (((Finset.univ : Finset (Fin (k+1))).card:ℝ) * t^((Finset.univ : Finset (Fin (k+1))).card-1))) :=
    ((measurable_id.pow_const _).const_mul _).ennreal_ofReal
  have h := lintegral_map gm (tm_meas (Finset.univ_nonempty (α := Fin (k+1))))
    (μ := π ρ k)
  rw [tm_law, lintegral_withDensity_eq_lintegral_mul _ hd gm] at h
  change ∫⁻ x, g (tm (Finset.univ_nonempty (α := Fin (k+1))) x) ∂(π ρ k) = _
  rw [← h, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_congr_ae ?_
  filter_upwards [τ_ae_mem] with t ht
  simp only [Pi.mul_apply, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, hg]
  have e : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have ht0 := ht.1
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc]
  congr 1
  rw [mul_left_comm, ← ENNReal.ofReal_mul (pow_nonneg ht0.le _), mul_comm]
  congr 2
  rw [e]; field_simp

/-! ### The winner and the other bidders' draws -/

lemma marg (i : Fin (k+1)) :
    MeasurePreserving (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.1, ω.2 i)) (μ σ ρ k)
      (σ.prod (ν ρ)) :=
  (MeasurePreserving.id σ).prod (measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) i)

/-- An event of bidder `i`'s own draw that is null whenever all others have lower types is null. -/
lemma others_null (i : Fin (k+1)) (E : Set (S × (ℝ × R))) (hE : MeasurableSet E)
    (h : ∀ᵐ ω ∂(μ σ ρ k), (∀ j, j ≠ i → (ω.2 j).1 < (ω.2 i).1) → (ω.1, ω.2 i) ∉ E) :
    ∀ᵐ ω ∂(μ σ ρ k), (ω.1, ω.2 i) ∉ E := by
  set F : Set (S × (Fin (k+1) → ℝ × R)) :=
    {ω | (∀ j, j ≠ i → (ω.2 j).1 < (ω.2 i).1) ∧ (ω.1, ω.2 i) ∈ E} with hF
  have hFm : MeasurableSet F := by
    have a : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) |
        ∀ j, j ≠ i → (ω.2 j).1 < (ω.2 i).1} := by
      simp only [setOf_forall]
      refine MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => ?_))
      exact measurableSet_lt (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))
        (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
    exact a.inter ((marg σ ρ i).measurable hE)
  have h0 : μ σ ρ k F = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h] with ω hω hmem using hω hmem.1 hmem.2
  have hsec : ∀ s, π ρ k (Prod.mk s ⁻¹' F)
      = ∫⁻ y, E.indicator (fun z => ENNReal.ofReal (z.2.1^k)) (s, y) ∂(ν ρ) := by
    intro s
    set A : Fin (k+1) → ℝ → Set (ℝ × R) := fun _ a => {z | z.1 < a} with hAd
    have hA : ∀ j, MeasurableSet {q : (ℝ × R) × (ℝ × R) | q.2 ∈ A j q.1.1} := fun j =>
      measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)
    set φ : ℝ × R → ℝ≥0∞ := fun y => E.indicator 1 (s, y) with hφ
    have φm : Measurable φ :=
      (measurable_one.indicator hE).comp measurable_prodMk_left
    have h1 := split (k := k) ρ i φ φm A hA
    have e1 : ∫⁻ x, {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → x j ∈ A j (x i).1}.indicator
        (fun x => φ (x i)) x ∂(π ρ k) = π ρ k (Prod.mk s ⁻¹' F) := by
      rw [← lintegral_indicator_one (measurable_prodMk_left hFm)]
      refine lintegral_congr (fun x => ?_)
      by_cases c1 : ∀ j, j ≠ i → (x j).1 < (x i).1 <;> by_cases c2 : (s, x i) ∈ E
      · rw [indicator_of_mem (show x ∈ {x : Fin (k+1) → ℝ × R |
          ∀ j, j ≠ i → x j ∈ A j (x i).1} from c1),
          indicator_of_mem (show x ∈ Prod.mk s ⁻¹' F from ⟨c1, c2⟩), hφ]
        simp [c2]
      · rw [indicator_of_mem (show x ∈ {x : Fin (k+1) → ℝ × R |
          ∀ j, j ≠ i → x j ∈ A j (x i).1} from c1),
          indicator_of_notMem (show x ∉ Prod.mk s ⁻¹' F from fun h => c2 h.2), hφ]
        simp [c2]
      · rw [indicator_of_notMem (show x ∉ {x : Fin (k+1) → ℝ × R |
          ∀ j, j ≠ i → x j ∈ A j (x i).1} from c1),
          indicator_of_notMem (show x ∉ Prod.mk s ⁻¹' F from fun h => c1 h.1)]
      · rw [indicator_of_notMem (show x ∉ {x : Fin (k+1) → ℝ × R |
          ∀ j, j ≠ i → x j ∈ A j (x i).1} from c1),
          indicator_of_notMem (show x ∉ Prod.mk s ⁻¹' F from fun h => c1 h.1)]
    rw [← e1, h1]
    refine lintegral_congr_ae ?_
    filter_upwards [ν_mem ρ] with y hy
    have : ∏ j ∈ Finset.univ.erase i, ν ρ (A j y.1) = ENNReal.ofReal (y.1^k) := by
      rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal y.1)
        (fun j _ => ν_lt ρ hy.2.le), Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.add_sub_cancel,
        ENNReal.ofReal_pow hy.1.le]
    rw [this, hφ]
    by_cases c : (s, y) ∈ E <;> simp [c]
  have hGm : Measurable (E.indicator (fun z : S × (ℝ × R) => ENNReal.ofReal (z.2.1^k))) :=
    ((measurable_fst.comp measurable_snd).pow_const _).ennreal_ofReal.indicator hE
  have h2 : ∫⁻ z, E.indicator (fun z : S × (ℝ × R) => ENNReal.ofReal (z.2.1^k)) z
      ∂(σ.prod (ν ρ)) = 0 := by
    rw [lintegral_prod _ hGm.aemeasurable]
    simp only [← hsec]
    rw [← Measure.prod_apply hFm]; exact h0
  have h3 := (lintegral_eq_zero_iff hGm).1 h2
  have h4 : ∀ᵐ z ∂(σ.prod (ν ρ)), z ∉ E := by
    filter_upwards [h3, (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := ν ρ)).ae (ν_mem ρ)]
      with z hz hz1 hmem
    rw [indicator_of_mem hmem, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hz
    exact absurd hz (not_le.2 (pow_pos hz1.1 _))
  exact (marg σ ρ i).quasiMeasurePreserving.ae h4

/-! ## The two inequalities and Theorem 1 -/

section Main
variable {v a : ℝ → ℝ} {C : ℝ} (hv : Inc v) (hk : 1 ≤ k) (ha : Wt a C) (G : Play k S R)
include hv hk ha

/-- Step (b): an inequality valid for every play. -/
lemma step_b :
    (k:ℝ≥0∞) * ∫⁻ ω, Psi v k a (G.p ω) * ENNReal.ofReal (tmx ω)⁻¹ ∂(μ σ ρ k)
      ≤ ∑ i, ∫⁻ ω, Psi v k a (G.M hk i ω) ∂(μ σ ρ k) := by
  have hPm : Measurable (Psi v k a) := (Psi_anti ha).measurable
  have hL : Measurable (fun ω => Psi v k a (G.p ω) * ENNReal.ofReal (tmx ω)⁻¹) :=
    (hPm.comp G.pm).mul (measurable_inv.comp tmx_m).ennreal_ofReal
  have hR : ∀ i, Measurable (fun ω => Psi v k a (G.M hk i ω)) := fun i => hPm.comp (G.Mm hk i)
  rw [← lintegral_finsetSum _ (fun i _ => hR i), ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    μ, lintegral_prod _ (hL.const_mul _).aemeasurable,
    lintegral_prod _ (Finset.measurable_fun_sum _ (fun i _ => hR i)).aemeasurable]
  refine lintegral_mono (fun s => ?_)
  have hps : Measurable (fun x => G.p (s, x)) := G.pm.comp measurable_prodMk_left
  have hMs : ∀ i, Measurable (fun x => G.M hk i (s, x)) := fun i =>
    (G.Mm hk i).comp measurable_prodMk_left
  have hts : Measurable (fun x : Fin (k+1) → ℝ × R =>
      ENNReal.ofReal (tm (Finset.univ_nonempty (α := Fin (k+1))) x)⁻¹) :=
    (measurable_inv.comp (tm_meas _)).ennreal_ofReal
  have hAm : Measurable (fun z => ENNReal.ofReal (Aw v k a z)) :=
    (Aanti ha).measurable.ennreal_ofReal
  -- swap the draws and the level z
  have swap : ∀ (m : (Fin (k+1) → ℝ × R) → ℝ) (w : (Fin (k+1) → ℝ × R) → ℝ≥0∞),
      Measurable m → Measurable w → (∀ x, 0 ≤ m x) →
      ∫⁻ x, Psi v k a (m x) * w x ∂(π ρ k)
        = ∫⁻ z in Ioi 0, ENNReal.ofReal (Aw v k a z)
            * ∫⁻ x, {x | m x < z}.indicator w x ∂(π ρ k) := by
    intro m w hm hw hm0
    have hF : Measurable (fun q : (Fin (k+1) → ℝ × R) × ℝ =>
        ENNReal.ofReal (Aw v k a q.2) * {q : (Fin (k+1) → ℝ × R) × ℝ | m q.1 < q.2}.indicator
          (fun q => w q.1) q) :=
      (hAm.comp measurable_snd).mul ((hw.comp measurable_fst).indicator
        (measurableSet_lt (hm.comp measurable_fst) measurable_snd))
    have e1 : ∀ x, Psi v k a (m x) * w x = ∫⁻ z in Ioi 0, ENNReal.ofReal (Aw v k a z)
        * {q : (Fin (k+1) → ℝ × R) × ℝ | m q.1 < q.2}.indicator (fun q => w q.1) (x, z) := by
      intro x
      rw [Psi_ind ha (hm0 x), ← lintegral_mul_const _ (show Measurable (fun z =>
        ENNReal.ofReal (Aw v k a z) * (Ioi (m x)).indicator 1 z) from
        hAm.mul (measurable_one.indicator measurableSet_Ioi))]
      refine lintegral_congr (fun z => ?_)
      by_cases c : m x < z
      · rw [indicator_of_mem (show z ∈ Ioi (m x) from c), indicator_of_mem
          (show (x,z) ∈ {q : (Fin (k+1) → ℝ × R) × ℝ | m q.1 < q.2} from c), Pi.one_apply, mul_one]
      · rw [indicator_of_notMem (show z ∉ Ioi (m x) from c), indicator_of_notMem
          (show (x,z) ∉ {q : (Fin (k+1) → ℝ × R) × ℝ | m q.1 < q.2} from c), mul_zero, zero_mul]
    simp only [e1]
    rw [lintegral_lintegral_swap hF.aemeasurable]
    refine lintegral_congr (fun z => ?_)
    rw [← lintegral_const_mul _ (show Measurable (fun x => {x | m x < z}.indicator w x) from
      hw.indicator (measurableSet_lt hm measurable_const))]
    rfl
  have e2 : ∀ i, ∫⁻ x, Psi v k a (G.M hk i (s,x)) ∂(π ρ k)
      = ∫⁻ z in Ioi 0, ENNReal.ofReal (Aw v k a z) * π ρ k {x | G.M hk i (s,x) < z} := by
    intro i
    have h := swap (fun x => G.M hk i (s,x)) 1 (hMs i) measurable_one (fun x => G.M0 hk i _)
    simp only [Pi.one_apply, mul_one] at h
    rw [h]
    refine lintegral_congr (fun z => ?_)
    rw [lintegral_indicator_one (show MeasurableSet {x | G.M hk i (s,x) < z} from
      measurableSet_lt (hMs i) measurable_const)]
  have hmz : ∀ i, Measurable (fun z => ENNReal.ofReal (Aw v k a z)
      * π ρ k {x | G.M hk i (s,x) < z}) := fun i => by
    refine hAm.mul (Monotone.measurable (fun z z' h => measure_mono (fun x hx => ?_)))
    exact lt_of_lt_of_le (show G.M hk i (s,x) < z from hx) h
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    lintegral_finsetSum _ (fun i _ => show Measurable (fun x => Psi v k a (G.M hk i (s,x)))
      from (hR i).comp measurable_prodMk_left)]
  simp only [e2, tmx]
  rw [swap (fun x => G.p (s,x)) _ hps hts (fun x => G.p0 _),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    ← lintegral_finsetSum _ (fun i _ => hmz i)]
  refine lintegral_mono (fun z => ?_)
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_right ?_ _
  set Lo : Fin (k+1) → Set (ℝ × R) := fun j => {y | G.B j (s,y) < z} with hLo
  have Lm : ∀ j, MeasurableSet (Lo j) := fun j =>
    measurableSet_lt ((G.hBm j).comp measurable_prodMk_left) measurable_const
  have h := pairing (k := k) ρ hk (fun t => ENNReal.ofReal t⁻¹) measurable_inv.ennreal_ofReal Lo Lm
  have eL : {x : Fin (k+1) → ℝ × R | G.p (s,x) < z} = {x | ∀ j, x j ∈ Lo j} := by
    ext x
    change (Finset.univ.sup' Finset.univ_nonempty (fun i => G.b i (s,x)) < z) ↔ _
    rw [Finset.sup'_lt_iff]
    exact ⟨fun h j => h j (Finset.mem_univ _), fun h j _ => h j⟩
  rw [eL]
  refine h.trans (Finset.sum_le_sum (fun i _ => ?_))
  have eR : {x : Fin (k+1) → ℝ × R | G.M hk i (s,x) < z} = {x | ∀ j, j ≠ i → x j ∈ Lo j} := by
    ext x
    change ((Finset.univ.erase i).sup' (Play.others_nonempty hk i) (fun j => G.b j (s,x)) < z) ↔ _
    rw [Finset.sup'_lt_iff]
    exact ⟨fun h j hj => h j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩),
      fun h j hj => h j (Finset.mem_erase.1 hj).1⟩
  have mE : MeasurableSet {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → x j ∈ Lo j} :=
    eR ▸ measurableSet_lt (hMs i) measurable_const
  rw [eR, ← lintegral_indicator_one mE]
  refine lintegral_mono (fun x => ?_)
  refine indicator_le_indicator ?_
  set T := tm (Play.others_nonempty hk i) x with hT
  rcases le_or_gt T 0 with c | c
  · rw [ENNReal.ofReal_of_nonpos c, zero_mul]; exact zero_le
  · rw [← ENNReal.ofReal_mul c.le, mul_inv_cancel₀ c.ne', ENNReal.ofReal_one]; rfl

variable (hP : CondP v k a) (hR : G.NoRegretBeta σ ρ hk v)
include hR

omit hR in
/-- Fubini for the winning probability of a deviation. -/
lemma lint_M (i : Fin (k+1)) :
    ∫⁻ ω, Psi v k a (G.M hk i ω) ∂(μ σ ρ k)
      = ∫⁻ z in Ioi 0, ENNReal.ofReal (Aw v k a z) * μ σ ρ k {ω | G.M hk i ω < z} := by
  have hAm : Measurable (fun z => ENNReal.ofReal (Aw v k a z)) :=
    (Aanti ha).measurable.ennreal_ofReal
  set E : Set ((S × (Fin (k+1) → ℝ × R)) × ℝ) := {q | G.M hk i q.1 < q.2} with hE
  have mE : MeasurableSet E :=
    measurableSet_lt ((G.Mm hk i).comp measurable_fst) measurable_snd
  have hFF : Measurable (fun q : (S × (Fin (k+1) → ℝ × R)) × ℝ =>
      ENNReal.ofReal (Aw v k a q.2) * E.indicator 1 q) :=
    (hAm.comp measurable_snd).mul (measurable_one.indicator mE)
  have e3 : ∀ ω, Psi v k a (G.M hk i ω)
      = ∫⁻ z in Ioi 0, ENNReal.ofReal (Aw v k a z) * E.indicator 1 (ω, z) := by
    intro ω
    rw [Psi_ind ha (G.M0 hk i ω)]
    refine lintegral_congr (fun z => ?_)
    by_cases c : G.M hk i ω < z
    · rw [indicator_of_mem (show z ∈ Ioi (G.M hk i ω) from c),
        indicator_of_mem (show (ω, z) ∈ E from c)]
      simp
    · rw [indicator_of_notMem (show z ∉ Ioi (G.M hk i ω) from c),
        indicator_of_notMem (show (ω, z) ∉ E from c), mul_zero]
  rw [lintegral_congr e3, lintegral_lintegral_swap hFF.aemeasurable]
  refine lintegral_congr (fun z => ?_)
  have m1 : Measurable (fun ω => E.indicator (1 : (S × (Fin (k+1) → ℝ × R)) × ℝ → ℝ≥0∞) (ω, z)) :=
    (measurable_one.indicator mE).comp measurable_prodMk_right
  rw [lintegral_const_mul _ m1]
  congr 1
  have mz : MeasurableSet {ω | G.M hk i ω < z} := measurableSet_lt (G.Mm hk i) measurable_const
  rw [← lintegral_indicator_one mz]
  rfl

/-- Step (a): the regret conditions, weighted by `k a(t)/t` and summed. -/
lemma step_a :
    (∑ i, ∫⁻ ω, Psi v k a (G.M hk i ω) ∂(μ σ ρ k))
      + (k:ℝ≥0∞) * ∑ i, ∫⁻ ω, ENNReal.ofReal (G.q i ω * G.b i ω)
          * ENNReal.ofReal (a (ω.2 i).1 / (ω.2 i).1) ∂(μ σ ρ k)
      ≤ (k:ℝ≥0∞) * ∑ i, ∫⁻ ω, ENNReal.ofReal (G.q i ω)
          * ENNReal.ofReal (a (ω.2 i).1 / (ω.2 i).1 * v (ω.2 i).1) ∂(μ σ ρ k) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have gm : Measurable (fun t : ℝ => ENNReal.ofReal (a t / t)) :=
    (ha.meas.div measurable_id).ennreal_ofReal
  have gm2 : Measurable (fun t : ℝ => ENNReal.ofReal (a t / t * v t)) :=
    ((ha.meas.div measurable_id).mul hv.meas).ennreal_ofReal
  have e1 := fubini_type σ ρ i (fun ω => ENNReal.ofReal (G.q i ω * G.b i ω))
    ((G.hqm i).mul (G.bm i)).ennreal_ofReal _ gm
  have e2 := fubini_type σ ρ i (fun ω => ENNReal.ofReal (G.q i ω))
    (G.hqm i).ennreal_ofReal _ gm2
  rw [e1, e2]
  change (∫⁻ ω, Psi v k a (G.M hk i ω) ∂(μ σ ρ k))
      + (k:ℝ≥0∞) * (∫⁻ t, ENNReal.ofReal (a t / t) * G.Pay σ ρ i t ∂τ)
      ≤ (k:ℝ≥0∞) * ∫⁻ t, ENNReal.ofReal (a t / t * v t) * G.W σ ρ i t ∂τ
  -- the winning probability of the deviation β(t)
  set F : ℝ → ℝ≥0∞ := fun z => μ σ ρ k {ω | G.M hk i ω < z} with hF
  have Fm : Measurable F := Monotone.measurable (fun z z' h => measure_mono
    (fun ω hω => lt_of_lt_of_le (show G.M hk i ω < z from hω) h))
  have eM : ∫⁻ ω, Psi v k a (G.M hk i ω) ∂(μ σ ρ k)
      = ∫⁻ t, ENNReal.ofReal (gg v k t) * (ENNReal.ofReal (a t) * F (beta v k t)) ∂τ := by
    change _ = ∫⁻ r in Ioo 0 1, ENNReal.ofReal (gg v k r)
      * (ENNReal.ofReal (a r) * F (beta v k r))
    rw [← lint_A hv hk ha F Fm, lint_M σ ρ hv hk ha G i]
  have mPay : Measurable (fun t => ENNReal.ofReal (a t / t) * G.Pay σ ρ i t) :=
    gm.mul (G.Pay_meas σ ρ i)
  have m1 : Measurable (fun t => ENNReal.ofReal (gg v k t)
      * (ENNReal.ofReal (a t) * F (beta v k t))) :=
    (gg_meas hv).ennreal_ofReal.mul (ha.meas.ennreal_ofReal.mul (Fm.comp (beta_meas hv)))
  rw [eM, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), ← lintegral_add_left m1]
  refine lintegral_mono_ae ?_
  filter_upwards [hR i, τ_ae_mem] with t ht htI
  have ht0 := htI.1
  have hat := (ha.pos t htI).le
  have hvt := (hv.pos t htI).le
  have hsur : 0 ≤ v t - beta v k t := sub_nonneg.2 (hv.beta_le hk htI)
  have hH : ENNReal.ofReal (G.H σ ρ hk i (beta v k t)) = F (beta v k t) := ofReal_measureReal
  have h := mul_le_mul_right ht ((k:ℝ≥0∞) * ENNReal.ofReal (a t / t))
  rw [ENNReal.ofReal_mul hsur, hH] at h
  have e4 : ENNReal.ofReal (gg v k t) * (ENNReal.ofReal (a t) * F (beta v k t))
      = (k:ℝ≥0∞) * ENNReal.ofReal (a t / t) * (ENNReal.ofReal (v t - beta v k t) * F (beta v k t)) := by
    have : ENNReal.ofReal (gg v k t) * ENNReal.ofReal (a t)
        = (k:ℝ≥0∞) * ENNReal.ofReal (a t / t) * ENNReal.ofReal (v t - beta v k t) := by
      rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hat ht0.le)),
        ← ENNReal.ofReal_mul (hv.gg_nonneg hk htI)]
      congr 1; unfold gg; ring
    rw [← mul_assoc, this, mul_assoc]
  have e5 : (k:ℝ≥0∞) * (ENNReal.ofReal (a t / t * v t) * G.W σ ρ i t)
      = (k:ℝ≥0∞) * ENNReal.ofReal (a t / t) * (ENNReal.ofReal (v t) * G.W σ ρ i t) := by
    rw [ENNReal.ofReal_mul (div_nonneg hat ht0.le)]; ring
  rw [e4, e5, ← mul_assoc (k:ℝ≥0∞)]
  rwa [mul_add] at h

include hP

/-- The highest bid is the equilibrium bid of the highest type. -/
lemma max_bid : ∀ᵐ ω ∂(μ σ ρ k), G.p ω = beta v k (tmx ω) := by
  have hk0 : (k:ℝ≥0∞) ≠ 0 := by
    have : k ≠ 0 := by omega
    exact_mod_cast this
  have ktop : (k:ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have C0 : 0 ≤ C := by
    have h : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact (ha.pos _ h).le.trans (ha.le _ h)
  have tym : ∀ i : Fin (k+1), Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) :=
    fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have hbm := beta_meas (k := k) hv
  have hQm := Qm (k := k) (a := a) hv ha.meas (Aanti ha)
  have hPm : Measurable (Psi v k a) := (Psi_anti ha).measurable
  set w : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun ω => ENNReal.ofReal (tmx ω)⁻¹ with hw
  have wm : Measurable w := (measurable_inv.comp tmx_m).ennreal_ofReal
  set XQ : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ :=
    fun ω => ENNReal.ofReal (Qf v k a (G.p ω) (tmx ω)) * w ω with hXQ
  set Xv : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ :=
    fun ω => ENNReal.ofReal (a (tmx ω) * v (tmx ω)) * w ω with hXv
  set Xp : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ :=
    fun ω => ENNReal.ofReal (a (tmx ω) * G.p ω) * w ω with hXp
  set A1 : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun i ω =>
    ENNReal.ofReal (G.q i ω * G.b i ω) * ENNReal.ofReal (a (ω.2 i).1 / (ω.2 i).1) with hA1
  set B1 : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun i ω =>
    ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (a (ω.2 i).1 / (ω.2 i).1 * v (ω.2 i).1) with hB1
  have XQm : Measurable XQ :=
    (hQm.comp (G.pm.prodMk tmx_m)).ennreal_ofReal.mul wm
  have Xvm : Measurable Xv :=
    ((ha.meas.comp tmx_m).mul (hv.meas.comp tmx_m)).ennreal_ofReal.mul wm
  have Xpm : Measurable Xp := ((ha.meas.comp tmx_m).mul G.pm).ennreal_ofReal.mul wm
  have A1m : ∀ i, Measurable (A1 i) := fun i =>
    ((G.hqm i).mul (G.bm i)).ennreal_ofReal.mul ((ha.meas.comp (tym i)).div (tym i)).ennreal_ofReal
  have B1m : ∀ i, Measurable (B1 i) := fun i =>
    (G.hqm i).ennreal_ofReal.mul
      (((ha.meas.comp (tym i)).div (tym i)).mul (hv.meas.comp (tym i))).ennreal_ofReal
  have types : ∀ᵐ ω ∂(μ σ ρ k), ∀ i, (ω.2 i).1 ∈ Ioo (0:ℝ) 1 := types_ae_μ σ ρ
  set E := ∑ i, ∫⁻ ω, Psi v k a (G.M hk i ω) ∂(μ σ ρ k) with hE
  have I1 : E + (k:ℝ≥0∞) * ∑ i, ∫⁻ ω, A1 i ω ∂(μ σ ρ k)
      ≤ (k:ℝ≥0∞) * ∑ i, ∫⁻ ω, B1 i ω ∂(μ σ ρ k) := step_a σ ρ hv hk ha G hR
  -- finiteness
  have hint : ∫⁻ t, ENNReal.ofReal (v t / t) ∂τ ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall (fun t ht => div_nonneg (hv.pos t ht).le ht.1.le)))).1
      hv.divint.hasFiniteIntegral).ne
  have B1fin : ∀ i, ∫⁻ ω, B1 i ω ∂(μ σ ρ k) ≠ ⊤ := by
    intro i
    have gm2 : Measurable (fun t : ℝ => ENNReal.ofReal (a t / t * v t)) :=
      ((ha.meas.div measurable_id).mul hv.meas).ennreal_ofReal
    have e2 := fubini_type σ ρ i (fun ω => ENNReal.ofReal (G.q i ω))
      (G.hqm i).ennreal_ofReal _ gm2
    change ∫⁻ ω, ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (a (ω.2 i).1 / (ω.2 i).1 * v (ω.2 i).1)
      ∂(μ σ ρ k) ≠ ⊤
    rw [e2]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hint) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [τ_ae_mem] with t ht
    refine le_trans (mul_le_of_le_one_right' (G.W_le_one σ ρ i t)) ?_
    rw [← ENNReal.ofReal_mul C0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (ha.le t ht) (div_nonneg (hv.pos t ht).le ht.1.le)
  have Bsum : (∑ i, ∫⁻ ω, B1 i ω ∂(μ σ ρ k)) ≠ ⊤ := ENNReal.sum_ne_top.2 (fun i _ => B1fin i)
  have Efin : E ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ktop Bsum) (le_trans (le_add_right le_rfl) I1)
  have qsum : ∀ (ω : S × (Fin (k+1) → ℝ × R)) (c : ℝ≥0∞),
      ∑ i, ENNReal.ofReal (G.q i ω) * c = c := by
    intro ω c
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => G.hq0 i ω), G.hq1,
      ENNReal.ofReal_one, one_mul]
  have Xpfin : ∫⁻ ω, Xp ω ∂(μ σ ρ k) ≠ ⊤ := by
    have gm : Measurable (fun t : ℝ => ENNReal.ofReal (C / t)) :=
      (measurable_const.div measurable_id).ennreal_ofReal
    have hle : ∫⁻ ω, Xp ω ∂(μ σ ρ k) ≤ ∑ i, ∫⁻ ω, ENNReal.ofReal (G.q i ω * G.b i ω)
        * ENNReal.ofReal (C / (ω.2 i).1) ∂(μ σ ρ k) := by
      rw [← lintegral_finsetSum _ (fun i _ => show Measurable (fun ω =>
        ENNReal.ofReal (G.q i ω * G.b i ω) * ENNReal.ofReal (C / (ω.2 i).1)) from
        ((G.hqm i).mul (G.bm i)).ennreal_ofReal.mul (gm.comp (tym i)))]
      refine lintegral_mono_ae ?_
      filter_upwards [types] with ω hty
      have htm := tmx_mem ω hty
      rw [← qsum ω (Xp ω)]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [hXp, hw]
      beta_reduce
      have hp0 := G.p0 ω
      have hat := (ha.pos _ htm).le
      have ht0 := (hty i).1
      rw [G.q_b i ω, ← ENNReal.ofReal_mul (mul_nonneg hat hp0), ← ENNReal.ofReal_mul (G.hq0 i ω),
        ← ENNReal.ofReal_mul (mul_nonneg (G.hq0 i ω) hp0)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (tmx ω)⁻¹ ≤ ((ω.2 i).1)⁻¹ := inv_anti₀ ht0 (le_tmx ω i)
      have h2 := mul_le_mul (ha.le _ htm) h1 (inv_nonneg.2 htm.1.le) C0
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (G.hq0 i ω) hp0)
      rw [div_eq_mul_inv]; linear_combination h3
    refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 (fun i _ => ?_)) hle
    have e1 := fubini_type σ ρ i (fun ω => ENNReal.ofReal (G.q i ω * G.b i ω))
      ((G.hqm i).mul (G.bm i)).ennreal_ofReal _ gm
    rw [e1]
    change ∫⁻ t, ENNReal.ofReal (C / t) * G.Pay σ ρ i t ∂τ ≠ ⊤
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hint) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hR i, τ_ae_mem] with t h ht
    have hP1 : G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) :=
      (le_add_left le_rfl).trans (h.trans (mul_le_of_le_one_right' (G.W_le_one σ ρ i t)))
    refine (mul_le_mul_right hP1 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (div_nonneg C0 ht.1.le), ← ENNReal.ofReal_mul C0]
    congr 1; ring
  -- step (b) and the identity for the largest type
  have eXv : ∫⁻ ω, (ENNReal.ofReal (a (tmx ω) * beta v k (tmx ω))
        + Psi v k a (beta v k (tmx ω))) * w ω ∂(μ σ ρ k) = ∫⁻ ω, Xv ω ∂(μ σ ρ k) := by
    have red : ∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ ω, f (tmx ω) * w ω ∂(μ σ ρ k)
        = (k+1 : ℕ) * ∫⁻ t, ENNReal.ofReal (t^(k-1)) * f t ∂τ := by
      intro f hf
      have hm : Measurable (fun ω => f (tmx ω) * w ω) := (hf.comp tmx_m).mul wm
      rw [μ, lintegral_prod _ hm.aemeasurable]
      have : ∀ s : S, ∫⁻ x, f (tmx (s,x)) * w (s,x) ∂(π ρ k)
          = (k+1 : ℕ) * ∫⁻ t, ENNReal.ofReal (t^(k-1)) * f t ∂τ := fun s => lint_max ρ hk f hf
      simp only [this, lintegral_const, measure_univ, mul_one]
    have f1 : Measurable (fun t => ENNReal.ofReal (a t * beta v k t)) :=
      (ha.meas.mul hbm).ennreal_ofReal
    have f2 : Measurable (fun t => Psi v k a (beta v k t)) := hPm.comp hbm
    rw [red (fun t => ENNReal.ofReal (a t * beta v k t) + Psi v k a (beta v k t)) (f1.add f2), hXv,
      red (fun t => ENNReal.ofReal (a t * v t)) (ha.meas.mul hv.meas).ennreal_ofReal]
    congr 1
    have pm : Measurable (fun t : ℝ => ENNReal.ofReal (t^(k-1))) :=
      (measurable_id.pow_const _).ennreal_ofReal
    have s1 : ∫⁻ t, ENNReal.ofReal (t^(k-1)) * (ENNReal.ofReal (a t * beta v k t)
          + Psi v k a (beta v k t)) ∂τ
        = (∫⁻ t, ENNReal.ofReal (t^(k-1)) * ENNReal.ofReal (a t * beta v k t) ∂τ)
          + ∫⁻ t, ENNReal.ofReal (t^(k-1) * (a t * (v t - beta v k t))) ∂τ := by
      rw [← identity_Psi hv hk ha, ← lintegral_add_left (f := fun t => ENNReal.ofReal (t^(k-1))
        * ENNReal.ofReal (a t * beta v k t)) (pm.mul f1)]
      simp only [mul_add]
    have m3 : Measurable (fun t => ENNReal.ofReal (t^(k-1)) * ENNReal.ofReal (a t * beta v k t)) :=
      pm.mul f1
    rw [s1, ← lintegral_add_left m3]
    refine lintegral_congr_ae ?_
    filter_upwards [τ_ae_mem] with t ht
    have hat := (ha.pos t ht).le
    have hb := (bpos hv hk ht).le
    have hs : 0 ≤ v t - beta v k t := sub_nonneg.2 (hv.beta_le hk ht)
    have htk : 0 ≤ t^(k-1) := pow_nonneg ht.1.le _
    rw [← ENNReal.ofReal_mul htk, ← ENNReal.ofReal_mul htk, ← ENNReal.ofReal_add
      (mul_nonneg htk (mul_nonneg hat hb)) (mul_nonneg htk (mul_nonneg hat hs))]
    congr 1; ring
  have I2 : (k:ℝ≥0∞) * ((∫⁻ ω, XQ ω ∂(μ σ ρ k)) + ∫⁻ ω, Xv ω ∂(μ σ ρ k))
      ≤ E + (k:ℝ≥0∞) * ∫⁻ ω, Xp ω ∂(μ σ ρ k) := by
    have pointwise : ∀ᵐ ω ∂(μ σ ρ k), XQ ω + (ENNReal.ofReal (a (tmx ω) * beta v k (tmx ω))
          + Psi v k a (beta v k (tmx ω))) * w ω
        = Psi v k a (G.p ω) * w ω + Xp ω := by
      filter_upwards [types] with ω hty
      have h := Q_identity hv hk ha (tmx_mem ω hty) (G.p0 ω)
      simp only [hXQ, hXp]
      rw [← add_mul, ← add_mul, ← add_assoc, h]
    have m4 : Measurable (fun ω => Psi v k a (G.p ω) * w ω) := (hPm.comp G.pm).mul wm
    have e : (∫⁻ ω, XQ ω ∂(μ σ ρ k)) + ∫⁻ ω, Xv ω ∂(μ σ ρ k)
        = (∫⁻ ω, Psi v k a (G.p ω) * w ω ∂(μ σ ρ k)) + ∫⁻ ω, Xp ω ∂(μ σ ρ k) := by
      rw [← eXv, ← lintegral_add_left XQm, ← lintegral_add_left m4]
      exact lintegral_congr_ae pointwise
    rw [e, mul_add]
    exact add_le_add (step_b σ ρ hv hk ha G) le_rfl
  have I3 : (∑ i, ∫⁻ ω, A1 i ω ∂(μ σ ρ k)) + (∫⁻ ω, XQ ω ∂(μ σ ρ k))
        + ∫⁻ ω, Xv ω ∂(μ σ ρ k)
      ≤ (∑ i, ∫⁻ ω, B1 i ω ∂(μ σ ρ k)) + ∫⁻ ω, Xp ω ∂(μ σ ρ k) := by
    refine (ENNReal.mul_le_mul_iff_right hk0 ktop).1 ((ENNReal.add_le_add_iff_left Efin).1 ?_)
    have h := add_le_add I1 I2
    rw [add_assoc (∑ i, ∫⁻ ω, A1 i ω ∂(μ σ ρ k)), mul_add, mul_add _ (∑ i, ∫⁻ ω, B1 i ω ∂(μ σ ρ k)),
      ← add_assoc]
    refine h.trans (le_of_eq ?_)
    ring
  -- pointwise comparison
  set L : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun ω => ∑ i, (A1 i ω
    + ENNReal.ofReal (G.q i ω) * (XQ ω + Xv ω)) with hL
  set Rr : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun ω => ∑ i, (B1 i ω
    + ENNReal.ofReal (G.q i ω) * Xp ω) with hRr
  have qm : ∀ i, Measurable (fun ω => ENNReal.ofReal (G.q i ω)) := fun i => (G.hqm i).ennreal_ofReal
  have Lm : Measurable L := Finset.measurable_fun_sum _ (fun i _ =>
    (A1m i).add ((qm i).mul (XQm.add Xvm)))
  have Rm : Measurable Rr := Finset.measurable_fun_sum _ (fun i _ =>
    (B1m i).add ((qm i).mul Xpm))
  have eL : ∫⁻ ω, L ω ∂(μ σ ρ k) = (∑ i, ∫⁻ ω, A1 i ω ∂(μ σ ρ k))
      + (∫⁻ ω, XQ ω ∂(μ σ ρ k)) + ∫⁻ ω, Xv ω ∂(μ σ ρ k) := by
    have : L = fun ω => (∑ i, A1 i ω) + (XQ ω + Xv ω) := by
      funext ω; simp only [hL]; rw [Finset.sum_add_distrib, qsum]
    rw [this, lintegral_add_left (Finset.measurable_fun_sum _ (fun i _ => A1m i)),
      lintegral_finsetSum _ (fun i _ => A1m i), lintegral_add_left XQm, ← add_assoc]
  have eR : ∫⁻ ω, Rr ω ∂(μ σ ρ k) = (∑ i, ∫⁻ ω, B1 i ω ∂(μ σ ρ k))
      + ∫⁻ ω, Xp ω ∂(μ σ ρ k) := by
    have : Rr = fun ω => (∑ i, B1 i ω) + Xp ω := by
      funext ω; simp only [hRr]; rw [Finset.sum_add_distrib, qsum]
    rw [this, lintegral_add_left (Finset.measurable_fun_sum _ (fun i _ => B1m i)),
      lintegral_finsetSum _ (fun i _ => B1m i)]
  have good : ∀ᵐ ω ∂(μ σ ρ k), (∀ i, B1 i ω + ENNReal.ofReal (G.q i ω) * Xp ω
        ≤ A1 i ω + ENNReal.ofReal (G.q i ω) * (XQ ω + Xv ω)) ∧
      (L ω = Rr ω → G.p ω = beta v k (tmx ω)) := by
    have dist : ∀ᵐ ω ∂(μ σ ρ k), ∀ i j : Fin (k+1), i ≠ j → (ω.2 i).1 ≠ (ω.2 j).1 :=
      (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := π ρ k)).ae (types_distinct ρ)
    filter_upwards [types, dist] with ω hty hd
    have htm := tmx_mem ω hty
    have hp0 := G.p0 ω
    have hQ := Q_pos hv hk ha htm hp0
    -- the real forms
    set t := tmx ω with ht
    set p := G.p ω with hp
    set l : ℝ → ℝ := fun x => a x / x with hl
    have l0 : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ l x := fun x hx => div_nonneg (ha.pos x hx).le hx.1.le
    have eA : ∀ i, A1 i ω + ENNReal.ofReal (G.q i ω) * (XQ ω + Xv ω)
        = ENNReal.ofReal (G.q i ω * (p * l (ω.2 i).1 + Qf v k a p t / t + l t * v t)) := by
      intro i
      have q0 := G.hq0 i ω
      have h1 := l0 _ (hty i)
      have h2 : 0 ≤ Qf v k a p t / t := div_nonneg hQ.1 htm.1.le
      have h3 : 0 ≤ l t * v t := mul_nonneg (l0 t htm) (hv.pos t htm).le
      have x1 : XQ ω = ENNReal.ofReal (Qf v k a p t / t) := by
        simp only [hXQ, hw, ← ht, ← hp]
        rw [← ENNReal.ofReal_mul hQ.1, div_eq_mul_inv]
      have x2 : Xv ω = ENNReal.ofReal (l t * v t) := by
        simp only [hXv, hw, ← ht]
        rw [← ENNReal.ofReal_mul (mul_nonneg (ha.pos t htm).le (hv.pos t htm).le)]
        congr 1; simp only [hl]; ring
      have x3 : A1 i ω = ENNReal.ofReal (G.q i ω * p * l (ω.2 i).1) := by
        simp only [hA1, hl]
        rw [G.q_b i ω, ← hp, ← ENNReal.ofReal_mul (mul_nonneg q0 hp0)]
      rw [x1, x2, x3, ← ENNReal.ofReal_add h2 h3, ← ENNReal.ofReal_mul q0,
        ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg q0 hp0) h1) (mul_nonneg q0 (add_nonneg h2 h3))]
      congr 1; ring
    have eB : ∀ i, B1 i ω + ENNReal.ofReal (G.q i ω) * Xp ω
        = ENNReal.ofReal (G.q i ω * (l (ω.2 i).1 * v (ω.2 i).1 + l t * p)) := by
      intro i
      have q0 := G.hq0 i ω
      have h1 : 0 ≤ l (ω.2 i).1 * v (ω.2 i).1 := mul_nonneg (l0 _ (hty i)) (hv.pos _ (hty i)).le
      have h2 : 0 ≤ l t * p := mul_nonneg (l0 t htm) hp0
      have x1 : Xp ω = ENNReal.ofReal (l t * p) := by
        simp only [hXp, hw, ← ht, ← hp]
        rw [← ENNReal.ofReal_mul (mul_nonneg (ha.pos t htm).le hp0)]
        congr 1; simp only [hl]; ring
      have x2 : B1 i ω = ENNReal.ofReal (G.q i ω * (l (ω.2 i).1 * v (ω.2 i).1)) := by
        simp only [hB1, hl]
        rw [← ENNReal.ofReal_mul q0]
      rw [x1, x2, ← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (mul_nonneg q0 h1)
        (mul_nonneg q0 h2)]
      congr 1; ring
    have cmp : ∀ i, l (ω.2 i).1 * v (ω.2 i).1 + l t * p
          ≤ p * l (ω.2 i).1 + Qf v k a p t / t + l t * v t ∧
        ((ω.2 i).1 < t → l (ω.2 i).1 * v (ω.2 i).1 + l t * p
          < p * l (ω.2 i).1 + Qf v k a p t / t + l t * v t) := by
      intro i
      have strict : (ω.2 i).1 < t → l (ω.2 i).1 * v (ω.2 i).1 + l t * p
          < p * l (ω.2 i).1 + Qf v k a p t / t + l t * v t := by
        intro h
        have h1 := hP _ (hty i) t htm h p hp0
        change _ < 1 / t * Qf v k a p t at h1
        have e : a (ω.2 i).1 * (v (ω.2 i).1 - p) / (ω.2 i).1 - a t * (v t - p) / t
            = (l (ω.2 i).1 * v (ω.2 i).1 + l t * p) - (p * l (ω.2 i).1 + l t * v t) := by
          simp only [hl]; ring
        rw [e, one_div_mul_eq_div] at h1
        linarith
      refine ⟨?_, strict⟩
      rcases lt_or_eq_of_le (le_tmx ω i) with h | h
      · exact (strict h).le
      · rw [← ht] at h
        rw [h]
        have : 0 ≤ Qf v k a p t / t := div_nonneg hQ.1 htm.1.le
        linarith
    refine ⟨fun i => ?_, fun heq => ?_⟩
    · rw [eA, eB]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (cmp i).1 (G.hq0 i ω))
    · have hsum : ∑ i, G.q i ω * (l (ω.2 i).1 * v (ω.2 i).1 + l t * p)
          = ∑ i, G.q i ω * (p * l (ω.2 i).1 + Qf v k a p t / t + l t * v t) := by
        have n1 : ∀ i, 0 ≤ G.q i ω * (l (ω.2 i).1 * v (ω.2 i).1 + l t * p) := fun i =>
          mul_nonneg (G.hq0 i ω) (add_nonneg (mul_nonneg (l0 _ (hty i)) (hv.pos _ (hty i)).le)
            (mul_nonneg (l0 t htm) hp0))
        have n2 : ∀ i, 0 ≤ G.q i ω * (p * l (ω.2 i).1 + Qf v k a p t / t + l t * v t) := fun i =>
          mul_nonneg (G.hq0 i ω) (add_nonneg (add_nonneg (mul_nonneg hp0 (l0 _ (hty i)))
            (div_nonneg hQ.1 htm.1.le)) (mul_nonneg (l0 t htm) (hv.pos t htm).le))
        simp only [hL, hRr, eA, eB] at heq
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => n2 i),
          ← ENNReal.ofReal_sum_of_nonneg (fun i _ => n1 i),
          ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg (fun i _ => n2 i))
            (Finset.sum_nonneg (fun i _ => n1 i))] at heq
        exact heq.symm
      have each := (Finset.sum_eq_sum_iff_of_le (fun i _ =>
        mul_le_mul_of_nonneg_left (cmp i).1 (G.hq0 i ω))).1 hsum
      have : ∃ i, G.q i ω ≠ 0 := by
        by_contra h
        push Not at h
        have h1 := G.hq1 ω
        simp [h] at h1
      obtain ⟨i, hi⟩ := this
      have h1 := mul_left_cancel₀ hi (each i (Finset.mem_univ i))
      have h2 : (ω.2 i).1 = t := by
        refine le_antisymm (le_tmx ω i) (not_lt.1 (fun h => ?_))
        exact absurd h1 ((cmp i).2 h).ne
      rw [h2] at h1
      have h3 : Qf v k a p t / t = 0 := by linarith
      exact hQ.2 ((div_eq_zero_iff.1 h3).resolve_right htm.1.ne')
  have Rfin : ∫⁻ ω, Rr ω ∂(μ σ ρ k) ≠ ⊤ := by
    rw [eR]; exact ENNReal.add_ne_top.2 ⟨Bsum, Xpfin⟩
  have hle : Rr ≤ᵐ[μ σ ρ k] L := by
    filter_upwards [good] with ω h
    exact Finset.sum_le_sum (fun i _ => h.1 i)
  have heq := ae_eq_of_ae_le_of_lintegral_le hle Rfin Lm.aemeasurable (by rw [eL, eR]; exact I3)
  filter_upwards [heq, good] with ω h1 h2
  exact h2.2 h1.symm

/-- **Theorem 1.**  Under (P) every play without regret against the one bid `β(t)` bids `β(type)`. -/
theorem theorem1 : ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1 := by
  have hmax := max_bid σ ρ hv hk ha G hP hR
  have hbm := beta_meas (k := k) hv
  have types : ∀ᵐ ω ∂(μ σ ρ k), ∀ i, (ω.2 i).1 ∈ Ioo (0:ℝ) 1 := types_ae_μ σ ρ
  -- if all others are lower, the highest type is i's
  have top : ∀ (i : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)),
      (∀ j, j ≠ i → (ω.2 j).1 < (ω.2 i).1) → tmx ω = (ω.2 i).1 := by
    intro i ω h
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ (fun j _ => ?_)) (le_tmx ω i)
    by_cases c : j = i
    · rw [c]
    · exact (h j c).le
  have m1 : Measurable (fun z : S × (ℝ × R) => beta v k z.2.1) :=
    hbm.comp (measurable_fst.comp measurable_snd)
  have upper : ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω ≤ beta v k (ω.2 i).1 := by
    intro i
    have h := others_null σ ρ i {z : S × (ℝ × R) | beta v k z.2.1 < G.B i z}
      (measurableSet_lt m1 (G.hBm i)) (by
        filter_upwards [hmax] with ω hω hlow hmem
        rw [top i ω hlow] at hω
        exact absurd (hω ▸ G.b_le_p i ω) (not_le.2 hmem))
    filter_upwards [h] with ω hω
    exact not_lt.1 hω
  intro i
  have lower : ∀ᵐ ω ∂(μ σ ρ k), beta v k (ω.2 i).1 ≤ G.b i ω := by
    have h := others_null σ ρ i {z : S × (ℝ × R) | G.B i z < beta v k z.2.1}
      (measurableSet_lt (G.hBm i) m1) (by
        filter_upwards [hmax, ae_all_iff.2 upper, types] with ω hω hu hty hlow hmem
        rw [top i ω hlow] at hω
        have : G.p ω < beta v k (ω.2 i).1 := by
          refine (Finset.sup'_lt_iff Finset.univ_nonempty).2 (fun j _ => ?_)
          by_cases c : j = i
          · rw [c]; exact hmem
          · exact (hu j).trans_lt (hv.beta_strict hk (Ioo_subset_Icc_self (hty j))
              (Ioo_subset_Icc_self (hty i)) (hlow j c))
        exact absurd hω this.ne)
    filter_upwards [h] with ω hω
    exact not_lt.1 hω
  filter_upwards [upper i, lower] with ω h1 h2
  exact le_antisymm h1 h2

end Main

/-- No regret against every fixed bid implies no regret against `β(t)`. -/
lemma noRegretBeta_of_noRegret {v : ℝ → ℝ} (hv : Inc v) (hk : 1 ≤ k) (G : Play k S R)
    (h : G.NoRegret σ ρ hk v) : G.NoRegretBeta σ ρ hk v := by
  intro i
  filter_upwards [h i, τ_ae_mem] with t ht htI
  exact ht.2 _ (hv.beta_nonneg hk htI.1.le htI.2.le) (hv.beta_lt hk htI htI.1)

/-- **The equilibrium satisfies the hypotheses** (every fixed bid, hence also `β(t)`). -/
theorem equilibrium {v : ℝ → ℝ} (hv : Inc v) (hk : 1 ≤ k) :
    ∃ G : Play k S R, (∀ i y, G.B i y = usualB v k y) ∧ G.NoRegret σ ρ hk v ∧
      G.NoRegretBeta σ ρ hk v := by
  obtain ⟨G, h1, _, h3⟩ := usual_noRegret σ ρ hk hv
  exact ⟨G, h1, h3, noRegretBeta_of_noRegret σ ρ hv hk G h3⟩

/-! ## 2.1: `v(t)/t` strictly increasing (no differentiability needed) -/

theorem ratio_unique {v : ℝ → ℝ} (hv : Inc v) (hk : 1 ≤ k)
    (hV : StrictMonoOn (fun t => v t / t) (Ioo 0 1)) (G : Play k S R)
    (hR : G.NoRegretBeta σ ρ hk v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1 := by
  set a : ℝ → ℝ := fun t => 1 - (v t / t) / (4 * (1 + v t / t)) with hadef
  have V0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 < v t / t := fun t ht => div_pos (hv.pos t ht) ht.1
  have key : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1,
      a s - a t = (v t / t - v s / s) / (4 * (1 + v s / s) * (1 + v t / t)) := by
    intro s hs t ht
    have h1 : (1 + v s / s) ≠ 0 := by have := V0 s hs; positivity
    have h2 : (1 + v t / t) ≠ 0 := by have := V0 t ht; positivity
    simp only [hadef]
    generalize v s / s = x at *
    generalize v t / t = y at *
    field_simp; ring
  have apos : ∀ t ∈ Ioo (0:ℝ) 1, 3/4 < a t := by
    intro t ht
    have h := V0 t ht
    have : (v t / t) / (4 * (1 + v t / t)) < 1/4 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    simp only [hadef]; linarith
  have aanti : StrictAntiOn a (Ioo 0 1) := by
    intro s hs t ht h
    have := key s hs t ht
    have h1 := V0 s hs
    have h2 := V0 t ht
    have : 0 < a s - a t := by
      rw [this]; exact div_pos (sub_pos.2 (hV hs ht h)) (by positivity)
    linarith
  have ha : Wt a 1 := by
    have m : Measurable (fun t => v t / t) := hv.meas.div measurable_id
    refine ⟨measurable_const.sub (m.div (measurable_const.mul (measurable_const.add m))), aanti,
      fun t ht => by have := apos t ht; linarith, fun t ht => ?_⟩
    have h := V0 t ht
    have : 0 ≤ (v t / t) / (4 * (1 + v t / t)) := div_nonneg h.le (by positivity)
    simp only [hadef]; linarith
  refine theorem1 σ ρ hv hk ha G (fun s hs t ht h p hp => ?_) hR
  have hQ := (Q_pos hv hk ha ht hp).1
  have rhs : 0 ≤ 1 / t * ∫ z in p..beta v k t, (Aw v k a z - a t) :=
    mul_nonneg (div_nonneg zero_le_one ht.1.le) hQ
  refine lt_of_lt_of_le ?_ rhs
  have e : a s * (v s - p) / s - a t * (v t - p) / t
      = (a s - a t) * (v s / s) - a t * (v t / t - v s / s) - p * (a s / s - a t / t) := by ring
  have h1 := V0 s hs
  have h2 := V0 t ht
  have hd : 0 < v t / t - v s / s := sub_pos.2 (hV hs ht h)
  have t1 : (a s - a t) * (v s / s) ≤ (v t / t - v s / s) / 4 := by
    rw [key s hs t ht, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : v s / s ≤ (1 + v s / s) * (1 + v t / t) := by
      nlinarith [mul_pos h1 h2]
    have := mul_le_mul_of_nonneg_left this hd.le
    linear_combination this
  have t2 : (v t / t - v s / s) * (3/4) ≤ (v t / t - v s / s) * a t :=
    mul_le_mul_of_nonneg_left (apos t ht).le hd.le
  have t3 : 0 ≤ p * (a s / s - a t / t) := by
    refine mul_nonneg hp (sub_nonneg.2 ?_)
    have h4 : a t ≤ a s := (aanti hs ht h).le
    have h5 : 0 ≤ a t := by have := apos t ht; linarith
    exact div_le_div₀ (h5.trans h4) h4 hs.1 h.le
  rw [e]; linarith

/-! ## 2.2: a law with a unique equilibrium whose `v(t)/t` decreases -/

noncomputable def V22 (t : ℝ) : ℝ := if t ≤ 1/2 then t else 1/2 - (t - 1/2)/500
noncomputable def v22 (t : ℝ) : ℝ := if t ≤ 1/2 then t^2 else t * (1/2 - (t - 1/2)/500)
noncomputable def r22 (t : ℝ) : ℝ := min (max (4*t - 1) 0) 1
noncomputable def a22 (t : ℝ) : ℝ := 1 - t/1000 - r22 t / 4

lemma v22_eq (t : ℝ) : v22 t = t * V22 t := by
  unfold v22 V22; split <;> ring

lemma v22_div {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : v22 t / t = V22 t := by
  rw [v22_eq, mul_div_cancel_left₀ _ ht.1.ne']

lemma V22_bounds {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < V22 t ∧ V22 t ≤ 1/2 := by
  unfold V22
  split
  · exact ⟨ht.1, by assumption⟩
  · constructor <;> linarith [ht.2]

lemma inc22 : Inc v22 := by
  have vm : Measurable v22 :=
    Measurable.ite measurableSet_Iic (measurable_id.pow_const 2)
      (measurable_id.mul (measurable_const.sub ((measurable_id.sub measurable_const).div_const _)))
  refine ⟨vm, fun t ht => ?_, ?_, ?_⟩
  · rw [v22_eq]; exact mul_pos ht.1 (V22_bounds ht).1
  · intro x hx y hy h
    unfold v22
    split <;> split
    · exact pow_lt_pow_left₀ h hx.1.le two_ne_zero
    · rename_i h1 h2
      have h3 : x^2 ≤ 1/4 := by nlinarith [hx.1]
      have h4 : (1:ℝ)/4 < y * (1/2 - (y - 1/2)/500) := by
        have : 0 < (y - 1/2) * (1/2 - y/500) :=
          mul_pos (by linarith [not_le.1 h2]) (by linarith [hy.2])
        nlinarith
      linarith
    · rename_i h1 h2
      exact absurd (le_trans h.le h2) h1
    · rename_i h1 h2
      have : 0 < (y - x) * (1/2 + 1/1000 - (x + y)/500) :=
        mul_pos (by linarith) (by linarith [hx.2, hy.2])
      nlinarith
  · refine Integrable.mono' (integrable_const (1:ℝ)) ?_ ?_
    · exact (vm.div measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall (fun t ht => ?_))
      have h := V22_bounds ht
      rw [Real.norm_eq_abs, v22_div ht, abs_of_pos h.1]
      linarith

lemma ratio22_not_mono : ¬ MonotoneOn (fun t => v22 t / t) (Ioo 0 1) := by
  intro h
  have h1 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h2 : (3/4 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h3 := h h1 h2 (by norm_num)
  simp only [v22_div h1, v22_div h2, V22] at h3
  norm_num at h3

lemma r22_mono : Monotone r22 := fun x y h =>
  min_le_min (max_le_max (by linarith) le_rfl) le_rfl

lemma r22_lip {s t : ℝ} (h : s ≤ t) : r22 t - r22 s ≤ 4 * (t - s) := by
  unfold r22
  have h1 : max (4*t-1) 0 ≤ max (4*s-1) 0 + 4*(t-s) := by
    refine max_le ?_ ?_
    · have := le_max_left (4*s-1) 0; linarith
    · have := le_max_right (4*s-1) 0; linarith
  have h2 : min (max (4*t-1) 0) 1 ≤ min (max (4*s-1) 0 + 4*(t-s)) (1 + 4*(t-s)) :=
    min_le_min h1 (by linarith)
  rw [min_add_add_right] at h2
  linarith

lemma r22_one {t : ℝ} (h : 1/2 ≤ t) : r22 t = 1 := by
  unfold r22
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]

lemma r22_low {s : ℝ} (h : s ≤ 1/2) : 1 - r22 s ≤ 4 * (1/2 - s) := by
  have h1 := r22_lip h
  rw [r22_one le_rfl] at h1
  linarith

lemma a22_bounds {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 749/1000 ≤ a22 t ∧ a22 t ≤ 1 := by
  have h1 : 0 ≤ r22 t := le_min (le_max_right _ _) zero_le_one
  have h2 : r22 t ≤ 1 := min_le_right _ _
  unfold a22
  constructor <;> linarith [ht.1, ht.2]

lemma wt22 : Wt a22 1 := by
  have m : Measurable a22 := by
    unfold a22 r22
    exact (measurable_const.sub (measurable_id.div_const _)).sub
      (((((measurable_id.const_mul 4).sub_const 1).max measurable_const).min
        measurable_const).div_const _)
  refine ⟨m, fun s hs t ht h => ?_, fun t ht => ?_, fun t ht => (a22_bounds ht).2⟩
  · have := r22_mono h.le
    unfold a22; linarith
  · have := (a22_bounds ht).1; linarith

lemma beta22 (hk : 1 ≤ k) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1/2) :
    beta v22 k t = k / (k+2) * t^2 := by
  have e : ∫ r in Ioo 0 t, r^(k-1) * v22 r = ∫ r in Ioo 0 t, r^(k+1) := by
    refine setIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
    have hr2 : r ≤ 1/2 := hr.2.le.trans h1
    unfold v22
    rw [if_pos hr2, ← pow_add, show k - 1 + 2 = k + 1 by omega]
  unfold beta
  rw [e, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0.le, integral_pow,
    zero_pow (by omega), sub_zero]
  have htk : t^k ≠ 0 := pow_ne_zero _ h0.ne'
  have e2 : t^(k+1+1) = t^k * t^2 := by rw [← pow_add]
  rw [e2]; push_cast; field_simp; ring

/-- (P) holds for the law of 2.2, for every number of bidders. -/
theorem condP22 (hk : 1 ≤ k) : CondP v22 k a22 := by
  intro s hs t ht h p hp
  have hv := inc22
  have ha := wt22
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hQ := Q_pos hv hk ha ht hp
  set D := a22 s - a22 t with hD
  have hD0 : 0 ≤ D := sub_nonneg.2 (ha.anti hs ht h).le
  have at0 := (a22_bounds ht).1
  have at1 := (a22_bounds ht).2
  have Vs := V22_bounds hs
  have eL : a22 s * (v22 s - p) / s - a22 t * (v22 t - p) / t
      = D * V22 s - a22 t * (V22 t - V22 s) - p * (a22 s / s - a22 t / t) := by
    have hs0 := hs.1.ne'
    have ht0 := ht.1.ne'
    rw [v22_eq, v22_eq, hD]; field_simp; ring
  have hpterm : a22 t * (t - s) ≤ a22 s / s - a22 t / t := by
    have hs0 := hs.1
    have ht0 := ht.1
    have h1 : a22 t * (1/s - 1/t) ≤ a22 s / s - a22 t / t := by
      have : a22 t / s ≤ a22 s / s := div_le_div_of_nonneg_right (by linarith) hs0.le
      have e : a22 t * (1/s - 1/t) = a22 t / s - a22 t / t := by ring
      rw [e]; linarith
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) h1
    rw [div_sub_div _ _ hs0.ne' ht0.ne', one_mul, mul_one, le_div_iff₀ (mul_pos hs0 ht0)]
    have : s * t ≤ 1 := mul_le_one₀ hs.2.le ht0.le ht.2.le
    exact mul_le_of_le_one_right (by linarith) this
  have pt0 : 0 ≤ a22 s / s - a22 t / t := le_trans (mul_nonneg (by linarith) (by linarith)) hpterm
  have rhs0 : 0 ≤ 1 / t * ∫ z in p..beta v22 k t, (Aw v22 k a22 z - a22 t) :=
    mul_nonneg (div_nonneg zero_le_one ht.1.le) hQ.1
  rcases le_or_gt t (1/2) with c1 | c1
  · -- case 1
    have hVt : V22 t = t := if_pos c1
    have hVs : V22 s = s := if_pos (h.le.trans c1)
    have hDle : D ≤ 1001/1000 * (t - s) := by
      have := r22_lip h.le
      rw [hD]; unfold a22; linarith
    have h1 : D * V22 s ≤ 1001/1000 * (t - s) * (1/2) :=
      mul_le_mul hDle Vs.2 Vs.1.le (by linarith)
    have h2 : 749/1000 * (t - s) ≤ a22 t * (V22 t - V22 s) := by
      rw [hVt, hVs]; exact mul_le_mul_of_nonneg_right at0 (by linarith)
    have h3 := mul_nonneg hp pt0
    refine lt_of_lt_of_le ?_ rhs0
    rw [eL]; linarith
  -- t > 1/2
  have hVt : V22 t = 1/2 - (t - 1/2)/500 := if_neg (not_le.2 c1)
  have pfree : D * V22 s - a22 t * (V22 t - V22 s) ≤ 18/10000 ∧
      D * V22 s - a22 t * (V22 t - V22 s) ≤ 35/10000 * (t - s) := by
    have rt := r22_one c1.le
    rcases le_or_gt (V22 s) (V22 t) with c2 | c2
    · -- case 2
      have hs2 : s ≤ 1/2 := by
        by_contra hc
        have : V22 s = 1/2 - (s - 1/2)/500 := if_neg hc
        rw [this, hVt] at c2; linarith
      have hVs : V22 s = s := if_pos hs2
      have hDle : D ≤ (t - s)/1000 + (1/2 - s) := by
        have := r22_low hs2
        rw [hD]; unfold a22; rw [rt]; linarith
      have h1 : D * s ≤ ((t - s)/1000 + (1/2 - s)) * s :=
        mul_le_mul_of_nonneg_right hDle hs.1.le
      have h2 : (1/2 - s) * (s/1000 + s - a22 t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h3 : (t - 1/2) * (s/1000 + a22 t/500) ≤ (t - 1/2) * (25/10000) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have key : D * V22 s - a22 t * (V22 t - V22 s) ≤ (t - 1/2) * (25/10000) := by
        rw [hVs, hVt]; nlinarith
      exact ⟨key.trans (by linarith [ht.2]), key.trans (by linarith)⟩
    · -- case 3
      have hsV : 499/1000 < s := by
        rcases le_or_gt s (1/2) with c | c
        · have : V22 s = s := if_pos c
          rw [this, hVt] at c2; linarith [ht.2]
        · linarith
      have main : V22 s - V22 t ≤ (t - s)/500 ∧ D ≤ (1/1000 + 1/500) * (t - s) := by
        rcases le_or_gt (1/2) s with c | c
        · have e1 : V22 s = 1/2 - (s - 1/2)/500 := by
            rcases eq_or_lt_of_le c with e | e
            · rw [← e]; unfold V22; norm_num
            · exact if_neg (not_le.2 e)
          have e2 : D = (t - s)/1000 := by
            rw [hD]; unfold a22; rw [rt, r22_one c]; ring
          rw [e1, hVt, e2]; constructor <;> linarith
        · have e1 : V22 s = s := if_pos c.le
          rw [e1] at c2
          have e2 : 1/2 - s < (t - 1/2)/500 := by rw [hVt] at c2; linarith
          have hDle : D ≤ (t - s)/1000 + (1/2 - s) := by
            have := r22_low c.le
            rw [hD]; unfold a22; rw [rt]; linarith
          rw [e1, hVt]; constructor <;> linarith
      have h1 : D * V22 s ≤ (1/1000 + 1/500) * (t - s) * (1/2) :=
        mul_le_mul main.2 Vs.2 Vs.1.le (by linarith)
      have h2 : a22 t * (V22 s - V22 t) ≤ 1 * (V22 s - V22 t) :=
        mul_le_mul_of_nonneg_right at1 (by linarith)
      have key : D * V22 s - a22 t * (V22 t - V22 s) ≤ 35/10000 * (t - s) := by
        have : a22 t * (V22 t - V22 s) = -(a22 t * (V22 s - V22 t)) := by ring
        rw [this]; linarith [main.1]
      exact ⟨key.trans (by linarith [ht.2]), key⟩
  have hb4 : beta v22 k (1/4) = k / (k+2) * (1/4)^2 := beta22 hk (by norm_num) (by norm_num)
  have hb48 : 1/48 ≤ beta v22 k (1/4) := by
    rw [hb4]
    have : (1:ℝ)/3 ≤ k / (k+2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  rcases le_or_gt p (beta v22 k (1/4) / 2) with c | c
  · have h4 : (1/4:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h4t : (1/4:ℝ) < t := by linarith
    have hbt : beta v22 k (1/4) < beta v22 k t :=
      (hv.beta_strict hk) (Ioo_subset_Icc_self h4) (Ioo_subset_Icc_self ht) h4t
    have ea : a22 (1/4) - a22 t = 1/4 + (t - 1/4)/1000 := by
      have e1 : r22 (1/4) = 0 := by unfold r22; norm_num
      unfold a22; rw [e1, r22_one c1.le]; ring
    have hgap : 1/4 ≤ a22 (1/4) - a22 t := by rw [ea]; linarith
    have hint : ∀ x y, IntervalIntegrable (fun z => Aw v22 k a22 z - a22 t) volume x y :=
      fun x y => (Aii ha x y).sub intervalIntegrable_const
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint p (beta v22 k (1/4))) (hint (beta v22 k (1/4)) (beta v22 k t))
    have hrest : 0 ≤ ∫ z in beta v22 k (1/4)..beta v22 k t, (Aw v22 k a22 z - a22 t) := by
      refine (intervalIntegral.integral_mono_on_of_le_Ioo hbt.le
        (intervalIntegrable_const (c := (0:ℝ))) (hint _ _) (fun z hz => ?_)).trans' (by simp)
      exact (sub_pos.2 (A_above hv hk ha ht ((bpos hv hk h4).trans hz.1) hz.2)).le
    have hpb : p ≤ beta v22 k (1/4) := by linarith [bpos hv hk h4]
    have hfirst : (beta v22 k (1/4) - p) * (a22 (1/4) - a22 t)
        ≤ ∫ z in p..beta v22 k (1/4), (Aw v22 k a22 z - a22 t) := by
      have h5 := intervalIntegral.integral_mono_on hpb
        (intervalIntegrable_const (c := a22 (1/4) - a22 t)) (hint _ _) (fun z hz => by
          have := Aanti (v := v22) (k := k) ha hz.2
          rw [A_beta hv hk ha h4] at this
          exact sub_le_sub_right this _)
      rwa [intervalIntegral.integral_const, smul_eq_mul] at h5
    have hbig : 1/384 ≤ ∫ z in p..beta v22 k t, (Aw v22 k a22 z - a22 t) := by
      rw [← hsplit]
      have h6 : (1/96) * (1/4) ≤ (beta v22 k (1/4) - p) * (a22 (1/4) - a22 t) :=
        mul_le_mul (by linarith) hgap (by norm_num) (by linarith)
      linarith
    have hinv : 1 ≤ 1/t := by rw [le_div_iff₀ ht.1]; linarith [ht.2]
    have h7 := le_mul_of_one_le_left (le_trans (by norm_num) hbig) hinv
    have h8 := mul_nonneg hp pt0
    rw [eL]; linarith [pfree.1]
  · refine lt_of_lt_of_le ?_ rhs0
    have h96 : 1/96 < p := by linarith
    have h1 : (1/96) * (749/1000 * (t - s)) ≤ p * (a22 s / s - a22 t / t) :=
      mul_le_mul h96.le (le_trans (mul_le_mul_of_nonneg_right at0 (by linarith)) hpterm)
        (mul_nonneg (by norm_num) (by linarith)) hp
    rw [eL]; linarith [pfree.2]

/-- **2.2.**  The law has a unique equilibrium and `v(t)/t` is not nondecreasing. -/
theorem law22 (hk : 1 ≤ k) :
    Inc v22 ∧ ¬ MonotoneOn (fun t => v22 t / t) (Ioo 0 1) ∧
    (∀ G : Play k S R, G.NoRegretBeta σ ρ hk v22 →
      ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v22 k (ω.2 i).1) ∧
    ∃ G : Play k S R, G.NoRegret σ ρ hk v22 ∧ G.NoRegretBeta σ ρ hk v22 := by
  refine ⟨inc22, ratio22_not_mono, fun G hR => theorem1 σ ρ inc22 hk wt22 G (condP22 hk) hR, ?_⟩
  obtain ⟨G, _, h1, h2⟩ := equilibrium (S := S) (R := R) σ ρ inc22 hk
  exact ⟨G, h1, h2⟩

/-- **The statement "uniqueness implies `v(t)/t` nondecreasing" is false**, for every `N ≥ 2`,
also when uniqueness is read with regret against every fixed bid. -/
theorem uniqueness_does_not_force_monotone_ratio (hk : 1 ≤ k) :
    ¬ ∀ v : ℝ → ℝ, Inc v →
      (∀ G : Play k S R, G.NoRegret σ ρ hk v →
        ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1) →
      MonotoneOn (fun t => v t / t) (Ioo 0 1) := by
  intro h
  exact ratio22_not_mono (h v22 inc22 (fun G hR =>
    theorem1 σ ρ inc22 hk wt22 G (condP22 hk) (noRegretBeta_of_noRegret σ ρ inc22 hk G hR)))

end B81N

/-! Truncated normal laws with mean parameter at most zero force the equilibrium. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace B81N
open B73

/-- Unnormalised distribution function of the density `f` on `[0, ∞)`. -/
noncomputable def cum (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, f y

/-- `v` is the quantile function of the law with density `f / Z` on the positive half-line:
the value of type `t` is the point where the distribution function equals `t`. -/
def Quant (f : ℝ → ℝ) (Z : ℝ) (v : ℝ → ℝ) : Prop :=
  Measurable v ∧ ∀ t ∈ Ioo (0:ℝ) 1, 0 < v t ∧ cum f (v t) = t * Z

section Density
variable {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ y, 0 < f y) (ha : StrictAntiOn f (Ici 0))
include hf

lemma cum_sub (x y : ℝ) : cum f y - cum f x = ∫ z in x..y, f z := by
  unfold cum
  rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]

lemma cum_cont : Continuous (cum f) :=
  intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable _ _) 0

include h0 in
lemma cum_strictMono : StrictMono (cum f) := by
  intro x y h
  have := intervalIntegral.intervalIntegral_pos_of_pos (hf.intervalIntegrable x y) h0 h
  rw [← cum_sub hf] at this
  linarith

include ha in
/-- A strictly decreasing density has a strictly decreasing average `F x / x`. -/
lemma cum_avg {x y : ℝ} (hx : 0 < x) (hxy : x < y) : cum f y * x < cum f x * y := by
  have hy : x ∈ Ici (0:ℝ) := hx.le
  have h1 : 0 < ∫ z in (0:ℝ)..x, (f z - f x) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hf.sub continuous_const).intervalIntegrable _ _)
      (fun z hz => sub_pos.2 (ha (show (0:ℝ) ≤ z from hz.1.le) hy hz.2)) hx
  have h2 : 0 < ∫ z in x..y, (f x - f z) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_const.sub hf).intervalIntegrable _ _)
      (fun z hz => sub_pos.2 (ha hy (show (0:ℝ) ≤ z from (hx.trans hz.1).le) hz.1)) hxy
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
    smul_eq_mul, sub_zero] at h1
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
    ← cum_sub hf] at h2
  change 0 < cum f x - x * f x at h1
  have hyx : 0 < y - x := sub_pos.2 hxy
  have h3 := mul_lt_mul_of_pos_right (show cum f y - cum f x < (y - x) * f x by linarith) hx
  have h4 := mul_lt_mul_of_pos_left (show x * f x < cum f x by linarith) hyx
  nlinarith

variable {Z : ℝ} {v : ℝ → ℝ} (hZ : 0 < Z)
include h0 hZ

lemma quant_strict (hv : Quant f Z v) : StrictMonoOn v (Ioo 0 1) := by
  intro s hs t ht hst
  have h : cum f (v s) < cum f (v t) := by
    rw [(hv.2 s hs).2, (hv.2 t ht).2]; exact mul_lt_mul_of_pos_right hst hZ
  exact (cum_strictMono hf h0).lt_iff_lt.1 h

include ha in
lemma quant_ratio (hv : Quant f Z v) : StrictMonoOn (fun t => v t / t) (Ioo 0 1) := by
  intro s hs t ht hst
  have h := cum_avg hf ha (hv.2 s hs).1 (quant_strict hf h0 hZ hv hs ht hst)
  rw [(hv.2 s hs).2, (hv.2 t ht).2] at h
  have h' : t * v s < s * v t := by
    refine lt_of_mul_lt_mul_left ?_ hZ.le
    linear_combination h
  change v s / s < v t / t
  rw [div_lt_div_iff₀ hs.1 ht.1]
  linear_combination h'

lemma quant_exists (h : ∀ t ∈ Ioo (0:ℝ) 1, ∃ x, 0 < x ∧ cum f x = t * Z) :
    ∃ v, Quant f Z v := by
  set w : Ioo (0:ℝ) 1 → ℝ := fun t => (h t t.2).choose with hw
  have wm : Monotone w := by
    intro s t hst
    refine (cum_strictMono hf h0).le_iff_le.1 ?_
    rw [(h s s.2).choose_spec.2, (h t t.2).choose_spec.2]
    exact mul_le_mul_of_nonneg_right hst hZ.le
  refine ⟨Function.extend Subtype.val w 0,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurable_extend wm.measurable
      measurable_const, fun t ht => ?_⟩
  have e : Function.extend Subtype.val w 0 t = w ⟨t, ht⟩ :=
    Subtype.val_injective.extend_apply w 0 ⟨t, ht⟩
  rw [e]
  exact (h t ht).choose_spec

/-- The quantile function really has the stated law. -/
lemma quant_law (hv : Quant f Z v) {x : ℝ} (hx : 0 < x) (hxZ : cum f x < Z) :
    τ {t | v t ≤ x} = ENNReal.ofReal (cum f x / Z) := by
  have hx0 : 0 ≤ cum f x := by
    have := (cum_strictMono hf h0) hx
    have e : cum f 0 = 0 := intervalIntegral.integral_same
    linarith
  have hlt : cum f x / Z < 1 := (div_lt_one hZ).2 hxZ
  have e : {t | v t ≤ x} ∩ Ioo (0:ℝ) 1 = Ioc 0 (cum f x / Z) := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2.1, (le_div_iff₀ hZ).2 ?_⟩
      rw [← (hv.2 t h2).2]
      exact (cum_strictMono hf h0).monotone h1
    · rintro ⟨h1, h2⟩
      have ht : t ∈ Ioo (0:ℝ) 1 := ⟨h1, h2.trans_lt hlt⟩
      refine ⟨(cum_strictMono hf h0).le_iff_le.1 ?_, ht⟩
      rw [(hv.2 t ht).2]
      exact (le_div_iff₀ hZ).1 h2
  change (volume.restrict (Ioo (0:ℝ) 1)) {t | v t ≤ x} = _
  rw [Measure.restrict_apply (show MeasurableSet {t | v t ≤ x} from
    measurableSet_le hv.1 measurable_const), e, Real.volume_Ioc, sub_zero]

include ha

/-- Finite support `[0, B]`: the quantile function satisfies every hypothesis. -/
lemma inc_bounded {B : ℝ} (hv : Quant f (cum f B) v) (hZB : Z = cum f B) : Inc v := by
  subst hZB
  have hvB : ∀ t ∈ Ioo (0:ℝ) 1, v t < B := by
    intro t ht
    refine (cum_strictMono hf h0).lt_iff_lt.1 ?_
    rw [(hv.2 t ht).2]
    exact mul_lt_of_lt_one_left hZ ht.2
  have half : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hv.1, fun t ht => (hv.2 t ht).1, quant_strict hf h0 hZ hv, ?_⟩
  refine IntegrableOn.of_bound (C := 2 * B) measure_Ioo_lt_top
    (hv.1.div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall (fun t ht => ?_))
  rw [Real.norm_of_nonneg (div_nonneg (hv.2 t ht).1.le ht.1.le)]
  rcases le_or_gt t (1/2) with c | c
  · have h1 := (quant_ratio hf h0 ha hZ hv).monotoneOn ht half c
    have h2 := hvB _ half
    refine h1.trans ?_
    change v (1/2) / (1/2) ≤ 2 * B
    linarith
  · rw [div_le_iff₀ ht.1]
    have h2 := hvB t ht
    have h3 := (hv.2 t ht).1
    nlinarith

/-- Infinite support: a finite second moment gives `∫ v t / t < ∞`. -/
lemma inc_unbounded (hfi : IntegrableOn f (Ioi 0)) (h2i : IntegrableOn (fun y => y^2 * f y) (Ioi 0))
    (hZi : Z = ∫ y in Ioi 0, f y) (hv : Quant f Z v) : Inc v := by
  have half : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set M := ∫ y in Ioi (0:ℝ), y^2 * f y with hM
  have M0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi
    (fun y _ => mul_nonneg (sq_nonneg _) (h0 y).le)
  have tail : ∀ t ∈ Ioo (0:ℝ) 1, v t ≤ Real.sqrt (M / Z) * (1 - t) ^ (-(1/2):ℝ) := by
    intro t ht
    set x := v t with hx
    have hx0 : 0 < x := (hv.2 t ht).1
    have hfx : IntegrableOn f (Ioi x) := hfi.mono_set (Ioi_subset_Ioi hx0.le)
    have h2x : IntegrableOn (fun y => y^2 * f y) (Ioi x) := h2i.mono_set (Ioi_subset_Ioi hx0.le)
    have e : cum f x + ∫ y in Ioi x, f y = Z := by
      rw [hZi]; exact intervalIntegral.integral_interval_add_Ioi hfi hfx
    rw [(hv.2 t ht).2] at e
    have h1 : x^2 * ∫ y in Ioi x, f y ≤ M := by
      rw [← integral_const_mul]
      refine le_trans (setIntegral_mono_on (hfx.const_mul _) h2x measurableSet_Ioi
        (fun y hy => ?_)) (setIntegral_mono_set h2i
          (Eventually.of_forall (fun y => mul_nonneg (sq_nonneg _) (h0 y).le))
          (Eventually.of_forall (fun y (hy : y ∈ Ioi x) => Ioi_subset_Ioi hx0.le hy)))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0.le (le_of_lt hy) 2) (h0 y).le
    have ht1 : 0 < 1 - t := sub_pos.2 ht.2
    have h3 : x^2 ≤ (M / Z) / (1 - t) := by
      rw [le_div_iff₀ ht1, le_div_iff₀ hZ]
      have : ∫ y in Ioi x, f y = (1 - t) * Z := by linear_combination e
      rw [this] at h1
      linear_combination h1
    have h4 := Real.le_sqrt_of_sq_le h3
    rw [Real.sqrt_div (div_nonneg M0 hZ.le)] at h4
    rw [Real.rpow_neg ht1.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact h4
  refine ⟨hv.1, fun t ht => (hv.2 t ht).1, quant_strict hf h0 hZ hv, ?_⟩
  have hg : IntegrableOn (fun t => 2 * v (1/2)
      + 2 * Real.sqrt (M / Z) * (1 - t) ^ (-(1/2):ℝ)) (Ioo 0 1) := by
    refine (integrableOn_const (by simp)).add (Integrable.const_mul ?_ _)
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1/2))
      (by norm_num)).comp_sub_left 1
    rw [sub_zero, sub_self] at h
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h.symm
  refine hg.mono' (hv.1.div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall (fun t ht => ?_))
  rw [Real.norm_of_nonneg (div_nonneg (hv.2 t ht).1.le ht.1.le)]
  have p1 : 0 ≤ 2 * v (1/2) := by have := (hv.2 _ half).1; positivity
  have p2 : 0 ≤ 2 * Real.sqrt (M / Z) * (1 - t) ^ (-(1/2):ℝ) := by
    have : 0 ≤ (1 - t) ^ (-(1/2):ℝ) := Real.rpow_nonneg (sub_nonneg.2 ht.2.le) _
    positivity
  rcases le_or_gt t (1/2) with c | c
  · have h1 := (quant_ratio hf h0 ha hZ hv).monotoneOn ht half c
    refine h1.trans ?_
    change v (1/2) / (1/2) ≤ _
    linarith
  · have h1 : v t / t ≤ 2 * v t := by
      rw [div_le_iff₀ ht.1]
      have h3 := (hv.2 t ht).1
      nlinarith
    have h2 := tail t ht
    linarith

end Density

/-- The normal density with mean parameter `m` and standard deviation `sd`, without the constant
(the constant cancels in the conditioned law). -/
noncomputable def normalKernel (m sd : ℝ) (y : ℝ) : ℝ := Real.exp (-(y - m)^2 / (2 * sd^2))

section Normal
variable {m sd : ℝ} (hm : m ≤ 0) (hsd : 0 < sd)

lemma nk_cont : Continuous (normalKernel m sd) := by unfold normalKernel; fun_prop

lemma nk_pos (y : ℝ) : 0 < normalKernel m sd y := Real.exp_pos _

include hm hsd

lemma nk_anti : StrictAntiOn (normalKernel m sd) (Ici 0) := by
  intro x hx y _ hxy
  unfold normalKernel
  have hx0 : (0:ℝ) ≤ x := hx
  refine Real.exp_lt_exp.2 (div_lt_div_of_pos_right (neg_lt_neg ?_) (by positivity))
  exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero

lemma nk_le {y : ℝ} (hy : 0 ≤ y) :
    normalKernel m sd y ≤ Real.exp (-(1 / (2 * sd^2)) * y^2) := by
  unfold normalKernel
  refine Real.exp_le_exp.2 ?_
  have h : y^2 ≤ (y - m)^2 := pow_le_pow_left₀ hy (by linarith) 2
  have := div_le_div_of_nonneg_right h (show (0:ℝ) ≤ 2 * sd^2 by positivity)
  rw [neg_div, neg_mul, one_div_mul_eq_div]
  linarith

lemma nk_int : IntegrableOn (normalKernel m sd) (Ioi 0) := by
  have b0 : (0:ℝ) < 1 / (2 * sd^2) := by positivity
  refine (integrable_exp_neg_mul_sq b0).integrableOn.mono'
    nk_cont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun y hy => ?_))
  rw [Real.norm_of_nonneg (nk_pos y).le]
  exact nk_le hm hsd (le_of_lt hy)

lemma nk_int2 : IntegrableOn (fun y => y^2 * normalKernel m sd y) (Ioi 0) := by
  have b0 : (0:ℝ) < 1 / (2 * sd^2) := by positivity
  refine (integrable_rpow_mul_exp_neg_mul_sq b0 (s := 2) (by norm_num)).integrableOn.mono'
    ((continuous_pow 2).mul nk_cont).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun y hy => ?_))
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (nk_pos y).le), Real.rpow_two]
  exact mul_le_mul_of_nonneg_left (nk_le hm hsd (le_of_lt hy)) (sq_nonneg _)

end Normal

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- **A normal law with mean parameter at most 0, conditioned on `[0, B]`, forces the equilibrium.**
The quantile function exists; every such function has the conditioned law, satisfies the hypotheses,
has `v t / t` strictly increasing, every play without regret against `β(t)` bids `β(type)`, and such a
play exists (with no regret against every fixed bid). -/
theorem truncNormal_bounded {m sd B : ℝ} (hm : m ≤ 0) (hsd : 0 < sd) (hB : 0 < B) (hk : 1 ≤ k) :
    (∃ v, Quant (normalKernel m sd) (cum (normalKernel m sd) B) v) ∧
    ∀ v, Quant (normalKernel m sd) (cum (normalKernel m sd) B) v →
      (∀ x ∈ Ioo 0 B, τ {t | v t ≤ x}
        = ENNReal.ofReal (cum (normalKernel m sd) x / cum (normalKernel m sd) B)) ∧
      Inc v ∧ StrictMonoOn (fun t => v t / t) (Ioo 0 1) ∧
      (∀ G : Play k S R, G.NoRegretBeta σ ρ hk v →
        ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1) ∧
      ∃ G : Play k S R, G.NoRegret σ ρ hk v ∧ G.NoRegretBeta σ ρ hk v := by
  have hf : Continuous (normalKernel m sd) := nk_cont
  have h0 : ∀ y, 0 < normalKernel m sd y := nk_pos
  have ha := nk_anti hm hsd
  have c0 : cum (normalKernel m sd) 0 = 0 := intervalIntegral.integral_same
  have hZ : 0 < cum (normalKernel m sd) B := by
    have := cum_strictMono hf h0 hB
    rwa [c0] at this
  constructor
  · refine quant_exists hf h0 hZ (fun t ht => ?_)
    have h := intermediate_value_Ioo hB.le (cum_cont hf).continuousOn
      (show t * cum (normalKernel m sd) B ∈ Ioo (cum (normalKernel m sd) 0)
          (cum (normalKernel m sd) B) from
        ⟨by rw [c0]; exact mul_pos ht.1 hZ, mul_lt_of_lt_one_left hZ ht.2⟩)
    obtain ⟨x, hx, e⟩ := h
    exact ⟨x, hx.1, e⟩
  · intro v hv
    have hI := inc_bounded hf h0 ha hZ hv rfl
    have hr := quant_ratio hf h0 ha hZ hv
    obtain ⟨G, _, h1, h2⟩ := equilibrium σ ρ hI hk
    exact ⟨fun x hx => quant_law hf h0 hZ hv hx.1 (cum_strictMono hf h0 hx.2), hI, hr,
      fun G hG => ratio_unique σ ρ hI hk hr G hG, G, h1, h2⟩

/-- The same for the normal law conditioned on `[0, ∞)`. -/
theorem truncNormal_halfline {m sd : ℝ} (hm : m ≤ 0) (hsd : 0 < sd) (hk : 1 ≤ k) :
    (∃ v, Quant (normalKernel m sd) (∫ y in Ioi 0, normalKernel m sd y) v) ∧
    ∀ v, Quant (normalKernel m sd) (∫ y in Ioi 0, normalKernel m sd y) v →
      (∀ x, 0 < x → τ {t | v t ≤ x}
        = ENNReal.ofReal (cum (normalKernel m sd) x / ∫ y in Ioi 0, normalKernel m sd y)) ∧
      Inc v ∧ StrictMonoOn (fun t => v t / t) (Ioo 0 1) ∧
      (∀ G : Play k S R, G.NoRegretBeta σ ρ hk v →
        ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1) ∧
      ∃ G : Play k S R, G.NoRegret σ ρ hk v ∧ G.NoRegretBeta σ ρ hk v := by
  have hf : Continuous (normalKernel m sd) := nk_cont
  have h0 : ∀ y, 0 < normalKernel m sd y := nk_pos
  have ha := nk_anti hm hsd
  have hfi := nk_int hm hsd
  have c0 : cum (normalKernel m sd) 0 = 0 := intervalIntegral.integral_same
  set Z := ∫ y in Ioi 0, normalKernel m sd y with hZdef
  have lim : Tendsto (cum (normalKernel m sd)) atTop (𝓝 Z) :=
    intervalIntegral_tendsto_integral_Ioi 0 hfi tendsto_id
  have below : ∀ x, cum (normalKernel m sd) x < Z := by
    intro x
    refine lt_of_lt_of_le (cum_strictMono hf h0 (show x < x + 1 by linarith)) ?_
    exact (cum_strictMono hf h0).monotone.ge_of_tendsto lim _
  have hZ : 0 < Z := c0 ▸ below 0
  constructor
  · refine quant_exists hf h0 hZ (fun t ht => ?_)
    have htZ : t * Z < Z := mul_lt_of_lt_one_left hZ ht.2
    obtain ⟨B, hBt, hB⟩ := ((lim.eventually_const_lt htZ).and (eventually_gt_atTop 0)).exists
    obtain ⟨x, hx, e⟩ := intermediate_value_Ioo hB.le (cum_cont hf).continuousOn
      (show t * Z ∈ Ioo (cum (normalKernel m sd) 0) (cum (normalKernel m sd) B) from
        ⟨by rw [c0]; exact mul_pos ht.1 hZ, hBt⟩)
    exact ⟨x, hx.1, e⟩
  · intro v hv
    have hI := inc_unbounded hf h0 ha hZ hfi (nk_int2 hm hsd) hZdef hv
    have hr := quant_ratio hf h0 ha hZ hv
    obtain ⟨G, _, h1, h2⟩ := equilibrium σ ρ hI hk
    exact ⟨fun x hx => quant_law hf h0 hZ hv hx (below x), hI, hr,
      fun G hG => ratio_unique σ ρ hI hk hr G hG, G, h1, h2⟩

end B81N
