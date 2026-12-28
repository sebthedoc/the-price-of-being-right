import Mathlib

/-!
# A second no-regret play of the first-price auction with values F(x) = x^2

Two bidders, type `t` uniform on (0,1), value `val t = sqrt t`.  With probability 3/25 the public price
is uniform on [0,1/4], with probability 1/10 uniform on [1/4,1/2], otherwise it is the usual round.
In a price round a bidder whose value reaches the price bids the price, the others bid 2/3 of the value.

Main results (end of file, namespace `B91`):
* `second_play`, `second_play_noRegret`, `second_play_any_tie` : no gain from any fixed bid;
* `second_play_revenue` : expected price 718867/1536000;
* `equilibrium_noRegret`, `equilibrium_bids`, `equilibrium_revenue` : 8/15 in the same model.

Parts: (1) model of the earlier files, namespace `B73`; (2) the polynomial inequality
`S_nonneg`, written by a script (Bernstein certificates); (3) the play.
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



set_option linter.unusedVariables false

namespace B91

/-- `z` clipped to `[a,b]`. -/
noncomputable def cl (a b z : ℝ) : ℝ := max a (min z b)

lemma cl_lo {a b z : ℝ} (h : z ≤ a) (hab : a ≤ b) : cl a b z = a := by
  unfold cl; rw [max_eq_left]; exact le_trans (min_le_left _ _) h
lemma cl_hi {a b z : ℝ} (h : b ≤ z) (hab : a ≤ b) : cl a b z = b := by
  unfold cl; rw [min_eq_right h, max_eq_right hab]
lemma cl_mid {a b z : ℝ} (h1 : a ≤ z) (h2 : z ≤ b) : cl a b z = z := by
  unfold cl; rw [min_eq_left h2, max_eq_right h1]

/-- Antiderivative in the price `c` of `(x-c)(1+c^2)/2 - x^3/3`. -/
noncomputable def Fk (x c : ℝ) : ℝ := (x/2 - x^3/3) * c - c^2/4 + x * c^3/6 - c^4/8

/-- Contribution of one price step `[a,b]`, per unit density. -/
noncomputable def Tk (a b x y : ℝ) : ℝ :=
  Fk x (cl a b x) - Fk x a - (x - 2*y/3) *
    ((cl a b (2*y/3) - a) + ((cl a b y)^3 - (cl a b (2*y/3))^3)/3 - y^2 * (cl a b y - a))

/-- Payoff of following minus payoff of the fixed bid `2y/3`, for value `x`, when the price is
uniform on `[0,1/4]` with probability `w1` and on `[1/4,1/2]` with probability `w2`. -/
noncomputable def Sform (w1 w2 x y : ℝ) : ℝ :=
  x^3/3 - (x - 2*y/3) * y^2 + 4 * w1 * Tk 0 (1/4) x y + 4 * w2 * Tk (1/4) (1/2) x y

noncomputable def nearS (x y : ℝ) : ℝ :=
      (16/75:ℝ) * x^0 * y^2 +
      (2/3:ℝ) * x^0 * y^3 +
      (-496/2025:ℝ) * x^0 * y^4 +
      (-8/25:ℝ) * x^1 * y^1 +
      (-1:ℝ) * x^1 * y^2 +
      (248/675:ℝ) * x^1 * y^3 +
      (3/25:ℝ) * x^2 * y^0 +
      (1/3:ℝ) * x^3 * y^0 +
      (-7/50:ℝ) * x^4 * y^0

noncomputable def nearR (x r : ℝ) : ℝ :=
      (3/25:ℝ) * x^0 * r^0 +
      (-8/25:ℝ) * x^0 * r^1 +
      (16/75:ℝ) * x^0 * r^2 +
      (1/3:ℝ) * x^1 * r^0 +
      (-1:ℝ) * x^1 * r^2 +
      (2/3:ℝ) * x^1 * r^3 +
      (-7/50:ℝ) * x^2 * r^0 +
      (248/675:ℝ) * x^2 * r^3 +
      (-496/2025:ℝ) * x^2 * r^4

noncomputable def cell0_0P (x y : ℝ) : ℝ :=
      (16/75:ℝ) * x^0 * y^2 +
      (2/3:ℝ) * x^0 * y^3 +
      (-496/2025:ℝ) * x^0 * y^4 +
      (-8/25:ℝ) * x^1 * y^1 +
      (-1:ℝ) * x^1 * y^2 +
      (248/675:ℝ) * x^1 * y^3 +
      (3/25:ℝ) * x^2 * y^0 +
      (1/3:ℝ) * x^3 * y^0 +
      (-7/50:ℝ) * x^4 * y^0

noncomputable def cell0_1P (x y : ℝ) : ℝ :=
      (1/3600:ℝ) * x^0 * y^1 +
      (16/75:ℝ) * x^0 * y^2 +
      (49/75:ℝ) * x^0 * y^3 +
      (-424/2025:ℝ) * x^0 * y^4 +
      (-1/2400:ℝ) * x^1 * y^0 +
      (-8/25:ℝ) * x^1 * y^1 +
      (-49/50:ℝ) * x^1 * y^2 +
      (212/675:ℝ) * x^1 * y^3 +
      (3/25:ℝ) * x^2 * y^0 +
      (1/3:ℝ) * x^3 * y^0 +
      (-7/50:ℝ) * x^4 * y^0

noncomputable def cell1_0P (x y : ℝ) : ℝ :=
      (-33/25600:ℝ) * x^0 * y^0 +
      (16/75:ℝ) * x^0 * y^2 +
      (2/3:ℝ) * x^0 * y^3 +
      (-496/2025:ℝ) * x^0 * y^4 +
      (49/4800:ℝ) * x^1 * y^0 +
      (-8/25:ℝ) * x^1 * y^1 +
      (-1:ℝ) * x^1 * y^2 +
      (248/675:ℝ) * x^1 * y^3 +
      (1/10:ℝ) * x^2 * y^0 +
      (49/150:ℝ) * x^3 * y^0 +
      (-7/60:ℝ) * x^4 * y^0

noncomputable def cell1_1P (x y : ℝ) : ℝ :=
      (-33/25600:ℝ) * x^0 * y^0 +
      (1/3600:ℝ) * x^0 * y^1 +
      (16/75:ℝ) * x^0 * y^2 +
      (49/75:ℝ) * x^0 * y^3 +
      (-424/2025:ℝ) * x^0 * y^4 +
      (47/4800:ℝ) * x^1 * y^0 +
      (-8/25:ℝ) * x^1 * y^1 +
      (-49/50:ℝ) * x^1 * y^2 +
      (212/675:ℝ) * x^1 * y^3 +
      (1/10:ℝ) * x^2 * y^0 +
      (49/150:ℝ) * x^3 * y^0 +
      (-7/60:ℝ) * x^4 * y^0

noncomputable def cell1_2P (x y : ℝ) : ℝ :=
      (-33/25600:ℝ) * x^0 * y^0 +
      (1/75:ℝ) * x^0 * y^1 +
      (8/45:ℝ) * x^0 * y^2 +
      (49/75:ℝ) * x^0 * y^3 +
      (-248/1215:ℝ) * x^0 * y^4 +
      (-47/4800:ℝ) * x^1 * y^0 +
      (-4/15:ℝ) * x^1 * y^1 +
      (-49/50:ℝ) * x^1 * y^2 +
      (124/405:ℝ) * x^1 * y^3 +
      (1/10:ℝ) * x^2 * y^0 +
      (49/150:ℝ) * x^3 * y^0 +
      (-7/60:ℝ) * x^4 * y^0

noncomputable def cell1_3P (x y : ℝ) : ℝ :=
      (-33/25600:ℝ) * x^0 * y^0 +
      (11/450:ℝ) * x^0 * y^1 +
      (8/45:ℝ) * x^0 * y^2 +
      (13/25:ℝ) * x^0 * y^3 +
      (-32/1215:ℝ) * x^0 * y^4 +
      (-127/4800:ℝ) * x^1 * y^0 +
      (-4/15:ℝ) * x^1 * y^1 +
      (-39/50:ℝ) * x^1 * y^2 +
      (16/405:ℝ) * x^1 * y^3 +
      (1/10:ℝ) * x^2 * y^0 +
      (49/150:ℝ) * x^3 * y^0 +
      (-7/60:ℝ) * x^4 * y^0

noncomputable def cell2_0P (x y : ℝ) : ℝ :=
      (-753/25600:ℝ) * x^0 * y^0 +
      (16/75:ℝ) * x^0 * y^2 +
      (2/3:ℝ) * x^0 * y^3 +
      (-496/2025:ℝ) * x^0 * y^4 +
      (569/4800:ℝ) * x^1 * y^0 +
      (-8/25:ℝ) * x^1 * y^1 +
      (-1:ℝ) * x^1 * y^2 +
      (248/675:ℝ) * x^1 * y^3 +
      (13/50:ℝ) * x^3 * y^0

noncomputable def cell2_1P (x y : ℝ) : ℝ :=
      (-753/25600:ℝ) * x^0 * y^0 +
      (1/3600:ℝ) * x^0 * y^1 +
      (16/75:ℝ) * x^0 * y^2 +
      (49/75:ℝ) * x^0 * y^3 +
      (-424/2025:ℝ) * x^0 * y^4 +
      (189/1600:ℝ) * x^1 * y^0 +
      (-8/25:ℝ) * x^1 * y^1 +
      (-49/50:ℝ) * x^1 * y^2 +
      (212/675:ℝ) * x^1 * y^3 +
      (13/50:ℝ) * x^3 * y^0

noncomputable def cell2_2P (x y : ℝ) : ℝ :=
      (-753/25600:ℝ) * x^0 * y^0 +
      (1/75:ℝ) * x^0 * y^1 +
      (8/45:ℝ) * x^0 * y^2 +
      (49/75:ℝ) * x^0 * y^3 +
      (-248/1215:ℝ) * x^0 * y^4 +
      (473/4800:ℝ) * x^1 * y^0 +
      (-4/15:ℝ) * x^1 * y^1 +
      (-49/50:ℝ) * x^1 * y^2 +
      (124/405:ℝ) * x^1 * y^3 +
      (13/50:ℝ) * x^3 * y^0

noncomputable def cell2_3P (x y : ℝ) : ℝ :=
      (-753/25600:ℝ) * x^0 * y^0 +
      (11/450:ℝ) * x^0 * y^1 +
      (8/45:ℝ) * x^0 * y^2 +
      (13/25:ℝ) * x^0 * y^3 +
      (-32/1215:ℝ) * x^0 * y^4 +
      (131/1600:ℝ) * x^1 * y^0 +
      (-4/15:ℝ) * x^1 * y^1 +
      (-39/50:ℝ) * x^1 * y^2 +
      (16/405:ℝ) * x^1 * y^3 +
      (13/50:ℝ) * x^3 * y^0

noncomputable def cell2_4P (x y : ℝ) : ℝ :=
      (-753/25600:ℝ) * x^0 * y^0 +
      (11/75:ℝ) * x^0 * y^1 +
      (13/25:ℝ) * x^0 * y^3 +
      (-487/4800:ℝ) * x^1 * y^0 +
      (-39/50:ℝ) * x^1 * y^2 +
      (13/50:ℝ) * x^3 * y^0

lemma box1 {x r : ℝ} (a : (0:ℝ) ≤ x) (b : x ≤ (1/12:ℝ)) (c : (0:ℝ) ≤ r) (d : r ≤ (3/4:ℝ)) :
    0 ≤ nearR x r := by
  have h1 : 0 ≤ x - (0:ℝ) := by linarith
  have h2 : 0 ≤ (1/12:ℝ) - x := by linarith
  have h3 : 0 ≤ r - (0:ℝ) := by linarith
  have h4 : 0 ≤ (3/4:ℝ) - r := by linarith
  have h : 0 ≤ (4096/75:ℝ) * (x - (0:ℝ))^0 * ((1/12:ℝ) - x)^2 * (r - (0:ℝ))^0 * ((3/4:ℝ) - r)^4 +
      (8192/75:ℝ) * (x - (0:ℝ))^0 * ((1/12:ℝ) - x)^2 * (r - (0:ℝ))^1 * ((3/4:ℝ) - r)^3 +
      (4096/75:ℝ) * (x - (0:ℝ))^0 * ((1/12:ℝ) - x)^2 * (r - (0:ℝ))^2 * ((3/4:ℝ) - r)^2 +
      (246784/2025:ℝ) * (x - (0:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (0:ℝ))^0 * ((3/4:ℝ) - r)^4 +
      (544768/2025:ℝ) * (x - (0:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (0:ℝ))^1 * ((3/4:ℝ) - r)^3 +
      (110528/675:ℝ) * (x - (0:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (0:ℝ))^2 * ((3/4:ℝ) - r)^2 +
      (1504/81:ℝ) * (x - (0:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (0:ℝ))^3 * ((3/4:ℝ) - r)^1 +
      (160/81:ℝ) * (x - (0:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (0:ℝ))^4 * ((3/4:ℝ) - r)^0 +
      (135296/2025:ℝ) * (x - (0:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (0:ℝ))^0 * ((3/4:ℝ) - r)^4 +
      (12800/81:ℝ) * (x - (0:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (0:ℝ))^1 * ((3/4:ℝ) - r)^3 +
      (71872/675:ℝ) * (x - (0:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (0:ℝ))^2 * ((3/4:ℝ) - r)^2 +
      (35008/2025:ℝ) * (x - (0:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (0:ℝ))^3 * ((3/4:ℝ) - r)^1 +
      (16/9:ℝ) * (x - (0:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (0:ℝ))^4 * ((3/4:ℝ) - r)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold nearR; ring

lemma box2 {x r : ℝ} (a : (0:ℝ) ≤ x) (b : x ≤ (1/24:ℝ)) (c : (3/4:ℝ) ≤ r) (d : r ≤ (9/8:ℝ)) :
    0 ≤ nearR x r := by
  have h1 : 0 ≤ x - (0:ℝ) := by linarith
  have h2 : 0 ≤ (1/24:ℝ) - x := by linarith
  have h3 : 0 ≤ r - (3/4:ℝ) := by linarith
  have h4 : 0 ≤ (9/8:ℝ) - r := by linarith
  have h : 0 ≤ (65536/75:ℝ) * (x - (0:ℝ))^0 * ((1/24:ℝ) - x)^2 * (r - (3/4:ℝ))^2 * ((9/8:ℝ) - r)^2 +
      (131072/75:ℝ) * (x - (0:ℝ))^0 * ((1/24:ℝ) - x)^2 * (r - (3/4:ℝ))^3 * ((9/8:ℝ) - r)^1 +
      (65536/75:ℝ) * (x - (0:ℝ))^0 * ((1/24:ℝ) - x)^2 * (r - (3/4:ℝ))^4 * ((9/8:ℝ) - r)^0 +
      (5120/81:ℝ) * (x - (0:ℝ))^1 * ((1/24:ℝ) - x)^1 * (r - (3/4:ℝ))^0 * ((9/8:ℝ) - r)^4 +
      (6656/81:ℝ) * (x - (0:ℝ))^1 * ((1/24:ℝ) - x)^1 * (r - (3/4:ℝ))^1 * ((9/8:ℝ) - r)^3 +
      (1147648/675:ℝ) * (x - (0:ℝ))^1 * ((1/24:ℝ) - x)^1 * (r - (3/4:ℝ))^2 * ((9/8:ℝ) - r)^2 +
      (6985088/2025:ℝ) * (x - (0:ℝ))^1 * ((1/24:ℝ) - x)^1 * (r - (3/4:ℝ))^3 * ((9/8:ℝ) - r)^1 +
      (3580544/2025:ℝ) * (x - (0:ℝ))^1 * ((1/24:ℝ) - x)^1 * (r - (3/4:ℝ))^4 * ((9/8:ℝ) - r)^0 +
      (4864/81:ℝ) * (x - (0:ℝ))^2 * ((1/24:ℝ) - x)^0 * (r - (3/4:ℝ))^0 * ((9/8:ℝ) - r)^4 +
      (148736/2025:ℝ) * (x - (0:ℝ))^2 * ((1/24:ℝ) - x)^0 * (r - (3/4:ℝ))^1 * ((9/8:ℝ) - r)^3 +
      (4096/5:ℝ) * (x - (0:ℝ))^2 * ((1/24:ℝ) - x)^0 * (r - (3/4:ℝ))^2 * ((9/8:ℝ) - r)^2 +
      (1147456/675:ℝ) * (x - (0:ℝ))^2 * ((1/24:ℝ) - x)^0 * (r - (3/4:ℝ))^3 * ((9/8:ℝ) - r)^1 +
      (603376/675:ℝ) * (x - (0:ℝ))^2 * ((1/24:ℝ) - x)^0 * (r - (3/4:ℝ))^4 * ((9/8:ℝ) - r)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold nearR; ring

lemma box3 {x r : ℝ} (a : (0:ℝ) ≤ x) (b : x ≤ (1/24:ℝ)) (c : (9/8:ℝ) ≤ r) (d : r ≤ (3/2:ℝ)) :
    0 ≤ nearR x r := by
  have h1 : 0 ≤ x - (0:ℝ) := by linarith
  have h2 : 0 ≤ (1/24:ℝ) - x := by linarith
  have h3 : 0 ≤ r - (9/8:ℝ) := by linarith
  have h4 : 0 ≤ (3/2:ℝ) - r := by linarith
  have h : 0 ≤ (65536/75:ℝ) * (x - (0:ℝ))^0 * ((1/24:ℝ) - x)^2 * (r - (9/8:ℝ))^0 * ((3/2:ℝ) - r)^4 +
      (131072/25:ℝ) * (x - (0:ℝ))^0 * ((1/24:ℝ) - x)^2 * (r - (9/8:ℝ))^1 * ((3/2:ℝ) - r)^3 +
      (851968/75:ℝ) * (x - (0:ℝ))^0 * ((1/24:ℝ) - x)^2 * (r - (9/8:ℝ))^2 * ((3/2:ℝ) - r)^2 +
      (262144/25:ℝ) * (x - (0:ℝ))^0 * ((1/24:ℝ) - x)^2 * (r - (9/8:ℝ))^3 * ((3/2:ℝ) - r)^1 +
      (262144/75:ℝ) * (x - (0:ℝ))^0 * ((1/24:ℝ) - x)^2 * (r - (9/8:ℝ))^4 * ((3/2:ℝ) - r)^0 +
      (3580544/2025:ℝ) * (x - (0:ℝ))^1 * ((1/24:ℝ) - x)^1 * (r - (9/8:ℝ))^0 * ((3/2:ℝ) - r)^4 +
      (21659264/2025:ℝ) * (x - (0:ℝ))^1 * ((1/24:ℝ) - x)^1 * (r - (9/8:ℝ))^1 * ((3/2:ℝ) - r)^3 +
      (15821824/675:ℝ) * (x - (0:ℝ))^1 * ((1/24:ℝ) - x)^1 * (r - (9/8:ℝ))^2 * ((3/2:ℝ) - r)^2 +
      (44361728/2025:ℝ) * (x - (0:ℝ))^1 * ((1/24:ℝ) - x)^1 * (r - (9/8:ℝ))^3 * ((3/2:ℝ) - r)^1 +
      (14974976/2025:ℝ) * (x - (0:ℝ))^1 * ((1/24:ℝ) - x)^1 * (r - (9/8:ℝ))^4 * ((3/2:ℝ) - r)^0 +
      (603376/675:ℝ) * (x - (0:ℝ))^2 * ((1/24:ℝ) - x)^0 * (r - (9/8:ℝ))^0 * ((3/2:ℝ) - r)^4 +
      (3679552/675:ℝ) * (x - (0:ℝ))^2 * ((1/24:ℝ) - x)^0 * (r - (9/8:ℝ))^1 * ((3/2:ℝ) - r)^3 +
      (301824/25:ℝ) * (x - (0:ℝ))^2 * ((1/24:ℝ) - x)^0 * (r - (9/8:ℝ))^2 * ((3/2:ℝ) - r)^2 +
      (23102464/2025:ℝ) * (x - (0:ℝ))^2 * ((1/24:ℝ) - x)^0 * (r - (9/8:ℝ))^3 * ((3/2:ℝ) - r)^1 +
      (2627584/675:ℝ) * (x - (0:ℝ))^2 * ((1/24:ℝ) - x)^0 * (r - (9/8:ℝ))^4 * ((3/2:ℝ) - r)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold nearR; ring

lemma box4 {x r : ℝ} (a : (1/24:ℝ) ≤ x) (b : x ≤ (1/12:ℝ)) (c : (3/4:ℝ) ≤ r) (d : r ≤ (9/8:ℝ)) :
    0 ≤ nearR x r := by
  have h1 : 0 ≤ x - (1/24:ℝ) := by linarith
  have h2 : 0 ≤ (1/12:ℝ) - x := by linarith
  have h3 : 0 ≤ r - (3/4:ℝ) := by linarith
  have h4 : 0 ≤ (9/8:ℝ) - r := by linarith
  have h : 0 ≤ (4864/81:ℝ) * (x - (1/24:ℝ))^0 * ((1/12:ℝ) - x)^2 * (r - (3/4:ℝ))^0 * ((9/8:ℝ) - r)^4 +
      (148736/2025:ℝ) * (x - (1/24:ℝ))^0 * ((1/12:ℝ) - x)^2 * (r - (3/4:ℝ))^1 * ((9/8:ℝ) - r)^3 +
      (4096/5:ℝ) * (x - (1/24:ℝ))^0 * ((1/12:ℝ) - x)^2 * (r - (3/4:ℝ))^2 * ((9/8:ℝ) - r)^2 +
      (1147456/675:ℝ) * (x - (1/24:ℝ))^0 * ((1/12:ℝ) - x)^2 * (r - (3/4:ℝ))^3 * ((9/8:ℝ) - r)^1 +
      (603376/675:ℝ) * (x - (1/24:ℝ))^0 * ((1/12:ℝ) - x)^2 * (r - (3/4:ℝ))^4 * ((9/8:ℝ) - r)^0 +
      (14336/81:ℝ) * (x - (1/24:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (3/4:ℝ))^0 * ((9/8:ℝ) - r)^4 +
      (15872/75:ℝ) * (x - (1/24:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (3/4:ℝ))^1 * ((9/8:ℝ) - r)^3 +
      (1064192/675:ℝ) * (x - (1/24:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (3/4:ℝ))^2 * ((9/8:ℝ) - r)^2 +
      (6784384/2025:ℝ) * (x - (1/24:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (3/4:ℝ))^3 * ((9/8:ℝ) - r)^1 +
      (3659968/2025:ℝ) * (x - (1/24:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (3/4:ℝ))^4 * ((9/8:ℝ) - r)^0 +
      (1024/9:ℝ) * (x - (1/24:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (3/4:ℝ))^0 * ((9/8:ℝ) - r)^4 +
      (262144/2025:ℝ) * (x - (1/24:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (3/4:ℝ))^1 * ((9/8:ℝ) - r)^3 +
      (506368/675:ℝ) * (x - (1/24:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (3/4:ℝ))^2 * ((9/8:ℝ) - r)^2 +
      (667648/405:ℝ) * (x - (1/24:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (3/4:ℝ))^3 * ((9/8:ℝ) - r)^1 +
      (1848896/2025:ℝ) * (x - (1/24:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (3/4:ℝ))^4 * ((9/8:ℝ) - r)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold nearR; ring

lemma box5 {x r : ℝ} (a : (1/24:ℝ) ≤ x) (b : x ≤ (1/12:ℝ)) (c : (9/8:ℝ) ≤ r) (d : r ≤ (3/2:ℝ)) :
    0 ≤ nearR x r := by
  have h1 : 0 ≤ x - (1/24:ℝ) := by linarith
  have h2 : 0 ≤ (1/12:ℝ) - x := by linarith
  have h3 : 0 ≤ r - (9/8:ℝ) := by linarith
  have h4 : 0 ≤ (3/2:ℝ) - r := by linarith
  have h : 0 ≤ (603376/675:ℝ) * (x - (1/24:ℝ))^0 * ((1/12:ℝ) - x)^2 * (r - (9/8:ℝ))^0 * ((3/2:ℝ) - r)^4 +
      (3679552/675:ℝ) * (x - (1/24:ℝ))^0 * ((1/12:ℝ) - x)^2 * (r - (9/8:ℝ))^1 * ((3/2:ℝ) - r)^3 +
      (301824/25:ℝ) * (x - (1/24:ℝ))^0 * ((1/12:ℝ) - x)^2 * (r - (9/8:ℝ))^2 * ((3/2:ℝ) - r)^2 +
      (23102464/2025:ℝ) * (x - (1/24:ℝ))^0 * ((1/12:ℝ) - x)^2 * (r - (9/8:ℝ))^3 * ((3/2:ℝ) - r)^1 +
      (2627584/675:ℝ) * (x - (1/24:ℝ))^0 * ((1/12:ℝ) - x)^2 * (r - (9/8:ℝ))^4 * ((3/2:ℝ) - r)^0 +
      (3659968/2025:ℝ) * (x - (1/24:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (9/8:ℝ))^0 * ((3/2:ℝ) - r)^4 +
      (4499072/405:ℝ) * (x - (1/24:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (9/8:ℝ))^1 * ((3/2:ℝ) - r)^3 +
      (16775168/675:ℝ) * (x - (1/24:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (9/8:ℝ))^2 * ((3/2:ℝ) - r)^2 +
      (48048128/2025:ℝ) * (x - (1/24:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (9/8:ℝ))^3 * ((3/2:ℝ) - r)^1 +
      (16556032/2025:ℝ) * (x - (1/24:ℝ))^1 * ((1/12:ℝ) - x)^1 * (r - (9/8:ℝ))^4 * ((3/2:ℝ) - r)^0 +
      (1848896/2025:ℝ) * (x - (1/24:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (9/8:ℝ))^0 * ((3/2:ℝ) - r)^4 +
      (11452928/2025:ℝ) * (x - (1/24:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (9/8:ℝ))^1 * ((3/2:ℝ) - r)^3 +
      (8621056/675:ℝ) * (x - (1/24:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (9/8:ℝ))^2 * ((3/2:ℝ) - r)^2 +
      (2768896/225:ℝ) * (x - (1/24:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (9/8:ℝ))^3 * ((3/2:ℝ) - r)^1 +
      (8658944/2025:ℝ) * (x - (1/24:ℝ))^2 * ((1/12:ℝ) - x)^0 * (r - (9/8:ℝ))^4 * ((3/2:ℝ) - r)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold nearR; ring

lemma box6 {x r : ℝ} (a : (1/12:ℝ) ≤ x) (b : x ≤ (1/6:ℝ)) (c : (0:ℝ) ≤ r) (d : r ≤ (3/4:ℝ)) :
    0 ≤ nearR x r := by
  have h1 : 0 ≤ x - (1/12:ℝ) := by linarith
  have h2 : 0 ≤ (1/6:ℝ) - x := by linarith
  have h3 : 0 ≤ r - (0:ℝ) := by linarith
  have h4 : 0 ≤ (3/4:ℝ) - r := by linarith
  have h : 0 ≤ (135296/2025:ℝ) * (x - (1/12:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (0:ℝ))^0 * ((3/4:ℝ) - r)^4 +
      (12800/81:ℝ) * (x - (1/12:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (0:ℝ))^1 * ((3/4:ℝ) - r)^3 +
      (71872/675:ℝ) * (x - (1/12:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (0:ℝ))^2 * ((3/4:ℝ) - r)^2 +
      (35008/2025:ℝ) * (x - (1/12:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (0:ℝ))^3 * ((3/4:ℝ) - r)^1 +
      (16/9:ℝ) * (x - (1/12:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (0:ℝ))^4 * ((3/4:ℝ) - r)^0 +
      (11776/81:ℝ) * (x - (1/12:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (0:ℝ))^0 * ((3/4:ℝ) - r)^4 +
      (735232/2025:ℝ) * (x - (1/12:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (0:ℝ))^1 * ((3/4:ℝ) - r)^3 +
      (35392/135:ℝ) * (x - (1/12:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (0:ℝ))^2 * ((3/4:ℝ) - r)^2 +
      (34144/675:ℝ) * (x - (1/12:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (0:ℝ))^3 * ((3/4:ℝ) - r)^1 +
      (416/81:ℝ) * (x - (1/12:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (0:ℝ))^4 * ((3/4:ℝ) - r)^0 +
      (52736/675:ℝ) * (x - (1/12:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (0:ℝ))^0 * ((3/4:ℝ) - r)^4 +
      (137216/675:ℝ) * (x - (1/12:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (0:ℝ))^1 * ((3/4:ℝ) - r)^3 +
      (34432/225:ℝ) * (x - (1/12:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (0:ℝ))^2 * ((3/4:ℝ) - r)^2 +
      (64832/2025:ℝ) * (x - (1/12:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (0:ℝ))^3 * ((3/4:ℝ) - r)^1 +
      (256/81:ℝ) * (x - (1/12:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (0:ℝ))^4 * ((3/4:ℝ) - r)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold nearR; ring

lemma box7 {x r : ℝ} (a : (1/12:ℝ) ≤ x) (b : x ≤ (1/8:ℝ)) (c : (3/4:ℝ) ≤ r) (d : r ≤ (9/8:ℝ)) :
    0 ≤ nearR x r := by
  have h1 : 0 ≤ x - (1/12:ℝ) := by linarith
  have h2 : 0 ≤ (1/8:ℝ) - x := by linarith
  have h3 : 0 ≤ r - (3/4:ℝ) := by linarith
  have h4 : 0 ≤ (9/8:ℝ) - r := by linarith
  have h : 0 ≤ (1024/9:ℝ) * (x - (1/12:ℝ))^0 * ((1/8:ℝ) - x)^2 * (r - (3/4:ℝ))^0 * ((9/8:ℝ) - r)^4 +
      (262144/2025:ℝ) * (x - (1/12:ℝ))^0 * ((1/8:ℝ) - x)^2 * (r - (3/4:ℝ))^1 * ((9/8:ℝ) - r)^3 +
      (506368/675:ℝ) * (x - (1/12:ℝ))^0 * ((1/8:ℝ) - x)^2 * (r - (3/4:ℝ))^2 * ((9/8:ℝ) - r)^2 +
      (667648/405:ℝ) * (x - (1/12:ℝ))^0 * ((1/8:ℝ) - x)^2 * (r - (3/4:ℝ))^3 * ((9/8:ℝ) - r)^1 +
      (1848896/2025:ℝ) * (x - (1/12:ℝ))^0 * ((1/8:ℝ) - x)^2 * (r - (3/4:ℝ))^4 * ((9/8:ℝ) - r)^0 +
      (22528/81:ℝ) * (x - (1/12:ℝ))^1 * ((1/8:ℝ) - x)^1 * (r - (3/4:ℝ))^0 * ((9/8:ℝ) - r)^4 +
      (620032/2025:ℝ) * (x - (1/12:ℝ))^1 * ((1/8:ℝ) - x)^1 * (r - (3/4:ℝ))^1 * ((9/8:ℝ) - r)^3 +
      (192256/135:ℝ) * (x - (1/12:ℝ))^1 * ((1/8:ℝ) - x)^1 * (r - (3/4:ℝ))^2 * ((9/8:ℝ) - r)^2 +
      (6568576/2025:ℝ) * (x - (1/12:ℝ))^1 * ((1/8:ℝ) - x)^1 * (r - (3/4:ℝ))^3 * ((9/8:ℝ) - r)^1 +
      (3735616/2025:ℝ) * (x - (1/12:ℝ))^1 * ((1/8:ℝ) - x)^1 * (r - (3/4:ℝ))^4 * ((9/8:ℝ) - r)^0 +
      (4352/27:ℝ) * (x - (1/12:ℝ))^2 * ((1/8:ℝ) - x)^0 * (r - (3/4:ℝ))^0 * ((9/8:ℝ) - r)^4 +
      (113408/675:ℝ) * (x - (1/12:ℝ))^2 * ((1/8:ℝ) - x)^0 * (r - (3/4:ℝ))^1 * ((9/8:ℝ) - r)^3 +
      (150016/225:ℝ) * (x - (1/12:ℝ))^2 * ((1/8:ℝ) - x)^0 * (r - (3/4:ℝ))^2 * ((9/8:ℝ) - r)^2 +
      (215104/135:ℝ) * (x - (1/12:ℝ))^2 * ((1/8:ℝ) - x)^0 * (r - (3/4:ℝ))^3 * ((9/8:ℝ) - r)^1 +
      (628592/675:ℝ) * (x - (1/12:ℝ))^2 * ((1/8:ℝ) - x)^0 * (r - (3/4:ℝ))^4 * ((9/8:ℝ) - r)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold nearR; ring

lemma box8 {x r : ℝ} (a : (1/12:ℝ) ≤ x) (b : x ≤ (1/8:ℝ)) (c : (9/8:ℝ) ≤ r) (d : r ≤ (3/2:ℝ)) :
    0 ≤ nearR x r := by
  have h1 : 0 ≤ x - (1/12:ℝ) := by linarith
  have h2 : 0 ≤ (1/8:ℝ) - x := by linarith
  have h3 : 0 ≤ r - (9/8:ℝ) := by linarith
  have h4 : 0 ≤ (3/2:ℝ) - r := by linarith
  have h : 0 ≤ (1848896/2025:ℝ) * (x - (1/12:ℝ))^0 * ((1/8:ℝ) - x)^2 * (r - (9/8:ℝ))^0 * ((3/2:ℝ) - r)^4 +
      (11452928/2025:ℝ) * (x - (1/12:ℝ))^0 * ((1/8:ℝ) - x)^2 * (r - (9/8:ℝ))^1 * ((3/2:ℝ) - r)^3 +
      (8621056/675:ℝ) * (x - (1/12:ℝ))^0 * ((1/8:ℝ) - x)^2 * (r - (9/8:ℝ))^2 * ((3/2:ℝ) - r)^2 +
      (2768896/225:ℝ) * (x - (1/12:ℝ))^0 * ((1/8:ℝ) - x)^2 * (r - (9/8:ℝ))^3 * ((3/2:ℝ) - r)^1 +
      (8658944/2025:ℝ) * (x - (1/12:ℝ))^0 * ((1/8:ℝ) - x)^2 * (r - (9/8:ℝ))^4 * ((3/2:ℝ) - r)^0 +
      (3735616/2025:ℝ) * (x - (1/12:ℝ))^1 * ((1/8:ℝ) - x)^1 * (r - (9/8:ℝ))^0 * ((3/2:ℝ) - r)^4 +
      (23316352/2025:ℝ) * (x - (1/12:ℝ))^1 * ((1/8:ℝ) - x)^1 * (r - (9/8:ℝ))^1 * ((3/2:ℝ) - r)^3 +
      (17709056/675:ℝ) * (x - (1/12:ℝ))^1 * ((1/8:ℝ) - x)^1 * (r - (9/8:ℝ))^2 * ((3/2:ℝ) - r)^2 +
      (51632128/2025:ℝ) * (x - (1/12:ℝ))^1 * ((1/8:ℝ) - x)^1 * (r - (9/8:ℝ))^3 * ((3/2:ℝ) - r)^1 +
      (18079744/2025:ℝ) * (x - (1/12:ℝ))^1 * ((1/8:ℝ) - x)^1 * (r - (9/8:ℝ))^4 * ((3/2:ℝ) - r)^0 +
      (628592/675:ℝ) * (x - (1/12:ℝ))^2 * ((1/8:ℝ) - x)^0 * (r - (9/8:ℝ))^0 * ((3/2:ℝ) - r)^4 +
      (3953216/675:ℝ) * (x - (1/12:ℝ))^2 * ((1/8:ℝ) - x)^0 * (r - (9/8:ℝ))^1 * ((3/2:ℝ) - r)^3 +
      (3027712/225:ℝ) * (x - (1/12:ℝ))^2 * ((1/8:ℝ) - x)^0 * (r - (9/8:ℝ))^2 * ((3/2:ℝ) - r)^2 +
      (8895488/675:ℝ) * (x - (1/12:ℝ))^2 * ((1/8:ℝ) - x)^0 * (r - (9/8:ℝ))^3 * ((3/2:ℝ) - r)^1 +
      (3135488/675:ℝ) * (x - (1/12:ℝ))^2 * ((1/8:ℝ) - x)^0 * (r - (9/8:ℝ))^4 * ((3/2:ℝ) - r)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold nearR; ring

lemma box9 {x r : ℝ} (a : (1/8:ℝ) ≤ x) (b : x ≤ (1/6:ℝ)) (c : (3/4:ℝ) ≤ r) (d : r ≤ (9/8:ℝ)) :
    0 ≤ nearR x r := by
  have h1 : 0 ≤ x - (1/8:ℝ) := by linarith
  have h2 : 0 ≤ (1/6:ℝ) - x := by linarith
  have h3 : 0 ≤ r - (3/4:ℝ) := by linarith
  have h4 : 0 ≤ (9/8:ℝ) - r := by linarith
  have h : 0 ≤ (4352/27:ℝ) * (x - (1/8:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (3/4:ℝ))^0 * ((9/8:ℝ) - r)^4 +
      (113408/675:ℝ) * (x - (1/8:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (3/4:ℝ))^1 * ((9/8:ℝ) - r)^3 +
      (150016/225:ℝ) * (x - (1/8:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (3/4:ℝ))^2 * ((9/8:ℝ) - r)^2 +
      (215104/135:ℝ) * (x - (1/8:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (3/4:ℝ))^3 * ((9/8:ℝ) - r)^1 +
      (628592/675:ℝ) * (x - (1/8:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (3/4:ℝ))^4 * ((9/8:ℝ) - r)^0 +
      (29696/81:ℝ) * (x - (1/8:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (3/4:ℝ))^0 * ((9/8:ℝ) - r)^4 +
      (740864/2025:ℝ) * (x - (1/8:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (3/4:ℝ))^1 * ((9/8:ℝ) - r)^3 +
      (838912/675:ℝ) * (x - (1/8:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (3/4:ℝ))^2 * ((9/8:ℝ) - r)^2 +
      (6337664/2025:ℝ) * (x - (1/8:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (3/4:ℝ))^3 * ((9/8:ℝ) - r)^1 +
      (3807488/2025:ℝ) * (x - (1/8:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (3/4:ℝ))^4 * ((9/8:ℝ) - r)^0 +
      (16384/81:ℝ) * (x - (1/8:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (3/4:ℝ))^0 * ((9/8:ℝ) - r)^4 +
      (382976/2025:ℝ) * (x - (1/8:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (3/4:ℝ))^1 * ((9/8:ℝ) - r)^3 +
      (5120/9:ℝ) * (x - (1/8:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (3/4:ℝ))^2 * ((9/8:ℝ) - r)^2 +
      (1035776/675:ℝ) * (x - (1/8:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (3/4:ℝ))^3 * ((9/8:ℝ) - r)^1 +
      (640256/675:ℝ) * (x - (1/8:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (3/4:ℝ))^4 * ((9/8:ℝ) - r)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold nearR; ring

lemma box10 {x r : ℝ} (a : (1/8:ℝ) ≤ x) (b : x ≤ (1/6:ℝ)) (c : (9/8:ℝ) ≤ r) (d : r ≤ (3/2:ℝ)) :
    0 ≤ nearR x r := by
  have h1 : 0 ≤ x - (1/8:ℝ) := by linarith
  have h2 : 0 ≤ (1/6:ℝ) - x := by linarith
  have h3 : 0 ≤ r - (9/8:ℝ) := by linarith
  have h4 : 0 ≤ (3/2:ℝ) - r := by linarith
  have h : 0 ≤ (628592/675:ℝ) * (x - (1/8:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (9/8:ℝ))^0 * ((3/2:ℝ) - r)^4 +
      (3953216/675:ℝ) * (x - (1/8:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (9/8:ℝ))^1 * ((3/2:ℝ) - r)^3 +
      (3027712/225:ℝ) * (x - (1/8:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (9/8:ℝ))^2 * ((3/2:ℝ) - r)^2 +
      (8895488/675:ℝ) * (x - (1/8:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (9/8:ℝ))^3 * ((3/2:ℝ) - r)^1 +
      (3135488/675:ℝ) * (x - (1/8:ℝ))^0 * ((1/6:ℝ) - x)^2 * (r - (9/8:ℝ))^4 * ((3/2:ℝ) - r)^0 +
      (3807488/2025:ℝ) * (x - (1/8:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (9/8:ℝ))^0 * ((3/2:ℝ) - r)^4 +
      (4824448/405:ℝ) * (x - (1/8:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (9/8:ℝ))^1 * ((3/2:ℝ) - r)^3 +
      (18623488/675:ℝ) * (x - (1/8:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (9/8:ℝ))^2 * ((3/2:ℝ) - r)^2 +
      (55113728/2025:ℝ) * (x - (1/8:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (9/8:ℝ))^3 * ((3/2:ℝ) - r)^1 +
      (19546112/2025:ℝ) * (x - (1/8:ℝ))^1 * ((1/6:ℝ) - x)^1 * (r - (9/8:ℝ))^4 * ((3/2:ℝ) - r)^0 +
      (640256/675:ℝ) * (x - (1/8:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (9/8:ℝ))^0 * ((3/2:ℝ) - r)^4 +
      (4086272/675:ℝ) * (x - (1/8:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (9/8:ℝ))^1 * ((3/2:ℝ) - r)^3 +
      (3178496/225:ℝ) * (x - (1/8:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (9/8:ℝ))^2 * ((3/2:ℝ) - r)^2 +
      (28401664/2025:ℝ) * (x - (1/8:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (9/8:ℝ))^3 * ((3/2:ℝ) - r)^1 +
      (3375104/675:ℝ) * (x - (1/8:ℝ))^2 * ((1/6:ℝ) - x)^0 * (r - (9/8:ℝ))^4 * ((3/2:ℝ) - r)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold nearR; ring

lemma box11 {x y : ℝ} (a : (1/6:ℝ) ≤ x) (b : x ≤ (1/4:ℝ)) (c : (0:ℝ) ≤ y) (d : y ≤ (1/8:ℝ)) :
    0 ≤ cell0_0P x y := by
  have h1 : 0 ≤ x - (1/6:ℝ) := by linarith
  have h2 : 0 ≤ (1/4:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (0:ℝ) := by linarith
  have h4 : 0 ≤ (1/8:ℝ) - y := by linarith
  have h : 0 ≤ (10125312/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (0:ℝ))^0 * ((1/8:ℝ) - y)^4 +
      (26345472/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (0:ℝ))^1 * ((1/8:ℝ) - y)^3 +
      (19832832/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (0:ℝ))^2 * ((1/8:ℝ) - y)^2 +
      (4149248/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (0:ℝ))^3 * ((1/8:ℝ) - y)^1 +
      (16384:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (0:ℝ))^4 * ((1/8:ℝ) - y)^0 +
      (52035584/25:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (0:ℝ))^0 * ((1/8:ℝ) - y)^4 +
      (144441344/25:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (0:ℝ))^1 * ((1/8:ℝ) - y)^3 +
      (24907776/5:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (0:ℝ))^2 * ((1/8:ℝ) - y)^2 +
      (36098048/25:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (0:ℝ))^3 * ((1/8:ℝ) - y)^1 +
      (3457024/25:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (0:ℝ))^4 * ((1/8:ℝ) - y)^0 +
      (99237888/25:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (0:ℝ))^0 * ((1/8:ℝ) - y)^4 +
      (290783232/25:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (0:ℝ))^1 * ((1/8:ℝ) - y)^3 +
      (277917696/25:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (0:ℝ))^2 * ((1/8:ℝ) - y)^2 +
      (98930688/25:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (0:ℝ))^3 * ((1/8:ℝ) - y)^1 +
      (2359296/5:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (0:ℝ))^4 * ((1/8:ℝ) - y)^0 +
      (83165184/25:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (0:ℝ))^0 * ((1/8:ℝ) - y)^4 +
      (254803968/25:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (0:ℝ))^1 * ((1/8:ℝ) - y)^3 +
      (263319552/25:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (0:ℝ))^2 * ((1/8:ℝ) - y)^2 +
      (107343872/25:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (0:ℝ))^3 * ((1/8:ℝ) - y)^1 +
      (606208:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (0:ℝ))^4 * ((1/8:ℝ) - y)^0 +
      (25823232/25:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (0:ℝ))^0 * ((1/8:ℝ) - y)^4 +
      (82059264/25:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (0:ℝ))^1 * ((1/8:ℝ) - y)^3 +
      (90021888/25:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (0:ℝ))^2 * ((1/8:ℝ) - y)^2 +
      (8060928/5:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (0:ℝ))^3 * ((1/8:ℝ) - y)^1 +
      (6391808/25:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (0:ℝ))^4 * ((1/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell0_0P; ring

lemma box12 {x y : ℝ} (a : (1/6:ℝ) ≤ x) (b : x ≤ (5/24:ℝ)) (c : (1/8:ℝ) ≤ y) (d : y ≤ (3/16:ℝ)) :
    0 ≤ cell0_0P x y := by
  have h1 : 0 ≤ x - (1/6:ℝ) := by linarith
  have h2 : 0 ≤ (5/24:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/8:ℝ) := by linarith
  have h4 : 0 ≤ (3/16:ℝ) - y := by linarith
  have h : 0 ≤ (4194304:ℝ) * (x - (1/6:ℝ))^0 * ((5/24:ℝ) - x)^4 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (98041856/25:ℝ) * (x - (1/6:ℝ))^0 * ((5/24:ℝ) - x)^4 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (11796480:ℝ) * (x - (1/6:ℝ))^0 * ((5/24:ℝ) - x)^4 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (795475968/25:ℝ) * (x - (1/6:ℝ))^0 * ((5/24:ℝ) - x)^4 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (491716608/25:ℝ) * (x - (1/6:ℝ))^0 * ((5/24:ℝ) - x)^4 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 +
      (652214272/25:ℝ) * (x - (1/6:ℝ))^1 * ((5/24:ℝ) - x)^3 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (540803072/25:ℝ) * (x - (1/6:ℝ))^1 * ((5/24:ℝ) - x)^3 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (152567808/25:ℝ) * (x - (1/6:ℝ))^1 * ((5/24:ℝ) - x)^3 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (1615003648/25:ℝ) * (x - (1/6:ℝ))^1 * ((5/24:ℝ) - x)^3 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (1342898176/25:ℝ) * (x - (1/6:ℝ))^1 * ((5/24:ℝ) - x)^3 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 +
      (1576009728/25:ℝ) * (x - (1/6:ℝ))^2 * ((5/24:ℝ) - x)^2 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (2028208128/25:ℝ) * (x - (1/6:ℝ))^2 * ((5/24:ℝ) - x)^2 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (179306496/25:ℝ) * (x - (1/6:ℝ))^2 * ((5/24:ℝ) - x)^2 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (1066205184/25:ℝ) * (x - (1/6:ℝ))^2 * ((5/24:ℝ) - x)^2 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (1326907392/25:ℝ) * (x - (1/6:ℝ))^2 * ((5/24:ℝ) - x)^2 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 +
      (1624244224/25:ℝ) * (x - (1/6:ℝ))^3 * ((5/24:ℝ) - x)^1 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (114556928:ℝ) * (x - (1/6:ℝ))^3 * ((5/24:ℝ) - x)^1 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (1137180672/25:ℝ) * (x - (1/6:ℝ))^3 * ((5/24:ℝ) - x)^1 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (507052032/25:ℝ) * (x - (1/6:ℝ))^3 * ((5/24:ℝ) - x)^1 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (601423872/25:ℝ) * (x - (1/6:ℝ))^3 * ((5/24:ℝ) - x)^1 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 +
      (595361792/25:ℝ) * (x - (1/6:ℝ))^4 * ((5/24:ℝ) - x)^0 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (1277558784/25:ℝ) * (x - (1/6:ℝ))^4 * ((5/24:ℝ) - x)^0 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (814153728/25:ℝ) * (x - (1/6:ℝ))^4 * ((5/24:ℝ) - x)^0 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (259457024/25:ℝ) * (x - (1/6:ℝ))^4 * ((5/24:ℝ) - x)^0 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (125468672/25:ℝ) * (x - (1/6:ℝ))^4 * ((5/24:ℝ) - x)^0 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell0_0P; ring

lemma box13 {x y : ℝ} (a : (5/24:ℝ) ≤ x) (b : x ≤ (1/4:ℝ)) (c : (1/8:ℝ) ≤ y) (d : y ≤ (3/16:ℝ)) :
    0 ≤ cell0_0P x y := by
  have h1 : 0 ≤ x - (5/24:ℝ) := by linarith
  have h2 : 0 ≤ (1/4:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/8:ℝ) := by linarith
  have h4 : 0 ≤ (3/16:ℝ) - y := by linarith
  have h : 0 ≤ (595361792/25:ℝ) * (x - (5/24:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (1277558784/25:ℝ) * (x - (5/24:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (814153728/25:ℝ) * (x - (5/24:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (259457024/25:ℝ) * (x - (5/24:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (125468672/25:ℝ) * (x - (5/24:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 +
      (3138650112/25:ℝ) * (x - (5/24:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (7356547072/25:ℝ) * (x - (5/24:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (5376049152/25:ℝ) * (x - (5/24:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (313720832/5:ℝ) * (x - (5/24:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (402325504/25:ℝ) * (x - (5/24:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 +
      (6119227392/25:ℝ) * (x - (5/24:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (15506079744/25:ℝ) * (x - (5/24:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (12895911936/25:ℝ) * (x - (5/24:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (4250861568/25:ℝ) * (x - (5/24:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (729612288/25:ℝ) * (x - (5/24:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 +
      (5212471296/25:ℝ) * (x - (5/24:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (14086832128/25:ℝ) * (x - (5/24:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (12971409408/25:ℝ) * (x - (5/24:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (4867817472/25:ℝ) * (x - (5/24:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (762642432/25:ℝ) * (x - (5/24:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 +
      (1636302848/25:ℝ) * (x - (5/24:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (4658823168/25:ℝ) * (x - (5/24:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (927203328/5:ℝ) * (x - (5/24:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (1925185536/25:ℝ) * (x - (5/24:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (12386304:ℝ) * (x - (5/24:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell0_0P; ring

lemma box14 {x y : ℝ} (a : (1/6:ℝ) ≤ x) (b : x ≤ (1/4:ℝ)) (c : (3/16:ℝ) ≤ y) (d : y ≤ (1/4:ℝ)) :
    0 ≤ cell0_0P x y := by
  have h1 : 0 ≤ x - (1/6:ℝ) := by linarith
  have h2 : 0 ≤ (1/4:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/16:ℝ) := by linarith
  have h4 : 0 ≤ (1/4:ℝ) - y := by linarith
  have h : 0 ≤ (30732288/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (3/16:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (196141056/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (3/16:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (457703424/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (3/16:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (454426624/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (3/16:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (162004992/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (3/16:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (8986624/5:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (3/16:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (356458496/25:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (3/16:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (1005699072/25:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (3/16:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (1140064256/25:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (3/16:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (445382656/25:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (3/16:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (2506752/5:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (3/16:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (141041664/25:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (3/16:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (128729088/5:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (3/16:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (942145536/25:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (3/16:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (426246144/25:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (3/16:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (17915904/25:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (3/16:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (16146432/25:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (3/16:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (129318912/25:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (3/16:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (300679168/25:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (3/16:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (33816576/5:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (3/16:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (774144:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (3/16:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (34504704/25:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (3/16:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (32292864/25:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (3/16:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (8650752/5:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (3/16:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (25985024/25:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (3/16:ℝ))^4 * ((1/4:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell0_0P; ring

lemma box15 {x y : ℝ} (a : (1/6:ℝ) ≤ x) (b : x ≤ (1/4:ℝ)) (c : (1/4:ℝ) ≤ y) (d : y ≤ (3/8:ℝ)) :
    0 ≤ cell0_1P x y := by
  have h1 : 0 ≤ x - (1/6:ℝ) := by linarith
  have h2 : 0 ≤ (1/4:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/4:ℝ) := by linarith
  have h4 : 0 ≤ (3/8:ℝ) - y := by linarith
  have h : 0 ≤ (10125312/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (64700416/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (149962752/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (148383744/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (52887552/25:ℝ) * (x - (1/6:ℝ))^0 * ((1/4:ℝ) - x)^4 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (27836416/25:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (38305792/5:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (471963648/25:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (489027584/25:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (180322304/25:ℝ) * (x - (1/6:ℝ))^1 * ((1/4:ℝ) - x)^3 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (26640384/25:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (201916416/25:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (107882496/5:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (118462464/5:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (227524608/25:ℝ) * (x - (1/6:ℝ))^2 * ((1/4:ℝ) - x)^2 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (2113536/5:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (89227264/25:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (264554496/25:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (312256512/25:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (125927424/25:ℝ) * (x - (1/6:ℝ))^3 * ((1/4:ℝ) - x)^1 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (1624064/25:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (14082048/25:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (47056896/25:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (60530688/25:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (25823232/25:ℝ) * (x - (1/6:ℝ))^4 * ((1/4:ℝ) - x)^0 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell0_1P; ring

lemma box16 {x y : ℝ} (a : (1/4:ℝ) ≤ x) (b : x ≤ (3/8:ℝ)) (c : (0:ℝ) ≤ y) (d : y ≤ (1/8:ℝ)) :
    0 ≤ cell1_0P x y := by
  have h1 : 0 ≤ x - (1/4:ℝ) := by linarith
  have h2 : 0 ≤ (3/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (0:ℝ) := by linarith
  have h4 : 0 ≤ (1/8:ℝ) - y := by linarith
  have h : 0 ≤ (15302656/75:ℝ) * (x - (1/4:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (0:ℝ))^0 * ((1/8:ℝ) - y)^4 +
      (48627712/75:ℝ) * (x - (1/4:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (0:ℝ))^1 * ((1/8:ℝ) - y)^3 +
      (53346304/75:ℝ) * (x - (1/4:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (0:ℝ))^2 * ((1/8:ℝ) - y)^2 +
      (42991616/135:ℝ) * (x - (1/4:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (0:ℝ))^3 * ((1/8:ℝ) - y)^1 +
      (102268928/2025:ℝ) * (x - (1/4:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (0:ℝ))^4 * ((1/8:ℝ) - y)^0 +
      (79167488/75:ℝ) * (x - (1/4:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (0:ℝ))^0 * ((1/8:ℝ) - y)^4 +
      (260046848/75:ℝ) * (x - (1/4:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (0:ℝ))^1 * ((1/8:ℝ) - y)^3 +
      (299794432/75:ℝ) * (x - (1/4:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (0:ℝ))^2 * ((1/8:ℝ) - y)^2 +
      (28737536/15:ℝ) * (x - (1/4:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (0:ℝ))^3 * ((1/8:ℝ) - y)^1 +
      (660733952/2025:ℝ) * (x - (1/4:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (0:ℝ))^4 * ((1/8:ℝ) - y)^0 +
      (50536448/25:ℝ) * (x - (1/4:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (0:ℝ))^0 * ((1/8:ℝ) - y)^4 +
      (170688512/25:ℝ) * (x - (1/4:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (0:ℝ))^1 * ((1/8:ℝ) - y)^3 +
      (204947456/25:ℝ) * (x - (1/4:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (0:ℝ))^2 * ((1/8:ℝ) - y)^2 +
      (934346752/225:ℝ) * (x - (1/4:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (0:ℝ))^3 * ((1/8:ℝ) - y)^1 +
      (101900288/135:ℝ) * (x - (1/4:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (0:ℝ))^4 * ((1/8:ℝ) - y)^0 +
      (127442944/75:ℝ) * (x - (1/4:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (0:ℝ))^0 * ((1/8:ℝ) - y)^4 +
      (88113152/15:ℝ) * (x - (1/4:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (0:ℝ))^1 * ((1/8:ℝ) - y)^3 +
      (546783232/75:ℝ) * (x - (1/4:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (0:ℝ))^2 * ((1/8:ℝ) - y)^2 +
      (2604924928/675:ℝ) * (x - (1/4:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (0:ℝ))^3 * ((1/8:ℝ) - y)^1 +
      (1497817088/2025:ℝ) * (x - (1/4:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (0:ℝ))^4 * ((1/8:ℝ) - y)^0 +
      (13220864/25:ℝ) * (x - (1/4:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (0:ℝ))^0 * ((1/8:ℝ) - y)^4 +
      (1863680:ℝ) * (x - (1/4:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (0:ℝ))^1 * ((1/8:ℝ) - y)^3 +
      (178173952/75:ℝ) * (x - (1/4:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (0:ℝ))^2 * ((1/8:ℝ) - y)^2 +
      (292941824/225:ℝ) * (x - (1/4:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (0:ℝ))^3 * ((1/8:ℝ) - y)^1 +
      (526810112/2025:ℝ) * (x - (1/4:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (0:ℝ))^4 * ((1/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_0P; ring

lemma box17 {x y : ℝ} (a : (1/4:ℝ) ≤ x) (b : x ≤ (5/16:ℝ)) (c : (1/8:ℝ) ≤ y) (d : y ≤ (3/16:ℝ)) :
    0 ≤ cell1_0P x y := by
  have h1 : 0 ≤ x - (1/4:ℝ) := by linarith
  have h2 : 0 ≤ (5/16:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/8:ℝ) := by linarith
  have h4 : 0 ≤ (3/16:ℝ) - y := by linarith
  have h : 0 ≤ (26180845568/2025:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (24847056896/675:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (549453824/15:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (1140850688/75:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (7340032/3:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 +
      (136935636992/2025:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (45359300608/225:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (5330960384/25:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (7115112448/75:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (388497408/25:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 +
      (87985487872/675:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (18186502144/45:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (2251292672/5:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (5338824704/25:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (924844032/25:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 +
      (222275305472/2025:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (237344129024/675:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (30648303616/75:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (3063414784/15:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (2803105792/75:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 +
      (2762326016/81:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (1/8:ℝ))^0 * ((3/16:ℝ) - y)^4 +
      (25252265984/225:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (1/8:ℝ))^1 * ((3/16:ℝ) - y)^3 +
      (3373694976/25:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (1/8:ℝ))^2 * ((3/16:ℝ) - y)^2 +
      (5272567808/75:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (1/8:ℝ))^3 * ((3/16:ℝ) - y)^1 +
      (201998336/15:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (1/8:ℝ))^4 * ((3/16:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_0P; ring

lemma box18 {x y : ℝ} (a : (1/4:ℝ) ≤ x) (b : x ≤ (5/16:ℝ)) (c : (3/16:ℝ) ≤ y) (d : y ≤ (1/4:ℝ)) :
    0 ≤ cell1_0P x y := by
  have h1 : 0 ≤ x - (1/4:ℝ) := by linarith
  have h2 : 0 ≤ (5/16:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/16:ℝ) := by linarith
  have h4 : 0 ≤ (1/4:ℝ) - y := by linarith
  have h : 0 ≤ (7340032/3:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (3/16:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (109051904/25:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (3/16:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (306184192/75:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (3/16:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (738197504/135:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (3/16:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (6652166144/2025:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (3/16:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (388497408/25:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (3/16:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (2208825344/75:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (3/16:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (84934656/5:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (3/16:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (2298478592/225:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (3/16:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (14327742464/2025:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (3/16:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (924844032/25:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (3/16:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (2059927552/25:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (3/16:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (1419771904/25:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (3/16:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (4062183424/225:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (3/16:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (4434952192/675:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (3/16:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (2803105792/75:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (3/16:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (2369257472/25:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (3/16:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (6020399104/75:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (3/16:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (19045285888/675:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (3/16:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (2136211456/405:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (3/16:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (201998336/15:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (3/16:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (935788544/25:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (3/16:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (36339712:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (3/16:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (3347513344/225:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (3/16:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (5036294144/2025:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (3/16:ℝ))^4 * ((1/4:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_0P; ring

lemma box19 {x y : ℝ} (a : (5/16:ℝ) ≤ x) (b : x ≤ (3/8:ℝ)) (c : (1/8:ℝ) ≤ y) (d : y ≤ (1/4:ℝ)) :
    0 ≤ cell1_0P x y := by
  have h1 : 0 ≤ x - (5/16:ℝ) := by linarith
  have h2 : 0 ≤ (3/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/8:ℝ) := by linarith
  have h4 : 0 ≤ (1/4:ℝ) - y := by linarith
  have h : 0 ≤ (172645376/81:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (1/8:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (11144261632/2025:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (1/8:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (2995910656/675:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (1/8:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (2506878976/2025:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (1/8:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (314768384/2025:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (1/8:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (20636868608/2025:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (1/8:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (11143774208/405:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (1/8:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (16228237312/675:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (1/8:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (3116662784/405:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (1/8:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (1850580992/2025:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (1/8:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (12243755008/675:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (1/8:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (34386968576/675:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (1/8:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (428589056/9:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (1/8:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (11526176768/675:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (1/8:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (1460199424/675:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (1/8:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (28840460288/2025:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (1/8:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (16767647744/405:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (1/8:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (27635286016/675:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (1/8:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (32530628608/2025:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (1/8:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (4492525568/2025:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (1/8:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (8428961792/2025:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (1/8:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (5049614336/405:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (1/8:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (8721498112/675:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (1/8:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (11024662528/2025:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (1/8:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (1646772224/2025:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (1/8:ℝ))^4 * ((1/4:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_0P; ring

lemma box20 {x y : ℝ} (a : (3/8:ℝ) ≤ x) (b : x ≤ (1/2:ℝ)) (c : (0:ℝ) ≤ y) (d : y ≤ (1/4:ℝ)) :
    0 ≤ cell1_0P x y := by
  have h1 : 0 ≤ x - (3/8:ℝ) := by linarith
  have h2 : 0 ≤ (1/2:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (0:ℝ) := by linarith
  have h4 : 0 ≤ (1/4:ℝ) - y := by linarith
  have h : 0 ≤ (826304/25:ℝ) * (x - (3/8:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (0:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (2518784/25:ℝ) * (x - (3/8:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (0:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (1400192/15:ℝ) * (x - (3/8:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (0:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (1342208/45:ℝ) * (x - (3/8:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (0:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (6432704/2025:ℝ) * (x - (3/8:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (0:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (11866112/75:ℝ) * (x - (3/8:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (0:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (37240832/75:ℝ) * (x - (3/8:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (0:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (36732928/75:ℝ) * (x - (3/8:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (0:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (118964224/675:ℝ) * (x - (3/8:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (0:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (42094592/2025:ℝ) * (x - (3/8:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (0:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (7059456/25:ℝ) * (x - (3/8:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (0:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (909312:ℝ) * (x - (3/8:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (0:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (23638016/25:ℝ) * (x - (3/8:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (0:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (84140032/225:ℝ) * (x - (3/8:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (0:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (6662144/135:ℝ) * (x - (3/8:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (0:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (16697344/75:ℝ) * (x - (3/8:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (0:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (54992896/75:ℝ) * (x - (3/8:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (0:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (59772928/75:ℝ) * (x - (3/8:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (0:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (76439552/225:ℝ) * (x - (3/8:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (0:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (99940352/2025:ℝ) * (x - (3/8:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (0:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (4903936/75:ℝ) * (x - (3/8:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (0:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (16470016/75:ℝ) * (x - (3/8:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (0:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (18577408/75:ℝ) * (x - (3/8:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (0:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (75649024/675:ℝ) * (x - (3/8:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (0:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (1424384/81:ℝ) * (x - (3/8:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (0:ℝ))^4 * ((1/4:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_0P; ring

lemma box21 {x y : ℝ} (a : (1/4:ℝ) ≤ x) (b : x ≤ (5/16:ℝ)) (c : (1/4:ℝ) ≤ y) (d : y ≤ (3/8:ℝ)) :
    0 ≤ cell1_1P x y := by
  have h1 : 0 ≤ x - (1/4:ℝ) := by linarith
  have h2 : 0 ≤ (5/16:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/4:ℝ) := by linarith
  have h4 : 0 ≤ (3/8:ℝ) - y := by linarith
  have h : 0 ≤ (415760384/2025:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (400556032/225:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (446169088/75:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (1721761792/225:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (244842496/75:ℝ) * (x - (1/4:ℝ))^0 * ((5/16:ℝ) - x)^4 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (895483904/2025:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (2720006144/675:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (1245052928/75:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (5397151744/225:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (818937856/75:ℝ) * (x - (1/4:ℝ))^1 * ((5/16:ℝ) - x)^3 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (277184512/675:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (120193024/45:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (80019456/5:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (2048393216/75:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (337149952/25:ℝ) * (x - (1/4:ℝ))^2 * ((5/16:ℝ) - x)^2 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (133513216/405:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (32178176/75:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (18251776/3:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (2998337536/225:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (109297664/15:ℝ) * (x - (1/4:ℝ))^3 * ((5/16:ℝ) - x)^1 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (314768384/2025:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (3756032/675:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (10934272/15:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (105623552/45:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (109097984/75:ℝ) * (x - (1/4:ℝ))^4 * ((5/16:ℝ) - x)^0 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_1P; ring

lemma box22 {x y : ℝ} (a : (5/16:ℝ) ≤ x) (b : x ≤ (3/8:ℝ)) (c : (1/4:ℝ) ≤ y) (d : y ≤ (5/16:ℝ)) :
    0 ≤ cell1_1P x y := by
  have h1 : 0 ≤ x - (5/16:ℝ) := by linarith
  have h2 : 0 ≤ (3/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/4:ℝ) := by linarith
  have h4 : 0 ≤ (5/16:ℝ) - y := by linarith
  have h : 0 ≤ (5036294144/2025:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (1/4:ℝ))^0 * ((5/16:ℝ) - y)^4 +
      (10162733056/2025:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (1/4:ℝ))^1 * ((5/16:ℝ) - y)^3 +
      (4531388416/675:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (1/4:ℝ))^2 * ((5/16:ℝ) - y)^2 +
      (17996382208/2025:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (1/4:ℝ))^3 * ((5/16:ℝ) - y)^1 +
      (9500868608/2025:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (1/4:ℝ))^4 * ((5/16:ℝ) - y)^0 +
      (29609295872/2025:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (1/4:ℝ))^0 * ((5/16:ℝ) - y)^4 +
      (52989263872/2025:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (1/4:ℝ))^1 * ((5/16:ℝ) - y)^3 +
      (2201747456/135:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (1/4:ℝ))^2 * ((5/16:ℝ) - y)^2 +
      (30167793664/2025:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (1/4:ℝ))^3 * ((5/16:ℝ) - y)^1 +
      (20410400768/2025:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (1/4:ℝ))^4 * ((5/16:ℝ) - y)^0 +
      (23363190784/675:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (1/4:ℝ))^0 * ((5/16:ℝ) - y)^4 +
      (9593946112/135:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (1/4:ℝ))^1 * ((5/16:ℝ) - y)^3 +
      (9598926848/225:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (1/4:ℝ))^2 * ((5/16:ℝ) - y)^2 +
      (9480962048/675:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (1/4:ℝ))^3 * ((5/16:ℝ) - y)^1 +
      (5235146752/675:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (1/4:ℝ))^4 * ((5/16:ℝ) - y)^0 +
      (71880409088/2025:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (1/4:ℝ))^0 * ((5/16:ℝ) - y)^4 +
      (171037425664/2025:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (1/4:ℝ))^1 * ((5/16:ℝ) - y)^3 +
      (8692170752/135:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (1/4:ℝ))^2 * ((5/16:ℝ) - y)^2 +
      (39903821824/2025:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (1/4:ℝ))^3 * ((5/16:ℝ) - y)^1 +
      (8567128064/2025:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (1/4:ℝ))^4 * ((5/16:ℝ) - y)^0 +
      (26348355584/2025:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (1/4:ℝ))^0 * ((5/16:ℝ) - y)^4 +
      (13978566656/405:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (1/4:ℝ))^1 * ((5/16:ℝ) - y)^3 +
      (4222091264/135:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (1/4:ℝ))^2 * ((5/16:ℝ) - y)^2 +
      (23570415616/2025:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (1/4:ℝ))^3 * ((5/16:ℝ) - y)^1 +
      (3755737088/2025:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (1/4:ℝ))^4 * ((5/16:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_1P; ring

lemma box23 {x y : ℝ} (a : (5/16:ℝ) ≤ x) (b : x ≤ (3/8:ℝ)) (c : (5/16:ℝ) ≤ y) (d : y ≤ (3/8:ℝ)) :
    0 ≤ cell1_1P x y := by
  have h1 : 0 ≤ x - (5/16:ℝ) := by linarith
  have h2 : 0 ≤ (3/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (5/16:ℝ) := by linarith
  have h4 : 0 ≤ (3/8:ℝ) - y := by linarith
  have h : 0 ≤ (9500868608/2025:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (19336855552/675:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (1649836032/25:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (14698348544/225:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (1745567744/75:ℝ) * (x - (5/16:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (20410400768/2025:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (8874360832/135:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (12661817344/75:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (41137209344/225:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (1740242944/25:ℝ) * (x - (5/16:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (5235146752/675:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (3600023552/75:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (3613130752/25:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (13441171456/75:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (1871314944/25:ℝ) * (x - (5/16:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (8567128064/2025:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (9544400896/675:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (1192230912/25:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (16199450624/225:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (854065152/25:ℝ) * (x - (5/16:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (3755737088/2025:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (2158493696/675:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (446169088/75:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (2307915776/225:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (422838272/75:ℝ) * (x - (5/16:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_1P; ring

lemma box24 {x y : ℝ} (a : (3/8:ℝ) ≤ x) (b : x ≤ (7/16:ℝ)) (c : (1/4:ℝ) ≤ y) (d : y ≤ (5/16:ℝ)) :
    0 ≤ cell1_1P x y := by
  have h1 : 0 ≤ x - (3/8:ℝ) := by linarith
  have h2 : 0 ≤ (7/16:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/4:ℝ) := by linarith
  have h4 : 0 ≤ (5/16:ℝ) - y := by linarith
  have h : 0 ≤ (26348355584/2025:ℝ) * (x - (3/8:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (1/4:ℝ))^0 * ((5/16:ℝ) - y)^4 +
      (13978566656/405:ℝ) * (x - (3/8:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (1/4:ℝ))^1 * ((5/16:ℝ) - y)^3 +
      (4222091264/135:ℝ) * (x - (3/8:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (1/4:ℝ))^2 * ((5/16:ℝ) - y)^2 +
      (23570415616/2025:ℝ) * (x - (3/8:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (1/4:ℝ))^3 * ((5/16:ℝ) - y)^1 +
      (3755737088/2025:ℝ) * (x - (3/8:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (1/4:ℝ))^4 * ((5/16:ℝ) - y)^0 +
      (138906435584/2025:ℝ) * (x - (3/8:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (1/4:ℝ))^0 * ((5/16:ℝ) - y)^4 +
      (388105240576/2025:ℝ) * (x - (3/8:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (1/4:ℝ))^1 * ((5/16:ℝ) - y)^3 +
      (5016911872/27:ℝ) * (x - (3/8:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (1/4:ℝ))^2 * ((5/16:ℝ) - y)^2 +
      (148659503104/2025:ℝ) * (x - (3/8:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (1/4:ℝ))^3 * ((5/16:ℝ) - y)^1 +
      (4295753728/405:ℝ) * (x - (3/8:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (1/4:ℝ))^4 * ((5/16:ℝ) - y)^0 +
      (18077843456/135:ℝ) * (x - (3/8:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (1/4:ℝ))^0 * ((5/16:ℝ) - y)^4 +
      (265037545472/675:ℝ) * (x - (3/8:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (1/4:ℝ))^1 * ((5/16:ℝ) - y)^3 +
      (91560869888/225:ℝ) * (x - (3/8:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (1/4:ℝ))^2 * ((5/16:ℝ) - y)^2 +
      (118236643328/675:ℝ) * (x - (3/8:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (1/4:ℝ))^3 * ((5/16:ℝ) - y)^1 +
      (18146787328/675:ℝ) * (x - (3/8:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (1/4:ℝ))^4 * ((5/16:ℝ) - y)^0 +
      (231331463168/2025:ℝ) * (x - (3/8:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (1/4:ℝ))^0 * ((5/16:ℝ) - y)^4 +
      (141353811968/405:ℝ) * (x - (3/8:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (1/4:ℝ))^1 * ((5/16:ℝ) - y)^3 +
      (258182742016/675:ℝ) * (x - (3/8:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (1/4:ℝ))^2 * ((5/16:ℝ) - y)^2 +
      (359011188736/2025:ℝ) * (x - (3/8:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (1/4:ℝ))^3 * ((5/16:ℝ) - y)^1 +
      (59789410304/2025:ℝ) * (x - (3/8:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (1/4:ℝ))^4 * ((5/16:ℝ) - y)^0 +
      (72706408448/2025:ℝ) * (x - (3/8:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (1/4:ℝ))^0 * ((5/16:ℝ) - y)^4 +
      (9192275968/81:ℝ) * (x - (3/8:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (1/4:ℝ))^1 * ((5/16:ℝ) - y)^3 +
      (87781507072/675:ℝ) * (x - (3/8:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (1/4:ℝ))^2 * ((5/16:ℝ) - y)^2 +
      (25865682944/405:ℝ) * (x - (3/8:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (1/4:ℝ))^3 * ((5/16:ℝ) - y)^1 +
      (23056596992/2025:ℝ) * (x - (3/8:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (1/4:ℝ))^4 * ((5/16:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_1P; ring

lemma box25 {x y : ℝ} (a : (3/8:ℝ) ≤ x) (b : x ≤ (13/32:ℝ)) (c : (5/16:ℝ) ≤ y) (d : y ≤ (3/8:ℝ)) :
    0 ≤ cell1_1P x y := by
  have h1 : 0 ≤ x - (3/8:ℝ) := by linarith
  have h2 : 0 ≤ (13/32:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (5/16:ℝ) := by linarith
  have h4 : 0 ≤ (3/8:ℝ) - y := by linarith
  have h : 0 ≤ (60091793408/2025:ℝ) * (x - (3/8:ℝ))^0 * ((13/32:ℝ) - x)^4 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (34535899136/675:ℝ) * (x - (3/8:ℝ))^0 * ((13/32:ℝ) - x)^4 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (7138705408/75:ℝ) * (x - (3/8:ℝ))^0 * ((13/32:ℝ) - x)^4 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (36926652416/225:ℝ) * (x - (3/8:ℝ))^0 * ((13/32:ℝ) - x)^4 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (6765412352/75:ℝ) * (x - (3/8:ℝ))^0 * ((13/32:ℝ) - x)^4 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (292013735936/2025:ℝ) * (x - (3/8:ℝ))^1 * ((13/32:ℝ) - x)^3 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (130860187648/675:ℝ) * (x - (3/8:ℝ))^1 * ((13/32:ℝ) - x)^3 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (947912704/5:ℝ) * (x - (3/8:ℝ))^1 * ((13/32:ℝ) - x)^3 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (91964309504/225:ℝ) * (x - (3/8:ℝ))^1 * ((13/32:ℝ) - x)^3 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (6698303488/25:ℝ) * (x - (3/8:ℝ))^1 * ((13/32:ℝ) - x)^3 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (188548120576/675:ℝ) * (x - (3/8:ℝ))^2 * ((13/32:ℝ) - x)^2 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (28026339328/75:ℝ) * (x - (3/8:ℝ))^2 * ((13/32:ℝ) - x)^2 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (3656384512/25:ℝ) * (x - (3/8:ℝ))^2 * ((13/32:ℝ) - x)^2 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (25541214208/75:ℝ) * (x - (3/8:ℝ))^2 * ((13/32:ℝ) - x)^2 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (7183269888/25:ℝ) * (x - (3/8:ℝ))^2 * ((13/32:ℝ) - x)^2 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (496258777088/2025:ℝ) * (x - (3/8:ℝ))^3 * ((13/32:ℝ) - x)^1 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (250895925248/675:ℝ) * (x - (3/8:ℝ))^3 * ((13/32:ℝ) - x)^1 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (7980187648/75:ℝ) * (x - (3/8:ℝ))^3 * ((13/32:ℝ) - x)^1 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (25347227648/225:ℝ) * (x - (3/8:ℝ))^3 * ((13/32:ℝ) - x)^1 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (3300130816/25:ℝ) * (x - (3/8:ℝ))^3 * ((13/32:ℝ) - x)^1 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (162520875008/2025:ℝ) * (x - (3/8:ℝ))^4 * ((13/32:ℝ) - x)^0 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (94962515968/675:ℝ) * (x - (3/8:ℝ))^4 * ((13/32:ℝ) - x)^0 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (1362526208/25:ℝ) * (x - (3/8:ℝ))^4 * ((13/32:ℝ) - x)^0 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (3754360832/225:ℝ) * (x - (3/8:ℝ))^4 * ((13/32:ℝ) - x)^0 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (1679507456/75:ℝ) * (x - (3/8:ℝ))^4 * ((13/32:ℝ) - x)^0 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_1P; ring

lemma box26 {x y : ℝ} (a : (13/32:ℝ) ≤ x) (b : x ≤ (7/16:ℝ)) (c : (5/16:ℝ) ≤ y) (d : y ≤ (3/8:ℝ)) :
    0 ≤ cell1_1P x y := by
  have h1 : 0 ≤ x - (13/32:ℝ) := by linarith
  have h2 : 0 ≤ (7/16:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (5/16:ℝ) := by linarith
  have h4 : 0 ≤ (3/8:ℝ) - y := by linarith
  have h : 0 ≤ (162520875008/2025:ℝ) * (x - (13/32:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (94962515968/675:ℝ) * (x - (13/32:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (1362526208/25:ℝ) * (x - (13/32:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (3754360832/225:ℝ) * (x - (13/32:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (1679507456/75:ℝ) * (x - (13/32:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (803908222976/2025:ℝ) * (x - (13/32:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (169601400832/225:ℝ) * (x - (13/32:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (24720441344/75:ℝ) * (x - (13/32:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (4687659008/225:ℝ) * (x - (13/32:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (141426688/3:ℝ) * (x - (13/32:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (496197566464/675:ℝ) * (x - (13/32:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (341987295232/225:ℝ) * (x - (13/32:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (20396638208/25:ℝ) * (x - (13/32:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (4881645568/75:ℝ) * (x - (13/32:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (163708928/5:ℝ) * (x - (13/32:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (1216126386176/2025:ℝ) * (x - (13/32:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (181227487232/135:ℝ) * (x - (13/32:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (21566062592/25:ℝ) * (x - (13/32:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (6100615168/45:ℝ) * (x - (13/32:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (1043857408/75:ℝ) * (x - (13/32:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (368905551872/2025:ℝ) * (x - (13/32:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (5/16:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (32666288128/75:ℝ) * (x - (13/32:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (5/16:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (24137695232/75:ℝ) * (x - (13/32:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (5/16:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (16784556032/225:ℝ) * (x - (13/32:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (5/16:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (443809792/75:ℝ) * (x - (13/32:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (5/16:ℝ))^4 * ((3/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_1P; ring

lemma box27 {x y : ℝ} (a : (7/16:ℝ) ≤ x) (b : x ≤ (1/2:ℝ)) (c : (1/4:ℝ) ≤ y) (d : y ≤ (3/8:ℝ)) :
    0 ≤ cell1_1P x y := by
  have h1 : 0 ≤ x - (7/16:ℝ) := by linarith
  have h2 : 0 ≤ (1/2:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/4:ℝ) := by linarith
  have h4 : 0 ≤ (3/8:ℝ) - y := by linarith
  have h : 0 ≤ (4544150528/2025:ℝ) * (x - (7/16:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (390713344/75:ℝ) * (x - (7/16:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (256423936/75:ℝ) * (x - (7/16:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (22065152/45:ℝ) * (x - (7/16:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (1733632/75:ℝ) * (x - (7/16:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (21894987776/2025:ℝ) * (x - (7/16:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (17960271872/675:ℝ) * (x - (7/16:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (1482948608/75:ℝ) * (x - (7/16:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (945160192/225:ℝ) * (x - (7/16:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (12648448/75:ℝ) * (x - (7/16:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (13086097408/675:ℝ) * (x - (7/16:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (11299979264/225:ℝ) * (x - (7/16:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (41287680:ℝ) * (x - (7/16:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (33947648/3:ℝ) * (x - (7/16:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (19529728/25:ℝ) * (x - (7/16:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (31024480256/2025:ℝ) * (x - (7/16:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (9335472128/225:ℝ) * (x - (7/16:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (2773614592/75:ℝ) * (x - (7/16:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (2705195008/225:ℝ) * (x - (7/16:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (86769664/75:ℝ) * (x - (7/16:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (364642304/81:ℝ) * (x - (7/16:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (8549040128/675:ℝ) * (x - (7/16:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (903348224/75:ℝ) * (x - (7/16:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (198705152/45:ℝ) * (x - (7/16:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (39059456/75:ℝ) * (x - (7/16:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_1P; ring

lemma box28 {x y : ℝ} (a : (1/4:ℝ) ≤ x) (b : x ≤ (3/8:ℝ)) (c : (3/8:ℝ) ≤ y) (d : y ≤ (1/2:ℝ)) :
    0 ≤ cell1_2P x y := by
  have h1 : 0 ≤ x - (1/4:ℝ) := by linarith
  have h2 : 0 ≤ (3/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/8:ℝ) := by linarith
  have h4 : 0 ≤ (1/2:ℝ) - y := by linarith
  have h : 0 ≤ (15302656/75:ℝ) * (x - (1/4:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (259653632/225:ℝ) * (x - (1/4:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (179273728/75:ℝ) * (x - (1/4:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (290062336/135:ℝ) * (x - (1/4:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (859537408/1215:ℝ) * (x - (1/4:ℝ))^0 * ((3/8:ℝ) - x)^4 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (41156608/75:ℝ) * (x - (1/4:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (746504192/225:ℝ) * (x - (1/4:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (1631240192/225:ℝ) * (x - (1/4:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (13766623232/2025:ℝ) * (x - (1/4:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (14057996288/6075:ℝ) * (x - (1/4:ℝ))^1 * ((3/8:ℝ) - x)^3 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (12525568/25:ℝ) * (x - (1/4:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (250888192/75:ℝ) * (x - (1/4:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (118226944/15:ℝ) * (x - (1/4:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (5277974528/675:ℝ) * (x - (1/4:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (1124507648/405:ℝ) * (x - (1/4:ℝ))^2 * ((3/8:ℝ) - x)^2 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (13410304/75:ℝ) * (x - (1/4:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (310624256/225:ℝ) * (x - (1/4:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (90406912/25:ℝ) * (x - (1/4:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (104366080/27:ℝ) * (x - (1/4:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (8793792512/6075:ℝ) * (x - (1/4:ℝ))^3 * ((3/8:ℝ) - x)^1 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (1651712/75:ℝ) * (x - (1/4:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (8876032/45:ℝ) * (x - (1/4:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (133031936/225:ℝ) * (x - (1/4:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (1405349888/2025:ℝ) * (x - (1/4:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (67343360/243:ℝ) * (x - (1/4:ℝ))^4 * ((3/8:ℝ) - x)^0 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_2P; ring

lemma box29 {x y : ℝ} (a : (3/8:ℝ) ≤ x) (b : x ≤ (7/16:ℝ)) (c : (3/8:ℝ) ≤ y) (d : y ≤ (1/2:ℝ)) :
    0 ≤ cell1_2P x y := by
  have h1 : 0 ≤ x - (3/8:ℝ) := by linarith
  have h2 : 0 ≤ (7/16:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/8:ℝ) := by linarith
  have h4 : 0 ≤ (1/2:ℝ) - y := by linarith
  have h : 0 ≤ (26427392/75:ℝ) * (x - (3/8:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (142016512/45:ℝ) * (x - (3/8:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (2128510976/225:ℝ) * (x - (3/8:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (22485598208/2025:ℝ) * (x - (3/8:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (1077493760/243:ℝ) * (x - (3/8:ℝ))^0 * ((7/16:ℝ) - x)^4 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (10256384/15:ℝ) * (x - (3/8:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (1775501312/225:ℝ) * (x - (3/8:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (2087256064/75:ℝ) * (x - (3/8:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (24097980416/675:ℝ) * (x - (3/8:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (91273723904/6075:ℝ) * (x - (3/8:ℝ))^1 * ((7/16:ℝ) - x)^3 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (8101888/25:ℝ) * (x - (3/8:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (471433216/75:ℝ) * (x - (3/8:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (2178891776/75:ℝ) * (x - (3/8:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (28367618048/675:ℝ) * (x - (3/8:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (38182690816/2025:ℝ) * (x - (3/8:ℝ))^2 * ((7/16:ℝ) - x)^2 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (1220608/75:ℝ) * (x - (3/8:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (351371264/225:ℝ) * (x - (3/8:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (563101696/45:ℝ) * (x - (3/8:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (43346788352/2025:ℝ) * (x - (3/8:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (63084732416/6075:ℝ) * (x - (3/8:ℝ))^3 * ((7/16:ℝ) - x)^1 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (1733632/75:ℝ) * (x - (3/8:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (2060288/225:ℝ) * (x - (3/8:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (137148416/75:ℝ) * (x - (3/8:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (894267392/225:ℝ) * (x - (3/8:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (12870136832/6075:ℝ) * (x - (3/8:ℝ))^4 * ((7/16:ℝ) - x)^0 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_2P; ring

lemma box30 {x y : ℝ} (a : (7/16:ℝ) ≤ x) (b : x ≤ (15/32:ℝ)) (c : (3/8:ℝ) ≤ y) (d : y ≤ (13/32:ℝ)) :
    0 ≤ cell1_2P x y := by
  have h1 : 0 ≤ x - (7/16:ℝ) := by linarith
  have h2 : 0 ≤ (15/32:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/8:ℝ) := by linarith
  have h4 : 0 ≤ (13/32:ℝ) - y := by linarith
  have h : 0 ≤ (7100956672/75:ℝ) * (x - (7/16:ℝ))^0 * ((15/32:ℝ) - x)^4 * (y - (3/8:ℝ))^0 * ((13/32:ℝ) - y)^4 +
      (13203668992/45:ℝ) * (x - (7/16:ℝ))^0 * ((15/32:ℝ) - x)^4 * (y - (3/8:ℝ))^1 * ((13/32:ℝ) - y)^3 +
      (60658024448/75:ℝ) * (x - (7/16:ℝ))^0 * ((15/32:ℝ) - x)^4 * (y - (3/8:ℝ))^2 * ((13/32:ℝ) - y)^2 +
      (254736859136/225:ℝ) * (x - (7/16:ℝ))^0 * ((15/32:ℝ) - x)^4 * (y - (3/8:ℝ))^3 * ((13/32:ℝ) - y)^1 +
      (3170612805632/6075:ℝ) * (x - (7/16:ℝ))^0 * ((15/32:ℝ) - x)^4 * (y - (3/8:ℝ))^4 * ((13/32:ℝ) - y)^0 +
      (40105934848/75:ℝ) * (x - (7/16:ℝ))^1 * ((15/32:ℝ) - x)^3 * (y - (3/8:ℝ))^0 * ((13/32:ℝ) - y)^4 +
      (193709735936/225:ℝ) * (x - (7/16:ℝ))^1 * ((15/32:ℝ) - x)^3 * (y - (3/8:ℝ))^1 * ((13/32:ℝ) - y)^3 +
      (301369131008/225:ℝ) * (x - (7/16:ℝ))^1 * ((15/32:ℝ) - x)^3 * (y - (3/8:ℝ))^2 * ((13/32:ℝ) - y)^2 +
      (931466838016/405:ℝ) * (x - (7/16:ℝ))^1 * ((15/32:ℝ) - x)^3 * (y - (3/8:ℝ))^3 * ((13/32:ℝ) - y)^1 +
      (7811417243648/6075:ℝ) * (x - (7/16:ℝ))^1 * ((15/32:ℝ) - x)^3 * (y - (3/8:ℝ))^4 * ((13/32:ℝ) - y)^0 +
      (7300186112/5:ℝ) * (x - (7/16:ℝ))^2 * ((15/32:ℝ) - x)^2 * (y - (3/8:ℝ))^0 * ((13/32:ℝ) - y)^4 +
      (188835954688/75:ℝ) * (x - (7/16:ℝ))^2 * ((15/32:ℝ) - x)^2 * (y - (3/8:ℝ))^1 * ((13/32:ℝ) - y)^3 +
      (128165347328/75:ℝ) * (x - (7/16:ℝ))^2 * ((15/32:ℝ) - x)^2 * (y - (3/8:ℝ))^2 * ((13/32:ℝ) - y)^2 +
      (243307380736/135:ℝ) * (x - (7/16:ℝ))^2 * ((15/32:ℝ) - x)^2 * (y - (3/8:ℝ))^3 * ((13/32:ℝ) - y)^1 +
      (465708253184/405:ℝ) * (x - (7/16:ℝ))^2 * ((15/32:ℝ) - x)^2 * (y - (3/8:ℝ))^4 * ((13/32:ℝ) - y)^0 +
      (127399886848/75:ℝ) * (x - (7/16:ℝ))^3 * ((15/32:ℝ) - x)^1 * (y - (3/8:ℝ))^0 * ((13/32:ℝ) - y)^4 +
      (819659276288/225:ℝ) * (x - (7/16:ℝ))^3 * ((15/32:ℝ) - x)^1 * (y - (3/8:ℝ))^1 * ((13/32:ℝ) - y)^3 +
      (199443349504/75:ℝ) * (x - (7/16:ℝ))^3 * ((15/32:ℝ) - x)^1 * (y - (3/8:ℝ))^2 * ((13/32:ℝ) - y)^2 +
      (843680055296/675:ℝ) * (x - (7/16:ℝ))^3 * ((15/32:ℝ) - x)^1 * (y - (3/8:ℝ))^3 * ((13/32:ℝ) - y)^1 +
      (3244417875968/6075:ℝ) * (x - (7/16:ℝ))^3 * ((15/32:ℝ) - x)^1 * (y - (3/8:ℝ))^4 * ((13/32:ℝ) - y)^0 +
      (50892898304/75:ℝ) * (x - (7/16:ℝ))^4 * ((15/32:ℝ) - x)^0 * (y - (3/8:ℝ))^0 * ((13/32:ℝ) - y)^4 +
      (76146540544/45:ℝ) * (x - (7/16:ℝ))^4 * ((15/32:ℝ) - x)^0 * (y - (3/8:ℝ))^1 * ((13/32:ℝ) - y)^3 +
      (333063913472/225:ℝ) * (x - (7/16:ℝ))^4 * ((15/32:ℝ) - x)^0 * (y - (3/8:ℝ))^2 * ((13/32:ℝ) - y)^2 +
      (1245141008384/2025:ℝ) * (x - (7/16:ℝ))^4 * ((15/32:ℝ) - x)^0 * (y - (3/8:ℝ))^3 * ((13/32:ℝ) - y)^1 +
      (898855337984/6075:ℝ) * (x - (7/16:ℝ))^4 * ((15/32:ℝ) - x)^0 * (y - (3/8:ℝ))^4 * ((13/32:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_2P; ring

lemma box31 {x y : ℝ} (a : (7/16:ℝ) ≤ x) (b : x ≤ (15/32:ℝ)) (c : (13/32:ℝ) ≤ y) (d : y ≤ (7/16:ℝ)) :
    0 ≤ cell1_2P x y := by
  have h1 : 0 ≤ x - (7/16:ℝ) := by linarith
  have h2 : 0 ≤ (15/32:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (13/32:ℝ) := by linarith
  have h4 : 0 ≤ (7/16:ℝ) - y := by linarith
  have h : 0 ≤ (3170612805632/6075:ℝ) * (x - (7/16:ℝ))^0 * ((15/32:ℝ) - x)^4 * (y - (13/32:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (18487007248384/6075:ℝ) * (x - (7/16:ℝ))^0 * ((15/32:ℝ) - x)^4 * (y - (13/32:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (13246878711808/2025:ℝ) * (x - (7/16:ℝ))^0 * ((15/32:ℝ) - x)^4 * (y - (13/32:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (36795572027392/6075:ℝ) * (x - (7/16:ℝ))^0 * ((15/32:ℝ) - x)^4 * (y - (13/32:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (2474006020096/1215:ℝ) * (x - (7/16:ℝ))^0 * ((15/32:ℝ) - x)^4 * (y - (13/32:ℝ))^4 * ((7/16:ℝ) - y)^0 +
      (7811417243648/6075:ℝ) * (x - (7/16:ℝ))^1 * ((15/32:ℝ) - x)^3 * (y - (13/32:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (48519335378944/6075:ℝ) * (x - (7/16:ℝ))^1 * ((15/32:ℝ) - x)^3 * (y - (13/32:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (37259654987776/2025:ℝ) * (x - (7/16:ℝ))^1 * ((15/32:ℝ) - x)^3 * (y - (13/32:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (109619024232448/6075:ℝ) * (x - (7/16:ℝ))^1 * ((15/32:ℝ) - x)^3 * (y - (13/32:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (38542776467456/6075:ℝ) * (x - (7/16:ℝ))^1 * ((15/32:ℝ) - x)^3 * (y - (13/32:ℝ))^4 * ((7/16:ℝ) - y)^0 +
      (465708253184/405:ℝ) * (x - (7/16:ℝ))^2 * ((15/32:ℝ) - x)^2 * (y - (13/32:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (2995743883264/405:ℝ) * (x - (7/16:ℝ))^2 * ((15/32:ℝ) - x)^2 * (y - (13/32:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (12482596831232/675:ℝ) * (x - (7/16:ℝ))^2 * ((15/32:ℝ) - x)^2 * (y - (13/32:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (39461278711808/2025:ℝ) * (x - (7/16:ℝ))^2 * ((15/32:ℝ) - x)^2 * (y - (13/32:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (14661065900032/2025:ℝ) * (x - (7/16:ℝ))^2 * ((15/32:ℝ) - x)^2 * (y - (13/32:ℝ))^4 * ((7/16:ℝ) - y)^0 +
      (3244417875968/6075:ℝ) * (x - (7/16:ℝ))^3 * ((15/32:ℝ) - x)^1 * (y - (13/32:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (3672444502016/1215:ℝ) * (x - (7/16:ℝ))^3 * ((15/32:ℝ) - x)^1 * (y - (13/32:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (16154072449024/2025:ℝ) * (x - (7/16:ℝ))^3 * ((15/32:ℝ) - x)^1 * (y - (13/32:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (55192770838528/6075:ℝ) * (x - (7/16:ℝ))^3 * ((15/32:ℝ) - x)^1 * (y - (13/32:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (21843157188608/6075:ℝ) * (x - (7/16:ℝ))^3 * ((15/32:ℝ) - x)^1 * (y - (13/32:ℝ))^4 * ((7/16:ℝ) - y)^0 +
      (898855337984/6075:ℝ) * (x - (7/16:ℝ))^4 * ((15/32:ℝ) - x)^0 * (y - (13/32:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (691083935744/1215:ℝ) * (x - (7/16:ℝ))^4 * ((15/32:ℝ) - x)^0 * (y - (13/32:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (2717571874816/2025:ℝ) * (x - (7/16:ℝ))^4 * ((15/32:ℝ) - x)^0 * (y - (13/32:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (385176567808/243:ℝ) * (x - (7/16:ℝ))^4 * ((15/32:ℝ) - x)^0 * (y - (13/32:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (4031962677248/6075:ℝ) * (x - (7/16:ℝ))^4 * ((15/32:ℝ) - x)^0 * (y - (13/32:ℝ))^4 * ((7/16:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_2P; ring

lemma box32 {x y : ℝ} (a : (15/32:ℝ) ≤ x) (b : x ≤ (1/2:ℝ)) (c : (3/8:ℝ) ≤ y) (d : y ≤ (13/32:ℝ)) :
    0 ≤ cell1_2P x y := by
  have h1 : 0 ≤ x - (15/32:ℝ) := by linarith
  have h2 : 0 ≤ (1/2:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/8:ℝ) := by linarith
  have h4 : 0 ≤ (13/32:ℝ) - y := by linarith
  have h : 0 ≤ (50892898304/75:ℝ) * (x - (15/32:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (3/8:ℝ))^0 * ((13/32:ℝ) - y)^4 +
      (76146540544/45:ℝ) * (x - (15/32:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (3/8:ℝ))^1 * ((13/32:ℝ) - y)^3 +
      (333063913472/225:ℝ) * (x - (15/32:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (3/8:ℝ))^2 * ((13/32:ℝ) - y)^2 +
      (1245141008384/2025:ℝ) * (x - (15/32:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (3/8:ℝ))^3 * ((13/32:ℝ) - y)^1 +
      (898855337984/6075:ℝ) * (x - (15/32:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (3/8:ℝ))^4 * ((13/32:ℝ) - y)^0 +
      (93247766528/25:ℝ) * (x - (15/32:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (3/8:ℝ))^0 * ((13/32:ℝ) - y)^4 +
      (2226202345472/225:ℝ) * (x - (15/32:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (3/8:ℝ))^1 * ((13/32:ℝ) - y)^3 +
      (2066181259264/225:ℝ) * (x - (15/32:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (3/8:ℝ))^2 * ((13/32:ℝ) - y)^2 +
      (7430087901184/2025:ℝ) * (x - (15/32:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (3/8:ℝ))^3 * ((13/32:ℝ) - y)^1 +
      (3946424827904/6075:ℝ) * (x - (15/32:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (3/8:ℝ))^4 * ((13/32:ℝ) - y)^0 +
      (188844343296/25:ℝ) * (x - (15/32:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (3/8:ℝ))^0 * ((13/32:ℝ) - y)^4 +
      (1595379023872/75:ℝ) * (x - (15/32:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (3/8:ℝ))^1 * ((13/32:ℝ) - y)^3 +
      (106401103872/5:ℝ) * (x - (15/32:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (3/8:ℝ))^2 * ((13/32:ℝ) - y)^2 +
      (2038528212992/225:ℝ) * (x - (15/32:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (3/8:ℝ))^3 * ((13/32:ℝ) - y)^1 +
      (3030548217856/2025:ℝ) * (x - (15/32:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (3/8:ℝ))^4 * ((13/32:ℝ) - y)^0 +
      (165893111808/25:ℝ) * (x - (15/32:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (3/8:ℝ))^0 * ((13/32:ℝ) - y)^4 +
      (4419856891904/225:ℝ) * (x - (15/32:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (3/8:ℝ))^1 * ((13/32:ℝ) - y)^3 +
      (4714699685888/225:ℝ) * (x - (15/32:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (3/8:ℝ))^2 * ((13/32:ℝ) - y)^2 +
      (19413138931712/2025:ℝ) * (x - (15/32:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (3/8:ℝ))^3 * ((13/32:ℝ) - y)^1 +
      (9961434251264/6075:ℝ) * (x - (15/32:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (3/8:ℝ))^4 * ((13/32:ℝ) - y)^0 +
      (159987531776/75:ℝ) * (x - (15/32:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (3/8:ℝ))^0 * ((13/32:ℝ) - y)^4 +
      (295815872512/45:ℝ) * (x - (15/32:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (3/8:ℝ))^1 * ((13/32:ℝ) - y)^3 +
      (331920441344/45:ℝ) * (x - (15/32:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (3/8:ℝ))^2 * ((13/32:ℝ) - y)^2 +
      (7250341003264/2025:ℝ) * (x - (15/32:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (3/8:ℝ))^3 * ((13/32:ℝ) - y)^1 +
      (3916615909376/6075:ℝ) * (x - (15/32:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (3/8:ℝ))^4 * ((13/32:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_2P; ring

lemma box33 {x y : ℝ} (a : (15/32:ℝ) ≤ x) (b : x ≤ (1/2:ℝ)) (c : (13/32:ℝ) ≤ y) (d : y ≤ (7/16:ℝ)) :
    0 ≤ cell1_2P x y := by
  have h1 : 0 ≤ x - (15/32:ℝ) := by linarith
  have h2 : 0 ≤ (1/2:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (13/32:ℝ) := by linarith
  have h4 : 0 ≤ (7/16:ℝ) - y := by linarith
  have h : 0 ≤ (898855337984/6075:ℝ) * (x - (15/32:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (13/32:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (691083935744/1215:ℝ) * (x - (15/32:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (13/32:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (2717571874816/2025:ℝ) * (x - (15/32:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (13/32:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (385176567808/243:ℝ) * (x - (15/32:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (13/32:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (4031962677248/6075:ℝ) * (x - (15/32:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (13/32:ℝ))^4 * ((7/16:ℝ) - y)^0 +
      (3946424827904/6075:ℝ) * (x - (15/32:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (13/32:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (1856226983936/1215:ℝ) * (x - (15/32:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (13/32:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (5586502549504/2025:ℝ) * (x - (15/32:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (13/32:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (21842542723072/6075:ℝ) * (x - (15/32:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (13/32:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (10412544229376/6075:ℝ) * (x - (15/32:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (13/32:ℝ))^4 * ((7/16:ℝ) - y)^0 +
      (3030548217856/2025:ℝ) * (x - (15/32:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (13/32:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (1179526365184/405:ℝ) * (x - (15/32:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (13/32:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (1915026931712/675:ℝ) * (x - (15/32:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (13/32:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (6111050596352/2025:ℝ) * (x - (15/32:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (13/32:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (129218117632/81:ℝ) * (x - (15/32:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (13/32:ℝ))^4 * ((7/16:ℝ) - y)^0 +
      (9961434251264/6075:ℝ) * (x - (15/32:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (13/32:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (21452057214976/6075:ℝ) * (x - (15/32:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (13/32:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (5644937592832/2025:ℝ) * (x - (15/32:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (13/32:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (9744324493312/6075:ℝ) * (x - (15/32:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (13/32:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (4294933741568/6075:ℝ) * (x - (15/32:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (13/32:ℝ))^4 * ((7/16:ℝ) - y)^0 +
      (3916615909376/6075:ℝ) * (x - (15/32:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (13/32:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (9581904265216/6075:ℝ) * (x - (15/32:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (13/32:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (2767301115904/2025:ℝ) * (x - (15/32:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (13/32:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (3621328519168/6075:ℝ) * (x - (15/32:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (13/32:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (983413293056/6075:ℝ) * (x - (15/32:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (13/32:ℝ))^4 * ((7/16:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_2P; ring

lemma box34 {x y : ℝ} (a : (7/16:ℝ) ≤ x) (b : x ≤ (1/2:ℝ)) (c : (7/16:ℝ) ≤ y) (d : y ≤ (1/2:ℝ)) :
    0 ≤ cell1_2P x y := by
  have h1 : 0 ≤ x - (7/16:ℝ) := by linarith
  have h2 : 0 ≤ (1/2:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (7/16:ℝ) := by linarith
  have h4 : 0 ≤ (1/2:ℝ) - y := by linarith
  have h : 0 ≤ (9664086016/1215:ℝ) * (x - (7/16:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (7/16:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (292379754496/6075:ℝ) * (x - (7/16:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (7/16:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (42870800384/405:ℝ) * (x - (7/16:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (7/16:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (605006135296/6075:ℝ) * (x - (7/16:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (7/16:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (205922189312/6075:ℝ) * (x - (7/16:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (7/16:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (107833720832/6075:ℝ) * (x - (7/16:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (7/16:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (731069022208/6075:ℝ) * (x - (7/16:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (7/16:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (588634390528/2025:ℝ) * (x - (7/16:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (7/16:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (1781014724608/6075:ℝ) * (x - (7/16:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (7/16:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (127604359168/1215:ℝ) * (x - (7/16:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (7/16:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (24604573696/2025:ℝ) * (x - (7/16:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (7/16:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (199956365312/2025:ℝ) * (x - (7/16:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (7/16:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (186749812736/675:ℝ) * (x - (7/16:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (7/16:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (624649306112/2025:ℝ) * (x - (7/16:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (7/16:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (47917826048/405:ℝ) * (x - (7/16:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (7/16:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (18188337152/6075:ℝ) * (x - (7/16:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (7/16:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (35834298368/1215:ℝ) * (x - (7/16:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (7/16:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (213572386816/2025:ℝ) * (x - (7/16:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (7/16:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (165599510528/1215:ℝ) * (x - (7/16:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (7/16:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (69587697664/1215:ℝ) * (x - (7/16:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (7/16:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (3841458176/6075:ℝ) * (x - (7/16:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (7/16:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (17805869056/6075:ℝ) * (x - (7/16:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (7/16:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (27510439936/2025:ℝ) * (x - (7/16:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (7/16:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (129872429056/6075:ℝ) * (x - (7/16:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (7/16:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (61224255488/6075:ℝ) * (x - (7/16:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (7/16:ℝ))^4 * ((1/2:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_2P; ring

lemma box35 {x y : ℝ} (a : (1/4:ℝ) ≤ x) (b : x ≤ (1/2:ℝ)) (c : (1/2:ℝ) ≤ y) (d : y ≤ (3/4:ℝ)) :
    0 ≤ cell1_3P x y := by
  have h1 : 0 ≤ x - (1/4:ℝ) := by linarith
  have h2 : 0 ≤ (1/2:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/2:ℝ) := by linarith
  have h4 : 0 ≤ (3/4:ℝ) - y := by linarith
  have h : 0 ≤ (3357568/1215:ℝ) * (x - (1/4:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (1/2:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (6631936/405:ℝ) * (x - (1/4:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (1/2:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (8002816/225:ℝ) * (x - (1/4:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (1/2:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (503296/15:ℝ) * (x - (1/4:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (1/2:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (869248/75:ℝ) * (x - (1/4:ℝ))^0 * ((1/2:ℝ) - x)^4 * (y - (1/2:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (42676736/6075:ℝ) * (x - (1/4:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (1/2:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (1130496/25:ℝ) * (x - (1/4:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (1/2:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (7864832/75:ℝ) * (x - (1/4:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (1/2:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (7810048/75:ℝ) * (x - (1/4:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (1/2:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (935936/25:ℝ) * (x - (1/4:ℝ))^1 * ((1/2:ℝ) - x)^3 * (y - (1/2:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (11599744/2025:ℝ) * (x - (1/4:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (1/2:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (1143296/27:ℝ) * (x - (1/4:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (1/2:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (8144128/75:ℝ) * (x - (1/4:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (1/2:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (580096/5:ℝ) * (x - (1/4:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (1/2:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (220032/5:ℝ) * (x - (1/4:ℝ))^2 * ((1/2:ℝ) - x)^2 * (y - (1/2:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (10025984/6075:ℝ) * (x - (1/4:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (1/2:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (31164416/2025:ℝ) * (x - (1/4:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (1/2:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (10382848/225:ℝ) * (x - (1/4:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (1/2:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (4103168/75:ℝ) * (x - (1/4:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (1/2:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (1670656/75:ℝ) * (x - (1/4:ℝ))^3 * ((1/2:ℝ) - x)^1 * (y - (1/2:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (934208/6075:ℝ) * (x - (1/4:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (1/2:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (1195264/675:ℝ) * (x - (1/4:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (1/2:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (500608/75:ℝ) * (x - (1/4:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (1/2:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (686336/75:ℝ) * (x - (1/4:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (1/2:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (306496/75:ℝ) * (x - (1/4:ℝ))^4 * ((1/2:ℝ) - x)^0 * (y - (1/2:ℝ))^4 * ((3/4:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell1_3P; ring

lemma box36 {x y : ℝ} (a : (1/2:ℝ) ≤ x) (b : x ≤ (1:ℝ)) (c : (0:ℝ) ≤ y) (d : y ≤ (1/4:ℝ)) :
    0 ≤ cell2_0P x y := by
  have h1 : 0 ≤ x - (1/2:ℝ) := by linarith
  have h2 : 0 ≤ (1:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (0:ℝ) := by linarith
  have h4 : 0 ≤ (1/4:ℝ) - y := by linarith
  have h : 0 ≤ (9578/75:ℝ) * (x - (1/2:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (0:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (32168/75:ℝ) * (x - (1/2:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (0:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (36284/75:ℝ) * (x - (1/2:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (0:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (147752/675:ℝ) * (x - (1/2:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (0:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (2782/81:ℝ) * (x - (1/2:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (0:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (52814/75:ℝ) * (x - (1/2:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (0:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (37336/15:ℝ) * (x - (1/2:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (0:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (3068:ℝ) * (x - (1/2:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (0:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (1061816/675:ℝ) * (x - (1/2:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (0:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (63914/225:ℝ) * (x - (1/2:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (0:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (18374/15:ℝ) * (x - (1/2:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (0:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (67352/15:ℝ) * (x - (1/2:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (0:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (147068/25:ℝ) * (x - (1/2:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (0:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (2219512/675:ℝ) * (x - (1/2:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (0:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (448718/675:ℝ) * (x - (1/2:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (0:ℝ))^4 * ((1/4:ℝ) - y)^0 +
      (53626/75:ℝ) * (x - (1/2:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (0:ℝ))^0 * ((1/4:ℝ) - y)^4 +
      (202216/75:ℝ) * (x - (1/2:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (0:ℝ))^1 * ((1/4:ℝ) - y)^3 +
      (55468/15:ℝ) * (x - (1/2:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (0:ℝ))^2 * ((1/4:ℝ) - y)^2 +
      (297032/135:ℝ) * (x - (1/2:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (0:ℝ))^3 * ((1/4:ℝ) - y)^1 +
      (975262/2025:ℝ) * (x - (1/2:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (0:ℝ))^4 * ((1/4:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_0P; ring

lemma box37 {x y : ℝ} (a : (1/2:ℝ) ≤ x) (b : x ≤ (1:ℝ)) (c : (1/4:ℝ) ≤ y) (d : y ≤ (3/8:ℝ)) :
    0 ≤ cell2_1P x y := by
  have h1 : 0 ≤ x - (1/2:ℝ) := by linarith
  have h2 : 0 ≤ (1:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/4:ℝ) := by linarith
  have h4 : 0 ≤ (3/8:ℝ) - y := by linarith
  have h : 0 ≤ (44512/81:ℝ) * (x - (1/2:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (1043584/675:ℝ) * (x - (1/2:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (110272/75:ℝ) * (x - (1/2:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (24256/45:ℝ) * (x - (1/2:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (4768/75:ℝ) * (x - (1/2:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (1022624/225:ℝ) * (x - (1/2:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (9912704/675:ℝ) * (x - (1/2:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (1273792/75:ℝ) * (x - (1/2:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (616256/75:ℝ) * (x - (1/2:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (34208/25:ℝ) * (x - (1/2:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (7179488/675:ℝ) * (x - (1/2:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (25320832/675:ℝ) * (x - (1/2:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (3654464/75:ℝ) * (x - (1/2:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (2069696/75:ℝ) * (x - (1/2:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (28704/5:ℝ) * (x - (1/2:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 +
      (15604192/2025:ℝ) * (x - (1/2:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (1/4:ℝ))^0 * ((3/8:ℝ) - y)^4 +
      (2147456/75:ℝ) * (x - (1/2:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (1/4:ℝ))^1 * ((3/8:ℝ) - y)^3 +
      (2970176/75:ℝ) * (x - (1/2:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (1/4:ℝ))^2 * ((3/8:ℝ) - y)^2 +
      (5440064/225:ℝ) * (x - (1/2:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (1/4:ℝ))^3 * ((3/8:ℝ) - y)^1 +
      (412576/75:ℝ) * (x - (1/2:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (1/4:ℝ))^4 * ((3/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_1P; ring

lemma box38 {x y : ℝ} (a : (1/2:ℝ) ≤ x) (b : x ≤ (9/16:ℝ)) (c : (3/8:ℝ) ≤ y) (d : y ≤ (7/16:ℝ)) :
    0 ≤ cell2_2P x y := by
  have h1 : 0 ≤ x - (1/2:ℝ) := by linarith
  have h2 : 0 ≤ (9/16:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/8:ℝ) := by linarith
  have h4 : 0 ≤ (7/16:ℝ) - y := by linarith
  have h : 0 ≤ (39059456/75:ℝ) * (x - (1/2:ℝ))^0 * ((9/16:ℝ) - x)^3 * (y - (3/8:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (253493248/225:ℝ) * (x - (1/2:ℝ))^0 * ((9/16:ℝ) - x)^3 * (y - (3/8:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (157155328/225:ℝ) * (x - (1/2:ℝ))^0 * ((9/16:ℝ) - x)^3 * (y - (3/8:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (269287424/2025:ℝ) * (x - (1/2:ℝ))^0 * ((9/16:ℝ) - x)^3 * (y - (3/8:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (240091136/6075:ℝ) * (x - (1/2:ℝ))^0 * ((9/16:ℝ) - x)^3 * (y - (3/8:ℝ))^4 * ((7/16:ℝ) - y)^0 +
      (69206016/25:ℝ) * (x - (1/2:ℝ))^1 * ((9/16:ℝ) - x)^2 * (y - (3/8:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (546635776/75:ℝ) * (x - (1/2:ℝ))^1 * ((9/16:ℝ) - x)^2 * (y - (3/8:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (1472462848/225:ℝ) * (x - (1/2:ℝ))^1 * ((9/16:ℝ) - x)^2 * (y - (3/8:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (4851286016/2025:ℝ) * (x - (1/2:ℝ))^1 * ((9/16:ℝ) - x)^2 * (y - (3/8:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (29900800/81:ℝ) * (x - (1/2:ℝ))^1 * ((9/16:ℝ) - x)^2 * (y - (3/8:ℝ))^4 * ((7/16:ℝ) - y)^0 +
      (109576192/25:ℝ) * (x - (1/2:ℝ))^2 * ((9/16:ℝ) - x)^1 * (y - (3/8:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (962461696/75:ℝ) * (x - (1/2:ℝ))^2 * ((9/16:ℝ) - x)^1 * (y - (3/8:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (3025534976/225:ℝ) * (x - (1/2:ℝ))^2 * ((9/16:ℝ) - x)^1 * (y - (3/8:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (12207161344/2025:ℝ) * (x - (1/2:ℝ))^2 * ((9/16:ℝ) - x)^1 * (y - (3/8:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (138870784/135:ℝ) * (x - (1/2:ℝ))^2 * ((9/16:ℝ) - x)^1 * (y - (3/8:ℝ))^4 * ((7/16:ℝ) - y)^0 +
      (161447936/75:ℝ) * (x - (1/2:ℝ))^3 * ((9/16:ℝ) - x)^0 * (y - (3/8:ℝ))^0 * ((7/16:ℝ) - y)^4 +
      (1516306432/225:ℝ) * (x - (1/2:ℝ))^3 * ((9/16:ℝ) - x)^0 * (y - (3/8:ℝ))^1 * ((7/16:ℝ) - y)^3 +
      (1733230592/225:ℝ) * (x - (1/2:ℝ))^3 * ((9/16:ℝ) - x)^0 * (y - (3/8:ℝ))^2 * ((7/16:ℝ) - y)^2 +
      (7763181568/2025:ℝ) * (x - (1/2:ℝ))^3 * ((9/16:ℝ) - x)^0 * (y - (3/8:ℝ))^3 * ((7/16:ℝ) - y)^1 +
      (4350230528/6075:ℝ) * (x - (1/2:ℝ))^3 * ((9/16:ℝ) - x)^0 * (y - (3/8:ℝ))^4 * ((7/16:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_2P; ring

lemma box39 {x y : ℝ} (a : (1/2:ℝ) ≤ x) (b : x ≤ (9/16:ℝ)) (c : (7/16:ℝ) ≤ y) (d : y ≤ (1/2:ℝ)) :
    0 ≤ cell2_2P x y := by
  have h1 : 0 ≤ x - (1/2:ℝ) := by linarith
  have h2 : 0 ≤ (9/16:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (7/16:ℝ) := by linarith
  have h4 : 0 ≤ (1/2:ℝ) - y := by linarith
  have h : 0 ≤ (240091136/6075:ℝ) * (x - (1/2:ℝ))^0 * ((9/16:ℝ) - x)^3 * (y - (7/16:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (1112866816/6075:ℝ) * (x - (1/2:ℝ))^0 * ((9/16:ℝ) - x)^3 * (y - (7/16:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (1719402496/2025:ℝ) * (x - (1/2:ℝ))^0 * ((9/16:ℝ) - x)^3 * (y - (7/16:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (8117026816/6075:ℝ) * (x - (1/2:ℝ))^0 * ((9/16:ℝ) - x)^3 * (y - (7/16:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (3826515968/6075:ℝ) * (x - (1/2:ℝ))^0 * ((9/16:ℝ) - x)^3 * (y - (7/16:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (29900800/81:ℝ) * (x - (1/2:ℝ))^1 * ((9/16:ℝ) - x)^2 * (y - (7/16:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (376291328/675:ℝ) * (x - (1/2:ℝ))^1 * ((9/16:ℝ) - x)^2 * (y - (7/16:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (694976512/675:ℝ) * (x - (1/2:ℝ))^1 * ((9/16:ℝ) - x)^2 * (y - (7/16:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (3954704384/2025:ℝ) * (x - (1/2:ℝ))^1 * ((9/16:ℝ) - x)^2 * (y - (7/16:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (249561088/225:ℝ) * (x - (1/2:ℝ))^1 * ((9/16:ℝ) - x)^2 * (y - (7/16:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (138870784/135:ℝ) * (x - (1/2:ℝ))^2 * ((9/16:ℝ) - x)^1 * (y - (7/16:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (4457332736/2025:ℝ) * (x - (1/2:ℝ))^2 * ((9/16:ℝ) - x)^1 * (y - (7/16:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (265355264/135:ℝ) * (x - (1/2:ℝ))^2 * ((9/16:ℝ) - x)^1 * (y - (7/16:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (344981504/225:ℝ) * (x - (1/2:ℝ))^2 * ((9/16:ℝ) - x)^1 * (y - (7/16:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (1493696512/2025:ℝ) * (x - (1/2:ℝ))^2 * ((9/16:ℝ) - x)^1 * (y - (7/16:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (4350230528/6075:ℝ) * (x - (1/2:ℝ))^3 * ((9/16:ℝ) - x)^0 * (y - (7/16:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (2302459904/1215:ℝ) * (x - (1/2:ℝ))^3 * ((9/16:ℝ) - x)^0 * (y - (7/16:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (3821830144/2025:ℝ) * (x - (1/2:ℝ))^3 * ((9/16:ℝ) - x)^0 * (y - (7/16:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (1196294144/1215:ℝ) * (x - (1/2:ℝ))^3 * ((9/16:ℝ) - x)^0 * (y - (7/16:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (334594048/1215:ℝ) * (x - (1/2:ℝ))^3 * ((9/16:ℝ) - x)^0 * (y - (7/16:ℝ))^4 * ((1/2:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_2P; ring

lemma box40 {x y : ℝ} (a : (9/16:ℝ) ≤ x) (b : x ≤ (5/8:ℝ)) (c : (3/8:ℝ) ≤ y) (d : y ≤ (1/2:ℝ)) :
    0 ≤ cell2_2P x y := by
  have h1 : 0 ≤ x - (9/16:ℝ) := by linarith
  have h2 : 0 ≤ (5/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/8:ℝ) := by linarith
  have h4 : 0 ≤ (1/2:ℝ) - y := by linarith
  have h : 0 ≤ (10090496/75:ℝ) * (x - (9/16:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (68452352/225:ℝ) * (x - (9/16:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (46321664/225:ℝ) * (x - (9/16:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (21962752/405:ℝ) * (x - (9/16:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (20912128/1215:ℝ) * (x - (9/16:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (2666496/5:ℝ) * (x - (9/16:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (98779136/75:ℝ) * (x - (9/16:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (9379840/9:ℝ) * (x - (9/16:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (644202496/2025:ℝ) * (x - (9/16:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (38588416/675:ℝ) * (x - (9/16:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (17293312/25:ℝ) * (x - (9/16:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (137732096/75:ℝ) * (x - (9/16:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (14753792/9:ℝ) * (x - (9/16:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (1191870464/2025:ℝ) * (x - (9/16:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (185196544/2025:ℝ) * (x - (9/16:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (22052864/75:ℝ) * (x - (9/16:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (186269696/225:ℝ) * (x - (9/16:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (4046848/5:ℝ) * (x - (9/16:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (222035968/675:ℝ) * (x - (9/16:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (63864832/1215:ℝ) * (x - (9/16:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_2P; ring

lemma box41 {x y : ℝ} (a : (5/8:ℝ) ≤ x) (b : x ≤ (3/4:ℝ)) (c : (3/8:ℝ) ≤ y) (d : y ≤ (1/2:ℝ)) :
    0 ≤ cell2_2P x y := by
  have h1 : 0 ≤ x - (5/8:ℝ) := by linarith
  have h2 : 0 ≤ (3/4:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/8:ℝ) := by linarith
  have h4 : 0 ≤ (1/2:ℝ) - y := by linarith
  have h : 0 ≤ (2756608/75:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (23283712/225:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (505856/5:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (27754496/675:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (7983104/1215:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (3946496/25:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (35418112/75:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (22532096/45:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (451403776/2025:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (73447424/2025:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (5535744/25:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (52344832/75:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (35719168/45:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (782409728/2025:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (15480832/225:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (7604224/75:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (75022336/225:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (90136576/225:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (422895616/2025:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (244025344/6075:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_2P; ring

lemma box42 {x y : ℝ} (a : (3/4:ℝ) ≤ x) (b : x ≤ (1:ℝ)) (c : (3/8:ℝ) ≤ y) (d : y ≤ (1/2:ℝ)) :
    0 ≤ cell2_2P x y := by
  have h1 : 0 ≤ x - (3/4:ℝ) := by linarith
  have h2 : 0 ≤ (1:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/8:ℝ) := by linarith
  have h4 : 0 ≤ (1/2:ℝ) - y := by linarith
  have h : 0 ≤ (950528/75:ℝ) * (x - (3/4:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (9377792/225:ℝ) * (x - (3/4:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (11267072/225:ℝ) * (x - (3/4:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (52861952/2025:ℝ) * (x - (3/4:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (30503168/6075:ℝ) * (x - (3/4:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (1467648/25:ℝ) * (x - (3/4:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (15047168/75:ℝ) * (x - (3/4:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (56754688/225:ℝ) * (x - (3/4:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (280155136/2025:ℝ) * (x - (3/4:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (18892544/675:ℝ) * (x - (3/4:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (2224384/25:ℝ) * (x - (3/4:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (23591936/75:ℝ) * (x - (3/4:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (92647424/225:ℝ) * (x - (3/4:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (19174400/81:ℝ) * (x - (3/4:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (102260992/2025:ℝ) * (x - (3/4:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 +
      (3300608/75:ℝ) * (x - (3/4:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (3/8:ℝ))^0 * ((1/2:ℝ) - y)^4 +
      (7194112/45:ℝ) * (x - (3/4:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (3/8:ℝ))^1 * ((1/2:ℝ) - y)^3 +
      (16199168/75:ℝ) * (x - (3/4:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (3/8:ℝ))^2 * ((1/2:ℝ) - y)^2 +
      (3218432/25:ℝ) * (x - (3/4:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (3/8:ℝ))^3 * ((1/2:ℝ) - y)^1 +
      (34744576/1215:ℝ) * (x - (3/4:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (3/8:ℝ))^4 * ((1/2:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_2P; ring

lemma box43 {x y : ℝ} (a : (1/2:ℝ) ≤ x) (b : x ≤ (5/8:ℝ)) (c : (1/2:ℝ) ≤ y) (d : y ≤ (5/8:ℝ)) :
    0 ≤ cell2_3P x y := by
  have h1 : 0 ≤ x - (1/2:ℝ) := by linarith
  have h2 : 0 ≤ (5/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/2:ℝ) := by linarith
  have h4 : 0 ≤ (5/8:ℝ) - y := by linarith
  have h : 0 ≤ (29894656/6075:ℝ) * (x - (1/2:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (1/2:ℝ))^0 * ((5/8:ℝ) - y)^4 +
      (231907328/6075:ℝ) * (x - (1/2:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (1/2:ℝ))^1 * ((5/8:ℝ) - y)^3 +
      (209137664/2025:ℝ) * (x - (1/2:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (1/2:ℝ))^2 * ((5/8:ℝ) - y)^2 +
      (690802688/6075:ℝ) * (x - (1/2:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (1/2:ℝ))^3 * ((5/8:ℝ) - y)^1 +
      (265320448/6075:ℝ) * (x - (1/2:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (1/2:ℝ))^4 * ((5/8:ℝ) - y)^0 +
      (5199872/2025:ℝ) * (x - (1/2:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (1/2:ℝ))^0 * ((5/8:ℝ) - y)^4 +
      (21880832/675:ℝ) * (x - (1/2:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (1/2:ℝ))^1 * ((5/8:ℝ) - y)^3 +
      (90269696/675:ℝ) * (x - (1/2:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (1/2:ℝ))^2 * ((5/8:ℝ) - y)^2 +
      (15106048/81:ℝ) * (x - (1/2:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (1/2:ℝ))^3 * ((5/8:ℝ) - y)^1 +
      (55734272/675:ℝ) * (x - (1/2:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (1/2:ℝ))^4 * ((5/8:ℝ) - y)^0 +
      (2127872/675:ℝ) * (x - (1/2:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (1/2:ℝ))^0 * ((5/8:ℝ) - y)^4 +
      (2891776/2025:ℝ) * (x - (1/2:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (1/2:ℝ))^1 * ((5/8:ℝ) - y)^3 +
      (23158784/675:ℝ) * (x - (1/2:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (1/2:ℝ))^2 * ((5/8:ℝ) - y)^2 +
      (56004608/675:ℝ) * (x - (1/2:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (1/2:ℝ))^3 * ((5/8:ℝ) - y)^1 +
      (94963712/2025:ℝ) * (x - (1/2:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (1/2:ℝ))^4 * ((5/8:ℝ) - y)^0 +
      (7983104/1215:ℝ) * (x - (1/2:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (1/2:ℝ))^0 * ((5/8:ℝ) - y)^4 +
      (69533696/6075:ℝ) * (x - (1/2:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (1/2:ℝ))^1 * ((5/8:ℝ) - y)^3 +
      (20744192/2025:ℝ) * (x - (1/2:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (1/2:ℝ))^2 * ((5/8:ℝ) - y)^2 +
      (87769088/6075:ℝ) * (x - (1/2:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (1/2:ℝ))^3 * ((5/8:ℝ) - y)^1 +
      (55072768/6075:ℝ) * (x - (1/2:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (1/2:ℝ))^4 * ((5/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_3P; ring

lemma box44 {x y : ℝ} (a : (1/2:ℝ) ≤ x) (b : x ≤ (5/8:ℝ)) (c : (5/8:ℝ) ≤ y) (d : y ≤ (3/4:ℝ)) :
    0 ≤ cell2_3P x y := by
  have h1 : 0 ≤ x - (1/2:ℝ) := by linarith
  have h2 : 0 ≤ (5/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (5/8:ℝ) := by linarith
  have h4 : 0 ≤ (3/4:ℝ) - y := by linarith
  have h : 0 ≤ (265320448/6075:ℝ) * (x - (1/2:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (5/8:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (159084544/675:ℝ) * (x - (1/2:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (5/8:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (35188736/75:ℝ) * (x - (1/2:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (5/8:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (2039808/5:ℝ) * (x - (1/2:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (5/8:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (9807872/75:ℝ) * (x - (1/2:ℝ))^0 * ((5/8:ℝ) - x)^3 * (y - (5/8:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (55734272/675:ℝ) * (x - (1/2:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (5/8:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (959971328/2025:ℝ) * (x - (1/2:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (5/8:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (224196608/225:ℝ) * (x - (1/2:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (5/8:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (68009984/75:ℝ) * (x - (1/2:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (5/8:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (22636544/75:ℝ) * (x - (1/2:ℝ))^1 * ((5/8:ℝ) - x)^2 * (y - (5/8:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (94963712/2025:ℝ) * (x - (1/2:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (5/8:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (591695872/2025:ℝ) * (x - (1/2:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (5/8:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (148946944/225:ℝ) * (x - (1/2:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (5/8:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (48062464/75:ℝ) * (x - (1/2:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (5/8:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (16807936/75:ℝ) * (x - (1/2:ℝ))^2 * ((5/8:ℝ) - x)^1 * (y - (5/8:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (55072768/6075:ℝ) * (x - (1/2:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (5/8:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (117604352/2025:ℝ) * (x - (1/2:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (5/8:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (6350848/45:ℝ) * (x - (1/2:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (5/8:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (10969088/75:ℝ) * (x - (1/2:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (5/8:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (4059136/75:ℝ) * (x - (1/2:ℝ))^3 * ((5/8:ℝ) - x)^0 * (y - (5/8:ℝ))^4 * ((3/4:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_3P; ring

lemma box45 {x y : ℝ} (a : (5/8:ℝ) ≤ x) (b : x ≤ (3/4:ℝ)) (c : (1/2:ℝ) ≤ y) (d : y ≤ (5/8:ℝ)) :
    0 ≤ cell2_3P x y := by
  have h1 : 0 ≤ x - (5/8:ℝ) := by linarith
  have h2 : 0 ≤ (3/4:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/2:ℝ) := by linarith
  have h4 : 0 ≤ (5/8:ℝ) - y := by linarith
  have h : 0 ≤ (7983104/1215:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (1/2:ℝ))^0 * ((5/8:ℝ) - y)^4 +
      (69533696/6075:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (1/2:ℝ))^1 * ((5/8:ℝ) - y)^3 +
      (20744192/2025:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (1/2:ℝ))^2 * ((5/8:ℝ) - y)^2 +
      (87769088/6075:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (1/2:ℝ))^3 * ((5/8:ℝ) - y)^1 +
      (55072768/6075:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (1/2:ℝ))^4 * ((5/8:ℝ) - y)^0 +
      (73447424/2025:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (1/2:ℝ))^0 * ((5/8:ℝ) - y)^4 +
      (15130624/225:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (1/2:ℝ))^1 * ((5/8:ℝ) - y)^3 +
      (733184/27:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (1/2:ℝ))^2 * ((5/8:ℝ) - y)^2 +
      (7524352/2025:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (1/2:ℝ))^3 * ((5/8:ℝ) - y)^1 +
      (5060608/675:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (1/2:ℝ))^4 * ((5/8:ℝ) - y)^0 +
      (15480832/225:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (1/2:ℝ))^0 * ((5/8:ℝ) - y)^4 +
      (332210176/2025:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (1/2:ℝ))^1 * ((5/8:ℝ) - y)^3 +
      (80611328/675:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (1/2:ℝ))^2 * ((5/8:ℝ) - y)^2 +
      (18890752/675:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (1/2:ℝ))^3 * ((5/8:ℝ) - y)^1 +
      (1527808/405:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (1/2:ℝ))^4 * ((5/8:ℝ) - y)^0 +
      (244025344/6075:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (1/2:ℝ))^0 * ((5/8:ℝ) - y)^4 +
      (683515904/6075:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (1/2:ℝ))^1 * ((5/8:ℝ) - y)^3 +
      (44105728/405:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (1/2:ℝ))^2 * ((5/8:ℝ) - y)^2 +
      (261091328/6075:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (1/2:ℝ))^3 * ((5/8:ℝ) - y)^1 +
      (38914048/6075:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (1/2:ℝ))^4 * ((5/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_3P; ring

lemma box46 {x y : ℝ} (a : (5/8:ℝ) ≤ x) (b : x ≤ (3/4:ℝ)) (c : (5/8:ℝ) ≤ y) (d : y ≤ (3/4:ℝ)) :
    0 ≤ cell2_3P x y := by
  have h1 : 0 ≤ x - (5/8:ℝ) := by linarith
  have h2 : 0 ≤ (3/4:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (5/8:ℝ) := by linarith
  have h4 : 0 ≤ (3/4:ℝ) - y := by linarith
  have h : 0 ≤ (55072768/6075:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (5/8:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (117604352/2025:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (5/8:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (6350848/45:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (5/8:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (10969088/75:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (5/8:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (4059136/75:ℝ) * (x - (5/8:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (5/8:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (5060608/675:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (5/8:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (22786048/405:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (5/8:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (41578496/225:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (5/8:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (17752064/75:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (5/8:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (1509376/15:ℝ) * (x - (5/8:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (5/8:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (1527808/405:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (5/8:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (4440064/2025:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (5/8:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (9459712/225:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (5/8:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (7389184/75:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (5/8:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (4114432/75:ℝ) * (x - (5/8:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (5/8:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (38914048/6075:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (5/8:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (16740352/2025:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (5/8:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (1073152/225:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (5/8:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (925696/75:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (5/8:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (47104/5:ℝ) * (x - (5/8:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (5/8:ℝ))^4 * ((3/4:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_3P; ring

lemma box47 {x y : ℝ} (a : (3/4:ℝ) ≤ x) (b : x ≤ (7/8:ℝ)) (c : (1/2:ℝ) ≤ y) (d : y ≤ (5/8:ℝ)) :
    0 ≤ cell2_3P x y := by
  have h1 : 0 ≤ x - (3/4:ℝ) := by linarith
  have h2 : 0 ≤ (7/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/2:ℝ) := by linarith
  have h4 : 0 ≤ (5/8:ℝ) - y := by linarith
  have h : 0 ≤ (244025344/6075:ℝ) * (x - (3/4:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (1/2:ℝ))^0 * ((5/8:ℝ) - y)^4 +
      (683515904/6075:ℝ) * (x - (3/4:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (1/2:ℝ))^1 * ((5/8:ℝ) - y)^3 +
      (44105728/405:ℝ) * (x - (3/4:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (1/2:ℝ))^2 * ((5/8:ℝ) - y)^2 +
      (261091328/6075:ℝ) * (x - (3/4:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (1/2:ℝ))^3 * ((5/8:ℝ) - y)^1 +
      (38914048/6075:ℝ) * (x - (3/4:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (1/2:ℝ))^4 * ((5/8:ℝ) - y)^0 +
      (13948928/81:ℝ) * (x - (3/4:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (1/2:ℝ))^0 * ((5/8:ℝ) - y)^4 +
      (344940544/675:ℝ) * (x - (3/4:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (1/2:ℝ))^1 * ((5/8:ℝ) - y)^3 +
      (360445952/675:ℝ) * (x - (3/4:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (1/2:ℝ))^2 * ((5/8:ℝ) - y)^2 +
      (18620416/81:ℝ) * (x - (3/4:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (1/2:ℝ))^3 * ((5/8:ℝ) - y)^1 +
      (7798784/225:ℝ) * (x - (3/4:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (1/2:ℝ))^4 * ((5/8:ℝ) - y)^0 +
      (164079616/675:ℝ) * (x - (3/4:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (1/2:ℝ))^0 * ((5/8:ℝ) - y)^4 +
      (1541398528/2025:ℝ) * (x - (3/4:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (1/2:ℝ))^1 * ((5/8:ℝ) - y)^3 +
      (577998848/675:ℝ) * (x - (3/4:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (1/2:ℝ))^2 * ((5/8:ℝ) - y)^2 +
      (18337792/45:ℝ) * (x - (3/4:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (1/2:ℝ))^3 * ((5/8:ℝ) - y)^1 +
      (140281856/2025:ℝ) * (x - (3/4:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (1/2:ℝ))^4 * ((5/8:ℝ) - y)^0 +
      (136208384/1215:ℝ) * (x - (3/4:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (1/2:ℝ))^0 * ((5/8:ℝ) - y)^4 +
      (445825024/1215:ℝ) * (x - (3/4:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (1/2:ℝ))^1 * ((5/8:ℝ) - y)^3 +
      (886126592/2025:ℝ) * (x - (3/4:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (1/2:ℝ))^2 * ((5/8:ℝ) - y)^2 +
      (1366040576/6075:ℝ) * (x - (3/4:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (1/2:ℝ))^3 * ((5/8:ℝ) - y)^1 +
      (51132416/1215:ℝ) * (x - (3/4:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (1/2:ℝ))^4 * ((5/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_3P; ring

lemma box48 {x y : ℝ} (a : (3/4:ℝ) ≤ x) (b : x ≤ (13/16:ℝ)) (c : (5/8:ℝ) ≤ y) (d : y ≤ (11/16:ℝ)) :
    0 ≤ cell2_3P x y := by
  have h1 : 0 ≤ x - (3/4:ℝ) := by linarith
  have h2 : 0 ≤ (13/16:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (5/8:ℝ) := by linarith
  have h4 : 0 ≤ (11/16:ℝ) - y := by linarith
  have h : 0 ≤ (4980998144/6075:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (5/8:ℝ))^0 * ((11/16:ℝ) - y)^4 +
      (13176143872/6075:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (5/8:ℝ))^1 * ((11/16:ℝ) - y)^3 +
      (881328128/405:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (5/8:ℝ))^2 * ((11/16:ℝ) - y)^2 +
      (7028015104/6075:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (5/8:ℝ))^3 * ((11/16:ℝ) - y)^1 +
      (2002583552/6075:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (5/8:ℝ))^4 * ((11/16:ℝ) - y)^0 +
      (6982598656/2025:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (5/8:ℝ))^0 * ((11/16:ℝ) - y)^4 +
      (414318592/45:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (5/8:ℝ))^1 * ((11/16:ℝ) - y)^3 +
      (1168080896/135:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (5/8:ℝ))^2 * ((11/16:ℝ) - y)^2 +
      (7232749568/2025:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (5/8:ℝ))^3 * ((11/16:ℝ) - y)^1 +
      (457539584/675:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (5/8:ℝ))^4 * ((11/16:ℝ) - y)^0 +
      (1136263168/225:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (5/8:ℝ))^0 * ((11/16:ℝ) - y)^4 +
      (29081206784/2025:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (5/8:ℝ))^1 * ((11/16:ℝ) - y)^3 +
      (9758507008/675:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (5/8:ℝ))^2 * ((11/16:ℝ) - y)^2 +
      (4135387136/675:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (5/8:ℝ))^3 * ((11/16:ℝ) - y)^1 +
      (1984823296/2025:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (5/8:ℝ))^4 * ((11/16:ℝ) - y)^0 +
      (14815821824/6075:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (5/8:ℝ))^0 * ((11/16:ℝ) - y)^4 +
      (44900810752/6075:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (5/8:ℝ))^1 * ((11/16:ℝ) - y)^3 +
      (16367976448/2025:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (5/8:ℝ))^2 * ((11/16:ℝ) - y)^2 +
      (22962307072/6075:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (5/8:ℝ))^3 * ((11/16:ℝ) - y)^1 +
      (3942711296/6075:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (5/8:ℝ))^4 * ((11/16:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_3P; ring

lemma box49 {x y : ℝ} (a : (3/4:ℝ) ≤ x) (b : x ≤ (13/16:ℝ)) (c : (11/16:ℝ) ≤ y) (d : y ≤ (3/4:ℝ)) :
    0 ≤ cell2_3P x y := by
  have h1 : 0 ≤ x - (3/4:ℝ) := by linarith
  have h2 : 0 ≤ (13/16:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (11/16:ℝ) := by linarith
  have h4 : 0 ≤ (3/4:ℝ) - y := by linarith
  have h : 0 ≤ (2002583552/6075:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (11/16:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (2997551104/2025:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (11/16:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (707919872/225:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (11/16:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (240123904/75:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (11/16:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (6029312/5:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (11/16:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (457539584/675:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (11/16:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (3748200448/2025:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (11/16:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (157057024/45:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (11/16:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (317456384/75:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (11/16:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (143654912/75:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (11/16:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (1984823296/2025:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (11/16:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (694484992/405:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (11/16:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (54984704/45:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (11/16:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (98566144/75:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (11/16:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (61997056/75:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (11/16:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (3942711296/6075:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (11/16:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (2859794432/2025:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (11/16:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (220561408/225:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (11/16:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (8781824/25:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (11/16:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (10059776/75:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (11/16:ℝ))^4 * ((3/4:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_3P; ring

lemma box50 {x y : ℝ} (a : (13/16:ℝ) ≤ x) (b : x ≤ (7/8:ℝ)) (c : (5/8:ℝ) ≤ y) (d : y ≤ (11/16:ℝ)) :
    0 ≤ cell2_3P x y := by
  have h1 : 0 ≤ x - (13/16:ℝ) := by linarith
  have h2 : 0 ≤ (7/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (5/8:ℝ) := by linarith
  have h4 : 0 ≤ (11/16:ℝ) - y := by linarith
  have h : 0 ≤ (14815821824/6075:ℝ) * (x - (13/16:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (5/8:ℝ))^0 * ((11/16:ℝ) - y)^4 +
      (44900810752/6075:ℝ) * (x - (13/16:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (5/8:ℝ))^1 * ((11/16:ℝ) - y)^3 +
      (16367976448/2025:ℝ) * (x - (13/16:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (5/8:ℝ))^2 * ((11/16:ℝ) - y)^2 +
      (22962307072/6075:ℝ) * (x - (13/16:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (5/8:ℝ))^3 * ((11/16:ℝ) - y)^1 +
      (3942711296/6075:ℝ) * (x - (13/16:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (5/8:ℝ))^4 * ((11/16:ℝ) - y)^0 +
      (19405275136/2025:ℝ) * (x - (13/16:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (5/8:ℝ))^0 * ((11/16:ℝ) - y)^4 +
      (4048027648/135:ℝ) * (x - (13/16:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (5/8:ℝ))^1 * ((11/16:ℝ) - y)^3 +
      (22977445888/675:ℝ) * (x - (13/16:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (5/8:ℝ))^2 * ((11/16:ℝ) - y)^2 +
      (33518452736/2025:ℝ) * (x - (13/16:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (5/8:ℝ))^3 * ((11/16:ℝ) - y)^1 +
      (655622144/225:ℝ) * (x - (13/16:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (5/8:ℝ))^4 * ((11/16:ℝ) - y)^0 +
      (8446803968/675:ℝ) * (x - (13/16:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (5/8:ℝ))^0 * ((11/16:ℝ) - y)^4 +
      (81922752512/2025:ℝ) * (x - (13/16:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (5/8:ℝ))^1 * ((11/16:ℝ) - y)^3 +
      (6455656448/135:ℝ) * (x - (13/16:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (5/8:ℝ))^2 * ((11/16:ℝ) - y)^2 +
      (5495259136/225:ℝ) * (x - (13/16:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (5/8:ℝ))^3 * ((11/16:ℝ) - y)^1 +
      (9204170752/2025:ℝ) * (x - (13/16:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (5/8:ℝ))^4 * ((11/16:ℝ) - y)^0 +
      (6544949248/1215:ℝ) * (x - (13/16:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (5/8:ℝ))^0 * ((11/16:ℝ) - y)^4 +
      (108921880576/6075:ℝ) * (x - (13/16:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (5/8:ℝ))^1 * ((11/16:ℝ) - y)^3 +
      (44477513728/2025:ℝ) * (x - (13/16:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (5/8:ℝ))^2 * ((11/16:ℝ) - y)^2 +
      (71193001984/6075:ℝ) * (x - (13/16:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (5/8:ℝ))^3 * ((11/16:ℝ) - y)^1 +
      (13956939776/6075:ℝ) * (x - (13/16:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (5/8:ℝ))^4 * ((11/16:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_3P; ring

lemma box51 {x y : ℝ} (a : (13/16:ℝ) ≤ x) (b : x ≤ (27/32:ℝ)) (c : (11/16:ℝ) ≤ y) (d : y ≤ (3/4:ℝ)) :
    0 ≤ cell2_3P x y := by
  have h1 : 0 ≤ x - (13/16:ℝ) := by linarith
  have h2 : 0 ≤ (27/32:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (11/16:ℝ) := by linarith
  have h4 : 0 ≤ (3/4:ℝ) - y := by linarith
  have h : 0 ≤ (31541690368/6075:ℝ) * (x - (13/16:ℝ))^0 * ((27/32:ℝ) - x)^3 * (y - (11/16:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (22878355456/2025:ℝ) * (x - (13/16:ℝ))^0 * ((27/32:ℝ) - x)^3 * (y - (11/16:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (1764491264/225:ℝ) * (x - (13/16:ℝ))^0 * ((27/32:ℝ) - x)^3 * (y - (11/16:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (70254592/25:ℝ) * (x - (13/16:ℝ))^0 * ((27/32:ℝ) - x)^3 * (y - (11/16:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (80478208/75:ℝ) * (x - (13/16:ℝ))^0 * ((27/32:ℝ) - x)^3 * (y - (11/16:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (39373242368/2025:ℝ) * (x - (13/16:ℝ))^1 * ((27/32:ℝ) - x)^2 * (y - (11/16:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (89062899712/2025:ℝ) * (x - (13/16:ℝ))^1 * ((27/32:ℝ) - x)^2 * (y - (11/16:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (6840516608/225:ℝ) * (x - (13/16:ℝ))^1 * ((27/32:ℝ) - x)^2 * (y - (11/16:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (554172416/75:ℝ) * (x - (13/16:ℝ))^1 * ((27/32:ℝ) - x)^2 * (y - (11/16:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (114163712/75:ℝ) * (x - (13/16:ℝ))^1 * ((27/32:ℝ) - x)^2 * (y - (11/16:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (1108803584/45:ℝ) * (x - (13/16:ℝ))^2 * ((27/32:ℝ) - x)^1 * (y - (11/16:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (120256200704/2025:ℝ) * (x - (13/16:ℝ))^2 * ((27/32:ℝ) - x)^1 * (y - (11/16:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (10181804032/225:ℝ) * (x - (13/16:ℝ))^2 * ((27/32:ℝ) - x)^1 * (y - (11/16:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (874774528/75:ℝ) * (x - (13/16:ℝ))^2 * ((27/32:ℝ) - x)^1 * (y - (11/16:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (86573056/75:ℝ) * (x - (13/16:ℝ))^2 * ((27/32:ℝ) - x)^1 * (y - (11/16:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (63213961216/6075:ℝ) * (x - (13/16:ℝ))^3 * ((27/32:ℝ) - x)^0 * (y - (11/16:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (54209675264/2025:ℝ) * (x - (13/16:ℝ))^3 * ((27/32:ℝ) - x)^0 * (y - (11/16:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (5128781824/225:ℝ) * (x - (13/16:ℝ))^3 * ((27/32:ℝ) - x)^0 * (y - (11/16:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (536477696/75:ℝ) * (x - (13/16:ℝ))^3 * ((27/32:ℝ) - x)^0 * (y - (11/16:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (18055168/25:ℝ) * (x - (13/16:ℝ))^3 * ((27/32:ℝ) - x)^0 * (y - (11/16:ℝ))^4 * ((3/4:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_3P; ring

lemma box52 {x y : ℝ} (a : (27/32:ℝ) ≤ x) (b : x ≤ (7/8:ℝ)) (c : (11/16:ℝ) ≤ y) (d : y ≤ (3/4:ℝ)) :
    0 ≤ cell2_3P x y := by
  have h1 : 0 ≤ x - (27/32:ℝ) := by linarith
  have h2 : 0 ≤ (7/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (11/16:ℝ) := by linarith
  have h4 : 0 ≤ (3/4:ℝ) - y := by linarith
  have h : 0 ≤ (63213961216/6075:ℝ) * (x - (27/32:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (11/16:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (54209675264/2025:ℝ) * (x - (27/32:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (11/16:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (5128781824/225:ℝ) * (x - (27/32:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (11/16:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (536477696/75:ℝ) * (x - (27/32:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (11/16:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (18055168/25:ℝ) * (x - (27/32:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (11/16:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (76531761152/2025:ℝ) * (x - (27/32:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (11/16:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (41000370176/405:ℝ) * (x - (27/32:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (11/16:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (20590886912/225:ℝ) * (x - (27/32:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (11/16:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (2344091648/75:ℝ) * (x - (27/32:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (11/16:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (238419968/75:ℝ) * (x - (27/32:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (11/16:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (30881480704/675:ℝ) * (x - (27/32:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (11/16:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (258554200064/2025:ℝ) * (x - (27/32:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (11/16:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (27658682368/225:ℝ) * (x - (27/32:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (11/16:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (3492806656/75:ℝ) * (x - (27/32:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (11/16:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (417857536/75:ℝ) * (x - (27/32:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (11/16:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (111655518208/6075:ℝ) * (x - (27/32:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (11/16:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (11988893696/225:ℝ) * (x - (27/32:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (11/16:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (4073193472/75:ℝ) * (x - (27/32:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (11/16:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (1690304512/75:ℝ) * (x - (27/32:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (11/16:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (234881024/75:ℝ) * (x - (27/32:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (11/16:ℝ))^4 * ((3/4:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_3P; ring

lemma box53 {x y : ℝ} (a : (7/8:ℝ) ≤ x) (b : x ≤ (1:ℝ)) (c : (1/2:ℝ) ≤ y) (d : y ≤ (3/4:ℝ)) :
    0 ≤ cell2_3P x y := by
  have h1 : 0 ≤ x - (7/8:ℝ) := by linarith
  have h2 : 0 ≤ (1:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (1/2:ℝ) := by linarith
  have h4 : 0 ≤ (3/4:ℝ) - y := by linarith
  have h : 0 ≤ (8513024/1215:ℝ) * (x - (7/8:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (1/2:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (802816/45:ℝ) * (x - (7/8:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (1/2:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (1037824/75:ℝ) * (x - (7/8:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (1/2:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (48128/15:ℝ) * (x - (7/8:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (1/2:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (14336/75:ℝ) * (x - (7/8:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (1/2:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (54365312/2025:ℝ) * (x - (7/8:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (1/2:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (147145216/2025:ℝ) * (x - (7/8:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (1/2:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (14229248/225:ℝ) * (x - (7/8:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (1/2:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (1422848/75:ℝ) * (x - (7/8:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (1/2:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (113024/75:ℝ) * (x - (7/8:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (1/2:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (22998656/675:ℝ) * (x - (7/8:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (1/2:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (197232128/2025:ℝ) * (x - (7/8:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (1/2:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (21005056/225:ℝ) * (x - (7/8:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (1/2:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (2543104/75:ℝ) * (x - (7/8:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (1/2:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (287872/75:ℝ) * (x - (7/8:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (1/2:ℝ))^4 * ((3/4:ℝ) - y)^0 +
      (17372288/1215:ℝ) * (x - (7/8:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (1/2:ℝ))^0 * ((3/4:ℝ) - y)^4 +
      (86752768/2025:ℝ) * (x - (7/8:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (1/2:ℝ))^1 * ((3/4:ℝ) - y)^3 +
      (9979136/225:ℝ) * (x - (7/8:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (1/2:ℝ))^2 * ((3/4:ℝ) - y)^2 +
      (460288/25:ℝ) * (x - (7/8:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (1/2:ℝ))^3 * ((3/4:ℝ) - y)^1 +
      (194176/75:ℝ) * (x - (7/8:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (1/2:ℝ))^4 * ((3/4:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_3P; ring

lemma box54 {x y : ℝ} (a : (1/2:ℝ) ≤ x) (b : x ≤ (3/4:ℝ)) (c : (3/4:ℝ) ≤ y) (d : y ≤ (1:ℝ)) :
    0 ≤ cell2_4P x y := by
  have h1 : 0 ≤ x - (1/2:ℝ) := by linarith
  have h2 : 0 ≤ (3/4:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/4:ℝ) := by linarith
  have h4 : 0 ≤ (1:ℝ) - y := by linarith
  have h : 0 ≤ (19156/75:ℝ) * (x - (1/2:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (3/4:ℝ))^0 * ((1:ℝ) - y)^3 +
      (91196/75:ℝ) * (x - (1/2:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (3/4:ℝ))^1 * ((1:ℝ) - y)^2 +
      (5596/3:ℝ) * (x - (1/2:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (3/4:ℝ))^2 * ((1:ℝ) - y)^1 +
      (23452/25:ℝ) * (x - (1/2:ℝ))^0 * ((3/4:ℝ) - x)^3 * (y - (3/4:ℝ))^3 * ((1:ℝ) - y)^0 +
      (30956/75:ℝ) * (x - (1/2:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (3/4:ℝ))^0 * ((1:ℝ) - y)^3 +
      (57196/25:ℝ) * (x - (1/2:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (3/4:ℝ))^1 * ((1:ℝ) - y)^2 +
      (97164/25:ℝ) * (x - (1/2:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (3/4:ℝ))^2 * ((1:ℝ) - y)^1 +
      (158348/75:ℝ) * (x - (1/2:ℝ))^1 * ((3/4:ℝ) - x)^2 * (y - (3/4:ℝ))^3 * ((1:ℝ) - y)^0 +
      (11932/75:ℝ) * (x - (1/2:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (3/4:ℝ))^0 * ((1:ℝ) - y)^3 +
      (30684/25:ℝ) * (x - (1/2:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (3/4:ℝ))^1 * ((1:ℝ) - y)^2 +
      (61916/25:ℝ) * (x - (1/2:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (3/4:ℝ))^2 * ((1:ℝ) - y)^1 +
      (113116/75:ℝ) * (x - (1/2:ℝ))^2 * ((3/4:ℝ) - x)^1 * (y - (3/4:ℝ))^3 * ((1:ℝ) - y)^0 +
      (92/5:ℝ) * (x - (1/2:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (3/4:ℝ))^0 * ((1:ℝ) - y)^3 +
      (15404/75:ℝ) * (x - (1/2:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (3/4:ℝ))^1 * ((1:ℝ) - y)^2 +
      (1516/3:ℝ) * (x - (1/2:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (3/4:ℝ))^2 * ((1:ℝ) - y)^1 +
      (26372/75:ℝ) * (x - (1/2:ℝ))^3 * ((3/4:ℝ) - x)^0 * (y - (3/4:ℝ))^3 * ((1:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_4P; ring

lemma box55 {x y : ℝ} (a : (3/4:ℝ) ≤ x) (b : x ≤ (13/16:ℝ)) (c : (3/4:ℝ) ≤ y) (d : y ≤ (7/8:ℝ)) :
    0 ≤ cell2_4P x y := by
  have h1 : 0 ≤ x - (3/4:ℝ) := by linarith
  have h2 : 0 ≤ (13/16:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/4:ℝ) := by linarith
  have h4 : 0 ≤ (7/8:ℝ) - y := by linarith
  have h : 0 ≤ (47104/5:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (3/4:ℝ))^0 * ((7/8:ℝ) - y)^3 +
      (5003264/75:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (3/4:ℝ))^1 * ((7/8:ℝ) - y)^2 +
      (9324544/75:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (3/4:ℝ))^2 * ((7/8:ℝ) - y)^1 +
      (5187584/75:ℝ) * (x - (3/4:ℝ))^0 * ((13/16:ℝ) - x)^3 * (y - (3/4:ℝ))^3 * ((7/8:ℝ) - y)^0 +
      (1122304/75:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (3/4:ℝ))^0 * ((7/8:ℝ) - y)^3 +
      (3526656/25:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (3/4:ℝ))^1 * ((7/8:ℝ) - y)^2 +
      (7328768/25:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (3/4:ℝ))^2 * ((7/8:ℝ) - y)^1 +
      (13007872/75:ℝ) * (x - (3/4:ℝ))^1 * ((13/16:ℝ) - x)^2 * (y - (3/4:ℝ))^3 * ((7/8:ℝ) - y)^0 +
      (484352/75:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (3/4:ℝ))^0 * ((7/8:ℝ) - y)^3 +
      (2409472/25:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (3/4:ℝ))^1 * ((7/8:ℝ) - y)^2 +
      (5692416/25:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (3/4:ℝ))^2 * ((7/8:ℝ) - y)^1 +
      (10812416/75:ℝ) * (x - (3/4:ℝ))^2 * ((13/16:ℝ) - x)^1 * (y - (3/4:ℝ))^3 * ((7/8:ℝ) - y)^0 +
      (78592/75:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (3/4:ℝ))^0 * ((7/8:ℝ) - y)^3 +
      (1681664/75:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (3/4:ℝ))^1 * ((7/8:ℝ) - y)^2 +
      (889088/15:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (3/4:ℝ))^2 * ((7/8:ℝ) - y)^1 +
      (1000704/25:ℝ) * (x - (3/4:ℝ))^3 * ((13/16:ℝ) - x)^0 * (y - (3/4:ℝ))^3 * ((7/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_4P; ring

lemma box56 {x y : ℝ} (a : (13/16:ℝ) ≤ x) (b : x ≤ (27/32:ℝ)) (c : (3/4:ℝ) ≤ y) (d : y ≤ (13/16:ℝ)) :
    0 ≤ cell2_4P x y := by
  have h1 : 0 ≤ x - (13/16:ℝ) := by linarith
  have h2 : 0 ≤ (27/32:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/4:ℝ) := by linarith
  have h4 : 0 ≤ (13/16:ℝ) - y := by linarith
  have h : 0 ≤ (5029888/75:ℝ) * (x - (13/16:ℝ))^0 * ((27/32:ℝ) - x)^3 * (y - (3/4:ℝ))^0 * ((13/16:ℝ) - y)^3 +
      (12271616/15:ℝ) * (x - (13/16:ℝ))^0 * ((27/32:ℝ) - x)^3 * (y - (3/4:ℝ))^1 * ((13/16:ℝ) - y)^2 +
      (128712704/75:ℝ) * (x - (13/16:ℝ))^0 * ((27/32:ℝ) - x)^3 * (y - (3/4:ℝ))^2 * ((13/16:ℝ) - y)^1 +
      (73662464/75:ℝ) * (x - (13/16:ℝ))^0 * ((27/32:ℝ) - x)^3 * (y - (3/4:ℝ))^3 * ((13/16:ℝ) - y)^0 +
      (7135232/75:ℝ) * (x - (13/16:ℝ))^1 * ((27/32:ℝ) - x)^2 * (y - (3/4:ℝ))^0 * ((13/16:ℝ) - y)^3 +
      (45735936/25:ℝ) * (x - (13/16:ℝ))^1 * ((27/32:ℝ) - x)^2 * (y - (3/4:ℝ))^1 * ((13/16:ℝ) - y)^2 +
      (21020672/5:ℝ) * (x - (13/16:ℝ))^1 * ((27/32:ℝ) - x)^2 * (y - (3/4:ℝ))^2 * ((13/16:ℝ) - y)^1 +
      (37814272/15:ℝ) * (x - (13/16:ℝ))^1 * ((27/32:ℝ) - x)^2 * (y - (3/4:ℝ))^3 * ((13/16:ℝ) - y)^0 +
      (5410816/75:ℝ) * (x - (13/16:ℝ))^2 * ((27/32:ℝ) - x)^1 * (y - (3/4:ℝ))^0 * ((13/16:ℝ) - y)^3 +
      (36343808/25:ℝ) * (x - (13/16:ℝ))^2 * ((27/32:ℝ) - x)^1 * (y - (3/4:ℝ))^1 * ((13/16:ℝ) - y)^2 +
      (87724032/25:ℝ) * (x - (13/16:ℝ))^2 * ((27/32:ℝ) - x)^1 * (y - (3/4:ℝ))^2 * ((13/16:ℝ) - y)^1 +
      (163385344/75:ℝ) * (x - (13/16:ℝ))^2 * ((27/32:ℝ) - x)^1 * (y - (3/4:ℝ))^3 * ((13/16:ℝ) - y)^0 +
      (1128448/25:ℝ) * (x - (13/16:ℝ))^3 * ((27/32:ℝ) - x)^0 * (y - (3/4:ℝ))^0 * ((13/16:ℝ) - y)^3 +
      (33421312/75:ℝ) * (x - (13/16:ℝ))^3 * ((27/32:ℝ) - x)^0 * (y - (3/4:ℝ))^1 * ((13/16:ℝ) - y)^2 +
      (76814336/75:ℝ) * (x - (13/16:ℝ))^3 * ((27/32:ℝ) - x)^0 * (y - (3/4:ℝ))^2 * ((13/16:ℝ) - y)^1 +
      (9611264/15:ℝ) * (x - (13/16:ℝ))^3 * ((27/32:ℝ) - x)^0 * (y - (3/4:ℝ))^3 * ((13/16:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_4P; ring

lemma box57 {x y : ℝ} (a : (27/32:ℝ) ≤ x) (b : x ≤ (7/8:ℝ)) (c : (3/4:ℝ) ≤ y) (d : y ≤ (13/16:ℝ)) :
    0 ≤ cell2_4P x y := by
  have h1 : 0 ≤ x - (27/32:ℝ) := by linarith
  have h2 : 0 ≤ (7/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/4:ℝ) := by linarith
  have h4 : 0 ≤ (13/16:ℝ) - y := by linarith
  have h : 0 ≤ (1128448/25:ℝ) * (x - (27/32:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (3/4:ℝ))^0 * ((13/16:ℝ) - y)^3 +
      (33421312/75:ℝ) * (x - (27/32:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (3/4:ℝ))^1 * ((13/16:ℝ) - y)^2 +
      (76814336/75:ℝ) * (x - (27/32:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (3/4:ℝ))^2 * ((13/16:ℝ) - y)^1 +
      (9611264/15:ℝ) * (x - (27/32:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (3/4:ℝ))^3 * ((13/16:ℝ) - y)^0 +
      (14901248/75:ℝ) * (x - (27/32:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (3/4:ℝ))^0 * ((13/16:ℝ) - y)^3 +
      (30498816/25:ℝ) * (x - (27/32:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (3/4:ℝ))^1 * ((13/16:ℝ) - y)^2 +
      (13180928/5:ℝ) * (x - (27/32:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (3/4:ℝ))^2 * ((13/16:ℝ) - y)^1 +
      (124952576/75:ℝ) * (x - (27/32:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (3/4:ℝ))^3 * ((13/16:ℝ) - y)^0 +
      (26116096/75:ℝ) * (x - (27/32:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (3/4:ℝ))^0 * ((13/16:ℝ) - y)^3 +
      (34045952/25:ℝ) * (x - (27/32:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (3/4:ℝ))^1 * ((13/16:ℝ) - y)^2 +
      (61464576/25:ℝ) * (x - (27/32:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (3/4:ℝ))^2 * ((13/16:ℝ) - y)^1 +
      (112205824/75:ℝ) * (x - (27/32:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (3/4:ℝ))^3 * ((13/16:ℝ) - y)^0 +
      (14680064/75:ℝ) * (x - (27/32:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (3/4:ℝ))^0 * ((13/16:ℝ) - y)^3 +
      (44302336/75:ℝ) * (x - (27/32:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (3/4:ℝ))^1 * ((13/16:ℝ) - y)^2 +
      (12746752/15:ℝ) * (x - (27/32:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (3/4:ℝ))^2 * ((13/16:ℝ) - y)^1 +
      (2359296/5:ℝ) * (x - (27/32:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (3/4:ℝ))^3 * ((13/16:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_4P; ring

lemma box58 {x y : ℝ} (a : (13/16:ℝ) ≤ x) (b : x ≤ (7/8:ℝ)) (c : (13/16:ℝ) ≤ y) (d : y ≤ (7/8:ℝ)) :
    0 ≤ cell2_4P x y := by
  have h1 : 0 ≤ x - (13/16:ℝ) := by linarith
  have h2 : 0 ≤ (7/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (13/16:ℝ) := by linarith
  have h4 : 0 ≤ (7/8:ℝ) - y := by linarith
  have h : 0 ≤ (9207808/75:ℝ) * (x - (13/16:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (13/16:ℝ))^0 * ((7/8:ℝ) - y)^3 +
      (7831552/15:ℝ) * (x - (13/16:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (13/16:ℝ))^1 * ((7/8:ℝ) - y)^2 +
      (53807104/75:ℝ) * (x - (13/16:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (13/16:ℝ))^2 * ((7/8:ℝ) - y)^1 +
      (8005632/25:ℝ) * (x - (13/16:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (13/16:ℝ))^3 * ((7/8:ℝ) - y)^0 +
      (19644416/75:ℝ) * (x - (13/16:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (13/16:ℝ))^0 * ((7/8:ℝ) - y)^3 +
      (5820416/5:ℝ) * (x - (13/16:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (13/16:ℝ))^1 * ((7/8:ℝ) - y)^2 +
      (8318976/5:ℝ) * (x - (13/16:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (13/16:ℝ))^2 * ((7/8:ℝ) - y)^1 +
      (57602048/75:ℝ) * (x - (13/16:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (13/16:ℝ))^3 * ((7/8:ℝ) - y)^0 +
      (14780416/75:ℝ) * (x - (13/16:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (13/16:ℝ))^0 * ((7/8:ℝ) - y)^3 +
      (22161408/25:ℝ) * (x - (13/16:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (13/16:ℝ))^1 * ((7/8:ℝ) - y)^2 +
      (32497664/25:ℝ) * (x - (13/16:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (13/16:ℝ))^2 * ((7/8:ℝ) - y)^1 +
      (46268416/75:ℝ) * (x - (13/16:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (13/16:ℝ))^3 * ((7/8:ℝ) - y)^0 +
      (294912/5:ℝ) * (x - (13/16:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (13/16:ℝ))^0 * ((7/8:ℝ) - y)^3 +
      (3715072/15:ℝ) * (x - (13/16:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (13/16:ℝ))^1 * ((7/8:ℝ) - y)^2 +
      (26755072/75:ℝ) * (x - (13/16:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (13/16:ℝ))^2 * ((7/8:ℝ) - y)^1 +
      (12763136/75:ℝ) * (x - (13/16:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (13/16:ℝ))^3 * ((7/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_4P; ring

lemma box59 {x y : ℝ} (a : (3/4:ℝ) ≤ x) (b : x ≤ (7/8:ℝ)) (c : (7/8:ℝ) ≤ y) (d : y ≤ (1:ℝ)) :
    0 ≤ cell2_4P x y := by
  have h1 : 0 ≤ x - (3/4:ℝ) := by linarith
  have h2 : 0 ≤ (7/8:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (7/8:ℝ) := by linarith
  have h4 : 0 ≤ (1:ℝ) - y := by linarith
  have h : 0 ≤ (648448/75:ℝ) * (x - (3/4:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (7/8:ℝ))^0 * ((1:ℝ) - y)^3 +
      (545024/15:ℝ) * (x - (3/4:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (7/8:ℝ))^1 * ((1:ℝ) - y)^2 +
      (3744512/75:ℝ) * (x - (3/4:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (7/8:ℝ))^2 * ((1:ℝ) - y)^1 +
      (1687808/75:ℝ) * (x - (3/4:ℝ))^0 * ((7/8:ℝ) - x)^3 * (y - (7/8:ℝ))^3 * ((1:ℝ) - y)^0 +
      (1306624/75:ℝ) * (x - (3/4:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (7/8:ℝ))^0 * ((1:ℝ) - y)^3 +
      (1946624/25:ℝ) * (x - (3/4:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (7/8:ℝ))^1 * ((1:ℝ) - y)^2 +
      (2816256/25:ℝ) * (x - (3/4:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (7/8:ℝ))^2 * ((1:ℝ) - y)^1 +
      (3975424/75:ℝ) * (x - (3/4:ℝ))^1 * ((7/8:ℝ) - x)^2 * (y - (7/8:ℝ))^3 * ((1:ℝ) - y)^0 +
      (847616/75:ℝ) * (x - (3/4:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (7/8:ℝ))^0 * ((1:ℝ) - y)^3 +
      (269568/5:ℝ) * (x - (3/4:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (7/8:ℝ))^1 * ((1:ℝ) - y)^2 +
      (2067712/25:ℝ) * (x - (3/4:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (7/8:ℝ))^2 * ((1:ℝ) - y)^1 +
      (3067136/75:ℝ) * (x - (3/4:ℝ))^2 * ((7/8:ℝ) - x)^1 * (y - (7/8:ℝ))^3 * ((1:ℝ) - y)^0 +
      (199424/75:ℝ) * (x - (3/4:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (7/8:ℝ))^0 * ((1:ℝ) - y)^3 +
      (191744/15:ℝ) * (x - (3/4:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (7/8:ℝ))^1 * ((1:ℝ) - y)^2 +
      (1528832/75:ℝ) * (x - (3/4:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (7/8:ℝ))^2 * ((1:ℝ) - y)^1 +
      (263168/25:ℝ) * (x - (3/4:ℝ))^3 * ((7/8:ℝ) - x)^0 * (y - (7/8:ℝ))^3 * ((1:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_4P; ring

lemma box60 {x y : ℝ} (a : (7/8:ℝ) ≤ x) (b : x ≤ (1:ℝ)) (c : (3/4:ℝ) ≤ y) (d : y ≤ (7/8:ℝ)) :
    0 ≤ cell2_4P x y := by
  have h1 : 0 ≤ x - (7/8:ℝ) := by linarith
  have h2 : 0 ≤ (1:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (3/4:ℝ) := by linarith
  have h4 : 0 ≤ (7/8:ℝ) - y := by linarith
  have h : 0 ≤ (28672/75:ℝ) * (x - (7/8:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (3/4:ℝ))^0 * ((7/8:ℝ) - y)^3 +
      (17408/15:ℝ) * (x - (7/8:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (3/4:ℝ))^1 * ((7/8:ℝ) - y)^2 +
      (237824/75:ℝ) * (x - (7/8:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (3/4:ℝ))^2 * ((7/8:ℝ) - y)^1 +
      (199424/75:ℝ) * (x - (7/8:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (3/4:ℝ))^3 * ((7/8:ℝ) - y)^0 +
      (226048/75:ℝ) * (x - (7/8:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (3/4:ℝ))^0 * ((7/8:ℝ) - y)^3 +
      (107264/25:ℝ) * (x - (7/8:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (3/4:ℝ))^1 * ((7/8:ℝ) - y)^2 +
      (128256/25:ℝ) * (x - (7/8:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (3/4:ℝ))^2 * ((7/8:ℝ) - y)^1 +
      (348928/75:ℝ) * (x - (7/8:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (3/4:ℝ))^3 * ((7/8:ℝ) - y)^0 +
      (575744/75:ℝ) * (x - (7/8:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (3/4:ℝ))^0 * ((7/8:ℝ) - y)^3 +
      (337152/25:ℝ) * (x - (7/8:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (3/4:ℝ))^1 * ((7/8:ℝ) - y)^2 +
      (228352/25:ℝ) * (x - (7/8:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (3/4:ℝ))^2 * ((7/8:ℝ) - y)^1 +
      (309248/75:ℝ) * (x - (7/8:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (3/4:ℝ))^3 * ((7/8:ℝ) - y)^0 +
      (388352/75:ℝ) * (x - (7/8:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (3/4:ℝ))^0 * ((7/8:ℝ) - y)^3 +
      (806656/75:ℝ) * (x - (7/8:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (3/4:ℝ))^1 * ((7/8:ℝ) - y)^2 +
      (568064/75:ℝ) * (x - (7/8:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (3/4:ℝ))^2 * ((7/8:ℝ) - y)^1 +
      (56576/25:ℝ) * (x - (7/8:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (3/4:ℝ))^3 * ((7/8:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_4P; ring

lemma box61 {x y : ℝ} (a : (7/8:ℝ) ≤ x) (b : x ≤ (1:ℝ)) (c : (7/8:ℝ) ≤ y) (d : y ≤ (1:ℝ)) :
    0 ≤ cell2_4P x y := by
  have h1 : 0 ≤ x - (7/8:ℝ) := by linarith
  have h2 : 0 ≤ (1:ℝ) - x := by linarith
  have h3 : 0 ≤ y - (7/8:ℝ) := by linarith
  have h4 : 0 ≤ (1:ℝ) - y := by linarith
  have h : 0 ≤ (199424/75:ℝ) * (x - (7/8:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (7/8:ℝ))^0 * ((1:ℝ) - y)^3 +
      (191744/15:ℝ) * (x - (7/8:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (7/8:ℝ))^1 * ((1:ℝ) - y)^2 +
      (1528832/75:ℝ) * (x - (7/8:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (7/8:ℝ))^2 * ((1:ℝ) - y)^1 +
      (263168/25:ℝ) * (x - (7/8:ℝ))^0 * ((1:ℝ) - x)^3 * (y - (7/8:ℝ))^3 * ((1:ℝ) - y)^0 +
      (348928/75:ℝ) * (x - (7/8:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (7/8:ℝ))^0 * ((1:ℝ) - y)^3 +
      (22784:ℝ) * (x - (7/8:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (7/8:ℝ))^1 * ((1:ℝ) - y)^2 +
      (989952/25:ℝ) * (x - (7/8:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (7/8:ℝ))^2 * ((1:ℝ) - y)^1 +
      (1669888/75:ℝ) * (x - (7/8:ℝ))^1 * ((1:ℝ) - x)^2 * (y - (7/8:ℝ))^3 * ((1:ℝ) - y)^0 +
      (309248/75:ℝ) * (x - (7/8:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (7/8:ℝ))^0 * ((1:ℝ) - y)^3 +
      (390144/25:ℝ) * (x - (7/8:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (7/8:ℝ))^1 * ((1:ℝ) - y)^2 +
      (660736/25:ℝ) * (x - (7/8:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (7/8:ℝ))^2 * ((1:ℝ) - y)^1 +
      (1180928/75:ℝ) * (x - (7/8:ℝ))^2 * ((1:ℝ) - x)^1 * (y - (7/8:ℝ))^3 * ((1:ℝ) - y)^0 +
      (56576/25:ℝ) * (x - (7/8:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (7/8:ℝ))^0 * ((1:ℝ) - y)^3 +
      (450304/75:ℝ) * (x - (7/8:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (7/8:ℝ))^1 * ((1:ℝ) - y)^2 +
      (571136/75:ℝ) * (x - (7/8:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (7/8:ℝ))^2 * ((1:ℝ) - y)^1 +
      (310528/75:ℝ) * (x - (7/8:ℝ))^3 * ((1:ℝ) - x)^0 * (y - (7/8:ℝ))^3 * ((1:ℝ) - y)^0 := by positivity
  refine le_of_le_of_eq h ?_
  unfold cell2_4P; ring

lemma nearR_nonneg {x r : ℝ} (a : (0:ℝ) ≤ x) (b : x ≤ (1/6:ℝ)) (c : (0:ℝ) ≤ r) (d : r ≤ (3/2:ℝ)) :
    0 ≤ nearR x r := by
  rcases le_total x (1/12:ℝ) with m0 | m0
  · rcases le_total r (3/4:ℝ) with m1 | m1
    · exact box1 a m0 c m1
    · rcases le_total x (1/24:ℝ) with m2 | m2
      · rcases le_total r (9/8:ℝ) with m3 | m3
        · exact box2 a m2 m1 m3
        · exact box3 a m2 m3 d
      · rcases le_total r (9/8:ℝ) with m3 | m3
        · exact box4 m2 m0 m1 m3
        · exact box5 m2 m0 m3 d
  · rcases le_total r (3/4:ℝ) with m1 | m1
    · exact box6 m0 b c m1
    · rcases le_total x (1/8:ℝ) with m2 | m2
      · rcases le_total r (9/8:ℝ) with m3 | m3
        · exact box7 m0 m2 m1 m3
        · exact box8 m0 m2 m3 d
      · rcases le_total r (9/8:ℝ) with m3 | m3
        · exact box9 m2 b m1 m3
        · exact box10 m2 b m3 d

lemma near_eq {x y : ℝ} (hx1 : (0:ℝ) ≤ x) (hx2 : x ≤ (1/6:ℝ)) (hy1 : (0:ℝ) ≤ y) (hy2 : y ≤ (1/4:ℝ)) :
    Sform (3/25) (1/10) x y = nearS x y := by
  have ex0 : cl (0:ℝ) (1/4:ℝ) x = x := cl_mid (by linarith) (by linarith)
  have ey0 : cl (0:ℝ) (1/4:ℝ) y = y := cl_mid (by linarith) (by linarith)
  have ed0 : cl (0:ℝ) (1/4:ℝ) (2*y/3) = (2*y/3) := cl_mid (by linarith) (by linarith)
  have ex1 : cl (1/4:ℝ) (1/2:ℝ) x = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
  have ey1 : cl (1/4:ℝ) (1/2:ℝ) y = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
  have ed1 : cl (1/4:ℝ) (1/2:ℝ) (2*y/3) = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
  unfold Sform Tk Fk nearS
  rw [ex0, ey0, ed0, ex1, ey1, ed1]
  ring

lemma nearS_eq (x r : ℝ) : nearS x (r * x) = x^2 * nearR x r := by
  unfold nearS nearR; ring

lemma cell0_0 {x y : ℝ} (hx1 : (1/6:ℝ) ≤ x) (hx2 : x ≤ (1/4:ℝ)) (hy1 : (0:ℝ) ≤ y) (hy2 : y ≤ (1/4:ℝ)) :
    0 ≤ Sform (3/25) (1/10) x y := by
  have e : Sform (3/25) (1/10) x y = cell0_0P x y := by
    have ex0 : cl (0:ℝ) (1/4:ℝ) x = x := cl_mid (by linarith) (by linarith)
    have ey0 : cl (0:ℝ) (1/4:ℝ) y = y := cl_mid (by linarith) (by linarith)
    have ed0 : cl (0:ℝ) (1/4:ℝ) (2*y/3) = (2*y/3) := cl_mid (by linarith) (by linarith)
    have ex1 : cl (1/4:ℝ) (1/2:ℝ) x = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
    have ey1 : cl (1/4:ℝ) (1/2:ℝ) y = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
    have ed1 : cl (1/4:ℝ) (1/2:ℝ) (2*y/3) = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
    unfold Sform Tk Fk cell0_0P
    rw [ex0, ey0, ed0, ex1, ey1, ed1]
    ring
  rw [e]
  rcases le_total y (1/8:ℝ) with m0 | m0
  · exact box11 hx1 hx2 hy1 m0
  · rcases le_total y (3/16:ℝ) with m1 | m1
    · rcases le_total x (5/24:ℝ) with m2 | m2
      · exact box12 hx1 m2 m0 m1
      · exact box13 m2 hx2 m0 m1
    · exact box14 hx1 hx2 m1 hy2

lemma cell0_1 {x y : ℝ} (hx1 : (1/6:ℝ) ≤ x) (hx2 : x ≤ (1/4:ℝ)) (hy1 : (1/4:ℝ) ≤ y) (hy2 : y ≤ (3/8:ℝ)) :
    0 ≤ Sform (3/25) (1/10) x y := by
  have e : Sform (3/25) (1/10) x y = cell0_1P x y := by
    have ex0 : cl (0:ℝ) (1/4:ℝ) x = x := cl_mid (by linarith) (by linarith)
    have ey0 : cl (0:ℝ) (1/4:ℝ) y = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ed0 : cl (0:ℝ) (1/4:ℝ) (2*y/3) = (2*y/3) := cl_mid (by linarith) (by linarith)
    have ex1 : cl (1/4:ℝ) (1/2:ℝ) x = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
    have ey1 : cl (1/4:ℝ) (1/2:ℝ) y = y := cl_mid (by linarith) (by linarith)
    have ed1 : cl (1/4:ℝ) (1/2:ℝ) (2*y/3) = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
    unfold Sform Tk Fk cell0_1P
    rw [ex0, ey0, ed0, ex1, ey1, ed1]
    ring
  rw [e]
  exact box15 hx1 hx2 hy1 hy2

lemma cell1_0 {x y : ℝ} (hx1 : (1/4:ℝ) ≤ x) (hx2 : x ≤ (1/2:ℝ)) (hy1 : (0:ℝ) ≤ y) (hy2 : y ≤ (1/4:ℝ)) :
    0 ≤ Sform (3/25) (1/10) x y := by
  have e : Sform (3/25) (1/10) x y = cell1_0P x y := by
    have ex0 : cl (0:ℝ) (1/4:ℝ) x = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey0 : cl (0:ℝ) (1/4:ℝ) y = y := cl_mid (by linarith) (by linarith)
    have ed0 : cl (0:ℝ) (1/4:ℝ) (2*y/3) = (2*y/3) := cl_mid (by linarith) (by linarith)
    have ex1 : cl (1/4:ℝ) (1/2:ℝ) x = x := cl_mid (by linarith) (by linarith)
    have ey1 : cl (1/4:ℝ) (1/2:ℝ) y = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
    have ed1 : cl (1/4:ℝ) (1/2:ℝ) (2*y/3) = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
    unfold Sform Tk Fk cell1_0P
    rw [ex0, ey0, ed0, ex1, ey1, ed1]
    ring
  rw [e]
  rcases le_total x (3/8:ℝ) with m0 | m0
  · rcases le_total y (1/8:ℝ) with m1 | m1
    · exact box16 hx1 m0 hy1 m1
    · rcases le_total x (5/16:ℝ) with m2 | m2
      · rcases le_total y (3/16:ℝ) with m3 | m3
        · exact box17 hx1 m2 m1 m3
        · exact box18 hx1 m2 m3 hy2
      · exact box19 m2 m0 m1 hy2
  · exact box20 m0 hx2 hy1 hy2

lemma cell1_1 {x y : ℝ} (hx1 : (1/4:ℝ) ≤ x) (hx2 : x ≤ (1/2:ℝ)) (hy1 : (1/4:ℝ) ≤ y) (hy2 : y ≤ (3/8:ℝ)) :
    0 ≤ Sform (3/25) (1/10) x y := by
  have e : Sform (3/25) (1/10) x y = cell1_1P x y := by
    have ex0 : cl (0:ℝ) (1/4:ℝ) x = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey0 : cl (0:ℝ) (1/4:ℝ) y = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ed0 : cl (0:ℝ) (1/4:ℝ) (2*y/3) = (2*y/3) := cl_mid (by linarith) (by linarith)
    have ex1 : cl (1/4:ℝ) (1/2:ℝ) x = x := cl_mid (by linarith) (by linarith)
    have ey1 : cl (1/4:ℝ) (1/2:ℝ) y = y := cl_mid (by linarith) (by linarith)
    have ed1 : cl (1/4:ℝ) (1/2:ℝ) (2*y/3) = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
    unfold Sform Tk Fk cell1_1P
    rw [ex0, ey0, ed0, ex1, ey1, ed1]
    ring
  rw [e]
  rcases le_total x (3/8:ℝ) with m0 | m0
  · rcases le_total x (5/16:ℝ) with m1 | m1
    · exact box21 hx1 m1 hy1 hy2
    · rcases le_total y (5/16:ℝ) with m2 | m2
      · exact box22 m1 m0 hy1 m2
      · exact box23 m1 m0 m2 hy2
  · rcases le_total x (7/16:ℝ) with m1 | m1
    · rcases le_total y (5/16:ℝ) with m2 | m2
      · exact box24 m0 m1 hy1 m2
      · rcases le_total x (13/32:ℝ) with m3 | m3
        · exact box25 m0 m3 m2 hy2
        · exact box26 m3 m1 m2 hy2
    · exact box27 m1 hx2 hy1 hy2

lemma cell1_2 {x y : ℝ} (hx1 : (1/4:ℝ) ≤ x) (hx2 : x ≤ (1/2:ℝ)) (hy1 : (3/8:ℝ) ≤ y) (hy2 : y ≤ (1/2:ℝ)) :
    0 ≤ Sform (3/25) (1/10) x y := by
  have e : Sform (3/25) (1/10) x y = cell1_2P x y := by
    have ex0 : cl (0:ℝ) (1/4:ℝ) x = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey0 : cl (0:ℝ) (1/4:ℝ) y = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ed0 : cl (0:ℝ) (1/4:ℝ) (2*y/3) = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ex1 : cl (1/4:ℝ) (1/2:ℝ) x = x := cl_mid (by linarith) (by linarith)
    have ey1 : cl (1/4:ℝ) (1/2:ℝ) y = y := cl_mid (by linarith) (by linarith)
    have ed1 : cl (1/4:ℝ) (1/2:ℝ) (2*y/3) = (2*y/3) := cl_mid (by linarith) (by linarith)
    unfold Sform Tk Fk cell1_2P
    rw [ex0, ey0, ed0, ex1, ey1, ed1]
    ring
  rw [e]
  rcases le_total x (3/8:ℝ) with m0 | m0
  · exact box28 hx1 m0 hy1 hy2
  · rcases le_total x (7/16:ℝ) with m1 | m1
    · exact box29 m0 m1 hy1 hy2
    · rcases le_total y (7/16:ℝ) with m2 | m2
      · rcases le_total x (15/32:ℝ) with m3 | m3
        · rcases le_total y (13/32:ℝ) with m4 | m4
          · exact box30 m1 m3 hy1 m4
          · exact box31 m1 m3 m4 m2
        · rcases le_total y (13/32:ℝ) with m4 | m4
          · exact box32 m3 hx2 hy1 m4
          · exact box33 m3 hx2 m4 m2
      · exact box34 m1 hx2 m2 hy2

lemma cell1_3 {x y : ℝ} (hx1 : (1/4:ℝ) ≤ x) (hx2 : x ≤ (1/2:ℝ)) (hy1 : (1/2:ℝ) ≤ y) (hy2 : y ≤ (3/4:ℝ)) :
    0 ≤ Sform (3/25) (1/10) x y := by
  have e : Sform (3/25) (1/10) x y = cell1_3P x y := by
    have ex0 : cl (0:ℝ) (1/4:ℝ) x = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey0 : cl (0:ℝ) (1/4:ℝ) y = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ed0 : cl (0:ℝ) (1/4:ℝ) (2*y/3) = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ex1 : cl (1/4:ℝ) (1/2:ℝ) x = x := cl_mid (by linarith) (by linarith)
    have ey1 : cl (1/4:ℝ) (1/2:ℝ) y = (1/2:ℝ) := cl_hi (by linarith) (by norm_num)
    have ed1 : cl (1/4:ℝ) (1/2:ℝ) (2*y/3) = (2*y/3) := cl_mid (by linarith) (by linarith)
    unfold Sform Tk Fk cell1_3P
    rw [ex0, ey0, ed0, ex1, ey1, ed1]
    ring
  rw [e]
  exact box35 hx1 hx2 hy1 hy2

lemma cell2_0 {x y : ℝ} (hx1 : (1/2:ℝ) ≤ x) (hx2 : x ≤ (1:ℝ)) (hy1 : (0:ℝ) ≤ y) (hy2 : y ≤ (1/4:ℝ)) :
    0 ≤ Sform (3/25) (1/10) x y := by
  have e : Sform (3/25) (1/10) x y = cell2_0P x y := by
    have ex0 : cl (0:ℝ) (1/4:ℝ) x = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey0 : cl (0:ℝ) (1/4:ℝ) y = y := cl_mid (by linarith) (by linarith)
    have ed0 : cl (0:ℝ) (1/4:ℝ) (2*y/3) = (2*y/3) := cl_mid (by linarith) (by linarith)
    have ex1 : cl (1/4:ℝ) (1/2:ℝ) x = (1/2:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey1 : cl (1/4:ℝ) (1/2:ℝ) y = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
    have ed1 : cl (1/4:ℝ) (1/2:ℝ) (2*y/3) = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
    unfold Sform Tk Fk cell2_0P
    rw [ex0, ey0, ed0, ex1, ey1, ed1]
    ring
  rw [e]
  exact box36 hx1 hx2 hy1 hy2

lemma cell2_1 {x y : ℝ} (hx1 : (1/2:ℝ) ≤ x) (hx2 : x ≤ (1:ℝ)) (hy1 : (1/4:ℝ) ≤ y) (hy2 : y ≤ (3/8:ℝ)) :
    0 ≤ Sform (3/25) (1/10) x y := by
  have e : Sform (3/25) (1/10) x y = cell2_1P x y := by
    have ex0 : cl (0:ℝ) (1/4:ℝ) x = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey0 : cl (0:ℝ) (1/4:ℝ) y = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ed0 : cl (0:ℝ) (1/4:ℝ) (2*y/3) = (2*y/3) := cl_mid (by linarith) (by linarith)
    have ex1 : cl (1/4:ℝ) (1/2:ℝ) x = (1/2:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey1 : cl (1/4:ℝ) (1/2:ℝ) y = y := cl_mid (by linarith) (by linarith)
    have ed1 : cl (1/4:ℝ) (1/2:ℝ) (2*y/3) = (1/4:ℝ) := cl_lo (by linarith) (by norm_num)
    unfold Sform Tk Fk cell2_1P
    rw [ex0, ey0, ed0, ex1, ey1, ed1]
    ring
  rw [e]
  exact box37 hx1 hx2 hy1 hy2

lemma cell2_2 {x y : ℝ} (hx1 : (1/2:ℝ) ≤ x) (hx2 : x ≤ (1:ℝ)) (hy1 : (3/8:ℝ) ≤ y) (hy2 : y ≤ (1/2:ℝ)) :
    0 ≤ Sform (3/25) (1/10) x y := by
  have e : Sform (3/25) (1/10) x y = cell2_2P x y := by
    have ex0 : cl (0:ℝ) (1/4:ℝ) x = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey0 : cl (0:ℝ) (1/4:ℝ) y = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ed0 : cl (0:ℝ) (1/4:ℝ) (2*y/3) = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ex1 : cl (1/4:ℝ) (1/2:ℝ) x = (1/2:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey1 : cl (1/4:ℝ) (1/2:ℝ) y = y := cl_mid (by linarith) (by linarith)
    have ed1 : cl (1/4:ℝ) (1/2:ℝ) (2*y/3) = (2*y/3) := cl_mid (by linarith) (by linarith)
    unfold Sform Tk Fk cell2_2P
    rw [ex0, ey0, ed0, ex1, ey1, ed1]
    ring
  rw [e]
  rcases le_total x (3/4:ℝ) with m0 | m0
  · rcases le_total x (5/8:ℝ) with m1 | m1
    · rcases le_total x (9/16:ℝ) with m2 | m2
      · rcases le_total y (7/16:ℝ) with m3 | m3
        · exact box38 hx1 m2 hy1 m3
        · exact box39 hx1 m2 m3 hy2
      · exact box40 m2 m1 hy1 hy2
    · exact box41 m1 m0 hy1 hy2
  · exact box42 m0 hx2 hy1 hy2

lemma cell2_3 {x y : ℝ} (hx1 : (1/2:ℝ) ≤ x) (hx2 : x ≤ (1:ℝ)) (hy1 : (1/2:ℝ) ≤ y) (hy2 : y ≤ (3/4:ℝ)) :
    0 ≤ Sform (3/25) (1/10) x y := by
  have e : Sform (3/25) (1/10) x y = cell2_3P x y := by
    have ex0 : cl (0:ℝ) (1/4:ℝ) x = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey0 : cl (0:ℝ) (1/4:ℝ) y = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ed0 : cl (0:ℝ) (1/4:ℝ) (2*y/3) = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ex1 : cl (1/4:ℝ) (1/2:ℝ) x = (1/2:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey1 : cl (1/4:ℝ) (1/2:ℝ) y = (1/2:ℝ) := cl_hi (by linarith) (by norm_num)
    have ed1 : cl (1/4:ℝ) (1/2:ℝ) (2*y/3) = (2*y/3) := cl_mid (by linarith) (by linarith)
    unfold Sform Tk Fk cell2_3P
    rw [ex0, ey0, ed0, ex1, ey1, ed1]
    ring
  rw [e]
  rcases le_total x (3/4:ℝ) with m0 | m0
  · rcases le_total x (5/8:ℝ) with m1 | m1
    · rcases le_total y (5/8:ℝ) with m2 | m2
      · exact box43 hx1 m1 hy1 m2
      · exact box44 hx1 m1 m2 hy2
    · rcases le_total y (5/8:ℝ) with m2 | m2
      · exact box45 m1 m0 hy1 m2
      · exact box46 m1 m0 m2 hy2
  · rcases le_total x (7/8:ℝ) with m1 | m1
    · rcases le_total y (5/8:ℝ) with m2 | m2
      · exact box47 m0 m1 hy1 m2
      · rcases le_total x (13/16:ℝ) with m3 | m3
        · rcases le_total y (11/16:ℝ) with m4 | m4
          · exact box48 m0 m3 m2 m4
          · exact box49 m0 m3 m4 hy2
        · rcases le_total y (11/16:ℝ) with m4 | m4
          · exact box50 m3 m1 m2 m4
          · rcases le_total x (27/32:ℝ) with m5 | m5
            · exact box51 m3 m5 m4 hy2
            · exact box52 m5 m1 m4 hy2
    · exact box53 m1 hx2 hy1 hy2

lemma cell2_4 {x y : ℝ} (hx1 : (1/2:ℝ) ≤ x) (hx2 : x ≤ (1:ℝ)) (hy1 : (3/4:ℝ) ≤ y) (hy2 : y ≤ (1:ℝ)) :
    0 ≤ Sform (3/25) (1/10) x y := by
  have e : Sform (3/25) (1/10) x y = cell2_4P x y := by
    have ex0 : cl (0:ℝ) (1/4:ℝ) x = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey0 : cl (0:ℝ) (1/4:ℝ) y = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ed0 : cl (0:ℝ) (1/4:ℝ) (2*y/3) = (1/4:ℝ) := cl_hi (by linarith) (by norm_num)
    have ex1 : cl (1/4:ℝ) (1/2:ℝ) x = (1/2:ℝ) := cl_hi (by linarith) (by norm_num)
    have ey1 : cl (1/4:ℝ) (1/2:ℝ) y = (1/2:ℝ) := cl_hi (by linarith) (by norm_num)
    have ed1 : cl (1/4:ℝ) (1/2:ℝ) (2*y/3) = (1/2:ℝ) := cl_hi (by linarith) (by norm_num)
    unfold Sform Tk Fk cell2_4P
    rw [ex0, ey0, ed0, ex1, ey1, ed1]
    ring
  rw [e]
  rcases le_total x (3/4:ℝ) with m0 | m0
  · exact box54 hx1 m0 hy1 hy2
  · rcases le_total x (7/8:ℝ) with m1 | m1
    · rcases le_total y (7/8:ℝ) with m2 | m2
      · rcases le_total x (13/16:ℝ) with m3 | m3
        · exact box55 m0 m3 hy1 m2
        · rcases le_total y (13/16:ℝ) with m4 | m4
          · rcases le_total x (27/32:ℝ) with m5 | m5
            · exact box56 m3 m5 hy1 m4
            · exact box57 m5 m1 hy1 m4
          · exact box58 m3 m1 m4 m2
      · exact box59 m0 m1 m2 hy2
    · rcases le_total y (7/8:ℝ) with m2 | m2
      · exact box60 m1 hx2 hy1 m2
      · exact box61 m1 hx2 m2 hy2

/-- **The polynomial inequality**: `S(x,y) >= 0` whenever the bid `2y/3` is at most the value `x`. -/
theorem S_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hyx : y ≤ 3/2 * x) :
    0 ≤ Sform (3/25) (1/10) x y := by
  rcases le_total x (1/6) with h0 | h0
  · have y4 : y ≤ 1/4 := by linarith
    rw [near_eq hx0 h0 hy0 y4]
    rcases eq_or_lt_of_le hx0 with z | z
    · have y0 : y = 0 := le_antisymm (by linarith) hy0
      subst y0; rw [← z]; unfold nearS; norm_num
    · have e : y = (y/x) * x := (div_mul_cancel₀ y z.ne').symm
      rw [e, nearS_eq]
      refine mul_nonneg (sq_nonneg x) (nearR_nonneg hx0 h0 (div_nonneg hy0 hx0) ?_)
      rw [div_le_iff₀ z]; exact hyx
  ·
    rcases le_total x (1/4:ℝ) with x1 | x1
    ·
      rcases le_total y (3/8:ℝ) with y2 | y2
      ·
        rcases le_total y (1/4:ℝ) with y1 | y1
        ·
          exact cell0_0 (by linarith) (by linarith) (by linarith) (by linarith)
        ·
          exact cell0_1 (by linarith) (by linarith) (by linarith) (by linarith)
      ·
        rcases le_total y (1/2:ℝ) with y3 | y3
        ·
          exact cell0_1 (by linarith) (by linarith) (by linarith) (by linarith)
        ·
          rcases le_total y (3/4:ℝ) with y4 | y4
          ·
            exfalso; linarith
          ·
            exfalso; linarith
    ·
      rcases le_total x (1/2:ℝ) with x2 | x2
      ·
        rcases le_total y (3/8:ℝ) with y2 | y2
        ·
          rcases le_total y (1/4:ℝ) with y1 | y1
          ·
            exact cell1_0 (by linarith) (by linarith) (by linarith) (by linarith)
          ·
            exact cell1_1 (by linarith) (by linarith) (by linarith) (by linarith)
        ·
          rcases le_total y (1/2:ℝ) with y3 | y3
          ·
            exact cell1_2 (by linarith) (by linarith) (by linarith) (by linarith)
          ·
            rcases le_total y (3/4:ℝ) with y4 | y4
            ·
              exact cell1_3 (by linarith) (by linarith) (by linarith) (by linarith)
            ·
              exact cell1_3 (by linarith) (by linarith) (by linarith) (by linarith)
      ·
        rcases le_total y (3/8:ℝ) with y2 | y2
        ·
          rcases le_total y (1/4:ℝ) with y1 | y1
          ·
            exact cell2_0 (by linarith) (by linarith) (by linarith) (by linarith)
          ·
            exact cell2_1 (by linarith) (by linarith) (by linarith) (by linarith)
        ·
          rcases le_total y (1/2:ℝ) with y3 | y3
          ·
            exact cell2_2 (by linarith) (by linarith) (by linarith) (by linarith)
          ·
            rcases le_total y (3/4:ℝ) with y4 | y4
            ·
              exact cell2_3 (by linarith) (by linarith) (by linarith) (by linarith)
            ·
              exact cell2_4 (by linarith) (by linarith) (by linarith) (by linarith)

end B91



/-! ## The play: a public price, followers bid it if their value reaches it -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace B91
open B73

/-- Value of type `t`: `√t`, so that values have the distribution function `x²` on `[0,1]`. -/
noncomputable def val (t : ℝ) : ℝ := Real.sqrt t

/-- The bid, given the public signal `s` (the price; `s = 2` is the usual round): bid the price if
the value reaches it, otherwise `2/3` of the value. -/
noncomputable def bidf (y : ℝ × (ℝ × Unit)) : ℝ :=
  if max y.1 0 ≤ Real.sqrt y.2.1 then max y.1 0 else 2/3 * Real.sqrt y.2.1

lemma bidf_meas : Measurable bidf := by
  have a : Measurable (fun y : ℝ × (ℝ × Unit) => max y.1 0) := by fun_prop
  have b : Measurable (fun y : ℝ × (ℝ × Unit) => Real.sqrt y.2.1) :=
    Real.continuous_sqrt.measurable.comp (measurable_fst.comp measurable_snd)
  exact Measurable.ite (measurableSet_le a b) a (b.const_mul _)

lemma bidf_nonneg (y) : 0 ≤ bidf y := by
  unfold bidf; split
  · exact le_max_right _ _
  · have := Real.sqrt_nonneg y.2.1; linarith

/-- The play: two bidders, ties among highest bids split equally. -/
noncomputable def play : Play 1 ℝ Unit :=
  mkPlay (fun _ => bidf) (fun _ => bidf_meas) (fun _ => bidf_nonneg)

/-- No private randomness is used. -/
noncomputable def ρ0 : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure ρ0 := by unfold ρ0; infer_instance

/-- Law of the public signal: price uniform on `[0,1/4]` with probability `w1`, uniform on
`[1/4,1/2]` with probability `w2`, usual round (`s = 2`) otherwise. -/
noncomputable def σw (w1 w2 : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - w1 - w2) • Measure.dirac 2
    + ENNReal.ofReal (4 * w1) • volume.restrict (Ioc 0 (1/4))
    + ENNReal.ofReal (4 * w2) • volume.restrict (Ioc (1/4) (1/2))

structure Wts (w1 w2 : ℝ) : Prop where
  h1 : 0 ≤ w1
  h2 : 0 ≤ w2
  h : w1 + w2 ≤ 1

lemma σw_prob {w1 w2 : ℝ} (hw : Wts w1 w2) : IsProbabilityMeasure (σw w1 w2) := by
  have := hw.h1; have := hw.h2; have := hw.h
  constructor
  unfold σw
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
    Measure.restrict_apply_univ, Real.volume_Ioc]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_one]
  congr 1; ring

/-- The signals that occur. -/
def Good (s : ℝ) : Prop := s ∈ Ioc (0:ℝ) (1/2) ∨ s = 2

lemma ae_good (w1 w2 : ℝ) : ∀ᵐ s ∂(σw w1 w2), Good s := by
  unfold σw
  rw [ae_add_measure_iff, ae_add_measure_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq]; exact Or.inr rfl
  · refine Measure.ae_smul_measure ?_ _
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall (fun s hs => ?_))
    exact Or.inl ⟨hs.1, hs.2.trans (by norm_num)⟩
  · refine Measure.ae_smul_measure ?_ _
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall (fun s hs => ?_))
    exact Or.inl ⟨lt_trans (by norm_num) hs.1, hs.2⟩

lemma int_σ {w1 w2 : ℝ} (hw : Wts w1 w2) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ᵐ s ∂(σw w1 w2), ‖f s‖ ≤ C) (b1 : IntervalIntegrable f volume 0 (1/4))
    (b2 : IntervalIntegrable f volume (1/4) (1/2)) :
    ∫ s, f s ∂(σw w1 w2) = (1 - w1 - w2) * f 2 + 4 * w1 * (∫ s in (0:ℝ)..(1/4), f s)
      + 4 * w2 * (∫ s in (1/4:ℝ)..(1/2), f s) := by
  have := hw.h1; have := hw.h2; have := hw.h
  have := σw_prob hw
  have i : Integrable f (σw w1 w2) := Integrable.mono' (integrable_const C)
    hf.aestronglyMeasurable hC
  unfold σw at i ⊢
  have i12 := i.left_of_add_measure
  have i3 := i.right_of_add_measure
  rw [integral_add_measure i12 i3, integral_add_measure i12.left_of_add_measure
    i12.right_of_add_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith), intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num)]
  simp only [smul_eq_mul]

/-! ### One draw of the rival -/

/-- Winning share of a bid `a` against the rival bid `r`, ties split equally. -/
noncomputable def share (a r : ℝ) : ℝ := if r < a then 1 else if r = a then 1/2 else 0

lemma share_mem (a r : ℝ) : 0 ≤ share a r ∧ share a r ≤ 1 := by
  unfold share; split_ifs <;> norm_num

lemma share_meas : Measurable (fun p : ℝ × ℝ => share p.1 p.2) :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst) measurable_const
      measurable_const)

/-- Winning probability of a follower with type `t` at signal `s`. -/
noncomputable def wf (s t : ℝ) : ℝ := if s ≤ Real.sqrt t then (1 + s^2)/2 else t

/-- Probability that the rival bids below `d` at signal `s`. -/
noncomputable def gf (s d : ℝ) : ℝ := if s < d then 1 else (min s (3*d/2))^2

lemma wf_meas (t : ℝ) : Measurable (fun s => wf s t) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const)
    (by fun_prop) measurable_const

lemma gf_meas (d : ℝ) : Measurable (fun s => gf s d) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (by fun_prop)

lemma tau_real {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : τ (Iio a) = ENNReal.ofReal a := by
  unfold τ
  rw [Measure.restrict_apply measurableSet_Iio]
  have : Iio a ∩ Ioo (0:ℝ) 1 = Ioo 0 a := by
    ext x
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, lt_of_lt_of_le h.2 h1⟩⟩
  rw [this, Real.volume_Ioo, sub_zero]

lemma tau_ne (c : ℝ) : ∀ᵐ x ∂τ, x ≠ c := by
  unfold τ; exact ae_restrict_of_ae (Measure.ae_ne volume c)

lemma good_nonneg {s : ℝ} (hs : Good s) : 0 < s := by
  rcases hs with h | h
  · exact h.1
  · rw [h]; norm_num

lemma share_int {s t : ℝ} (hs : Good s) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∫ t', share (bidf (s, (t, ()))) (bidf (s, (t', ()))) ∂τ = wf s t := by
  have s0 := good_nonneg hs
  have ms : max s 0 = s := max_eq_left s0.le
  have st1 : Real.sqrt t < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht.1.le ht.2
  have st0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  unfold wf
  by_cases c : s ≤ Real.sqrt t
  · rw [if_pos c]
    have a : bidf (s, (t, ())) = s := by simp only [bidf, ms, if_pos c]
    have s12 : s ≤ 1/2 := by
      rcases hs with h | h
      · exact h.2
      · rw [h] at c; linarith
    have e : ∀ᵐ t' ∂τ, share (bidf (s, (t, ()))) (bidf (s, (t', ())))
        = (Iio (s^2)).indicator (fun _ => (1/2:ℝ)) t' + 1/2 := by
      filter_upwards [τ_ae_mem] with t' ht'
      rw [a]
      by_cases h : t' < s^2
      · have h' : Real.sqrt t' < s := (Real.sqrt_lt' s0).2 h
        have b : bidf (s, (t', ())) = 2/3 * Real.sqrt t' := by
          simp only [bidf, ms, if_neg (not_le.2 h')]
        have : 2/3 * Real.sqrt t' < s := by
          have := Real.sqrt_nonneg t'; linarith
        rw [indicator_of_mem (show t' ∈ Iio (s^2) from h), b]
        unfold share; rw [if_pos this]; norm_num
      · have h' : s ≤ Real.sqrt t' := (Real.le_sqrt s0.le ht'.1.le).2 (not_lt.1 h)
        have b : bidf (s, (t', ())) = s := by simp only [bidf, ms, if_pos h']
        rw [indicator_of_notMem (show t' ∉ Iio (s^2) from h), b]
        unfold share; rw [if_neg (lt_irrefl _), if_pos rfl]; norm_num
    rw [integral_congr_ae e, integral_add ((integrable_const (1/2:ℝ)).indicator measurableSet_Iio)
      (integrable_const _), integral_indicator_const _ measurableSet_Iio, integral_const,
      probReal_univ, measureReal_def, tau_real (sq_nonneg s) (by nlinarith),
      ENNReal.toReal_ofReal (sq_nonneg s)]
    simp only [smul_eq_mul]; ring
  · rw [if_neg c]
    have c' := not_le.1 c
    have a : bidf (s, (t, ())) = 2/3 * Real.sqrt t := by simp only [bidf, ms, if_neg c]
    have e : ∀ᵐ t' ∂τ, share (bidf (s, (t, ()))) (bidf (s, (t', ())))
        = (Iio t).indicator (fun _ => (1:ℝ)) t' := by
      filter_upwards [τ_ae_mem, tau_ne t] with t' ht' ne
      rw [a]
      by_cases h : s ≤ Real.sqrt t'
      · have b : bidf (s, (t', ())) = s := by simp only [bidf, ms, if_pos h]
        have gt : t < t' := by
          by_contra hc
          have := Real.sqrt_le_sqrt (not_lt.1 hc)
          linarith
        have : 2/3 * Real.sqrt t < s := by linarith
        rw [indicator_of_notMem (show t' ∉ Iio t from not_lt.2 gt.le), b]
        unfold share; rw [if_neg (not_lt.2 this.le), if_neg this.ne']
      · have b : bidf (s, (t', ())) = 2/3 * Real.sqrt t' := by simp only [bidf, ms, if_neg h]
        rw [b]
        rcases lt_or_gt_of_ne ne with l | l
        · have := Real.sqrt_lt_sqrt ht'.1.le l
          rw [indicator_of_mem (show t' ∈ Iio t from l)]
          unfold share; rw [if_pos (by linarith)]
        · have := Real.sqrt_lt_sqrt ht.1.le l
          rw [indicator_of_notMem (show t' ∉ Iio t from not_lt.2 l.le)]
          unfold share; rw [if_neg (by linarith), if_neg (by intro h; linarith)]
    rw [integral_congr_ae e, integral_indicator_const _ measurableSet_Iio, measureReal_def,
      tau_real ht.1.le ht.2.le, ENNReal.toReal_ofReal ht.1.le]
    simp

lemma bid_meas_t (s : ℝ) : Measurable (fun t' : ℝ => bidf (s, (t', ()))) :=
  bidf_meas.comp (by fun_prop : Measurable (fun t' : ℝ => (s, (t', ()))))

lemma below {s d : ℝ} (hs : Good s) (hd0 : 0 ≤ d) (hd : d ≤ 2/3) :
    τ {t' | bidf (s, (t', ())) < d} = ENNReal.ofReal (gf s d) := by
  have s0 := good_nonneg hs
  have ms : max s 0 = s := max_eq_left s0.le
  unfold gf
  by_cases c : s < d
  · rw [if_pos c, ENNReal.ofReal_one]
    have : ∀ᵐ t' ∂τ, t' ∈ {t' | bidf (s, (t', ())) < d} := by
      filter_upwards [τ_ae_mem] with t' ht'
      change bidf (s, (t', ())) < d
      unfold bidf; dsimp only; rw [ms]; split_ifs with h
      · exact c
      · have := not_le.1 h; linarith
    exact (prob_compl_eq_zero_iff (measurableSet_lt (bid_meas_t s) measurable_const)).1 this
  · rw [if_neg c]
    set m := min s (3*d/2) with hm
    have m0 : 0 ≤ m := le_min s0.le (by linarith)
    have m1 : m ≤ 1 := le_trans (min_le_right _ _) (by linarith)
    have e : {t' | bidf (s, (t', ())) < d} =ᵐ[τ] Iio (m^2) := by
      refine eventuallyEq_set.2 ?_
      filter_upwards [τ_ae_mem] with t' ht'
      change bidf (s, (t', ())) < d ↔ t' < m^2
      have t0 := ht'.1.le
      have key : t' < m^2 ↔ Real.sqrt t' < m := by
        constructor
        · intro h
          have := Real.sqrt_lt_sqrt t0 h
          rwa [Real.sqrt_sq m0] at this
        · intro h
          have := pow_lt_pow_left₀ h (Real.sqrt_nonneg t') two_ne_zero
          rwa [Real.sq_sqrt t0] at this
      rw [key, hm, lt_min_iff]
      unfold bidf; dsimp only; rw [ms]; split_ifs with h
      · constructor
        · intro h'; exact absurd h' c
        · intro h'; exact absurd h'.1 (not_lt.2 h)
      · have h' := not_le.1 h
        constructor
        · intro x; exact ⟨h', by linarith⟩
        · intro x; linarith [x.2]
    rw [measure_congr e, tau_real (sq_nonneg m) (pow_le_one₀ m0 m1)]

/-! ### Payoffs of the play at a type, for any weights -/

section Play
variable {w1 w2 : ℝ} (hw : Wts w1 w2)

lemma q_eq (i : Fin 2) (ω : ℝ × (Fin 2 → ℝ × Unit)) :
    play.q i ω = share (bidf (ω.1, ω.2 i)) (bidf (ω.1, ω.2 i.rev)) := by
  change evenTie (fun _ => bidf) i ω = _
  set b : Fin 2 → ℝ := fun j => bidf (ω.1, ω.2 j) with hb
  have key : ∀ b : Fin 2 → ℝ, ∀ i : Fin 2,
      (if i ∈ Finset.univ.filter (fun i => ∀ j, b j ≤ b i)
        then ((Finset.univ.filter (fun i => ∀ j, b j ≤ b i)).card : ℝ)⁻¹ else 0)
      = share (b i) (b i.rev) := by
    intro b i
    have m : ∀ i : Fin 2, i ∈ Finset.univ.filter (fun i => ∀ j, b j ≤ b i) ↔ b i.rev ≤ b i := by
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_two]
      fin_cases i <;> simp
    rcases lt_trichotomy (b 0) (b 1) with h | h | h
    · have e : Finset.univ.filter (fun i => ∀ j, b j ≤ b i) = {1} := by
        ext j; rw [m]; fin_cases j <;> simp [h.le, not_le.2 h]
      rw [e]
      fin_cases i <;> simp [share, h, not_lt.2 h.le, h.ne, h.ne']
    · have e : Finset.univ.filter (fun i => ∀ j, b j ≤ b i) = Finset.univ := by
        ext j; rw [m]; fin_cases j <;> simp [h]
      rw [e]
      fin_cases i <;> simp [share, h]
    · have e : Finset.univ.filter (fun i => ∀ j, b j ≤ b i) = {0} := by
        ext j; rw [m]; fin_cases j <;> simp [h.le, not_le.2 h]
      rw [e]
      fin_cases i <;> simp [share, h, not_lt.2 h.le, h.ne, h.ne']
  exact key b i

include hw

/-- Integral of a function of the signal and the rival's type. -/
lemma lint_rival (j : Fin 2) (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (ω.1, (ω.2 j).1) ∂(μ (σw w1 w2) ρ0 1) = ∫⁻ s, ∫⁻ t, F (s, t) ∂τ ∂(σw w1 w2) := by
  have := σw_prob hw
  have m : Measurable (fun ω : ℝ × (Fin 2 → ℝ × Unit) => F (ω.1, (ω.2 j).1)) :=
    hF.comp (measurable_fst.prodMk (measurable_fst.comp
      ((measurable_pi_apply j).comp measurable_snd)))
  rw [μ, lintegral_prod _ m.aemeasurable]
  refine lintegral_congr (fun s => ?_)
  have h1 : Measurable (fun t => F (s, t)) := hF.comp measurable_prodMk_left
  have e1 := (measurePreserving_eval (fun _ : Fin 2 => ν ρ0) j).lintegral_comp
    (show Measurable (fun y : ℝ × Unit => F (s, y.1)) from h1.comp measurable_fst)
  refine e1.trans ?_
  have e2 : MeasurePreserving Prod.fst (ν ρ0) τ := by unfold ν; exact measurePreserving_fst
  exact e2.lintegral_comp h1

lemma upd_own (i : Fin 2) (t : ℝ) (ω : ℝ × (Fin 2 → ℝ × Unit)) :
    play.q i (upd i t ω) = share (bidf (ω.1, (t, ()))) (bidf (ω.1, ((ω.2 i.rev).1, ())))
    ∧ play.b i (upd i t ω) = bidf (ω.1, (t, ())) := by
  have ne : i.rev ≠ i := by fin_cases i <;> decide
  have a : (upd i t ω).2 i = (t, ()) := by
    unfold upd; simp
  have b : (upd i t ω).2 i.rev = ω.2 i.rev := by
    unfold upd; simp [Function.update_of_ne ne]
  have c : (upd i t ω).1 = ω.1 := rfl
  constructor
  · rw [q_eq, a, b, c]
  · change bidf ((upd i t ω).1, (upd i t ω).2 i) = _
    rw [a, c]

/-- Any non-negative multiple of the share of a follower with type `t`. -/
lemma lint_share (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (k : ℝ → ℝ) (hk : Measurable k)
    (k0 : ∀ s, 0 ≤ k s) {C : ℝ} (kC : ∀ᵐ s ∂(σw w1 w2), k s ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (share (bidf (ω.1, (t, ()))) (bidf (ω.1, ((ω.2 i.rev).1, ()))) * k ω.1)
      ∂(μ (σw w1 w2) ρ0 1) = ENNReal.ofReal (∫ s, wf s t * k s ∂(σw w1 w2)) := by
  have := σw_prob hw
  have m1 : Measurable (fun p : ℝ × ℝ => share (bidf (p.1, (t, ()))) (bidf (p.1, (p.2, ())))) := by
    have a : Measurable (fun p : ℝ × ℝ => bidf (p.1, (t, ()))) :=
      bidf_meas.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => (p.1, (t, ()))))
    have b : Measurable (fun p : ℝ × ℝ => bidf (p.1, (p.2, ()))) :=
      bidf_meas.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => (p.1, (p.2, ()))))
    exact share_meas.comp (a.prodMk b)
  have m : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (share (bidf (p.1, (t, ()))) (bidf (p.1, (p.2, ()))) * k p.1)) :=
    (m1.mul (hk.comp measurable_fst)).ennreal_ofReal
  rw [lint_rival hw i.rev (fun p =>
    ENNReal.ofReal (share (bidf (p.1, (t, ()))) (bidf (p.1, (p.2, ()))) * k p.1)) m]
  have inner : ∀ᵐ s ∂(σw w1 w2), ∫⁻ t', ENNReal.ofReal
      (share (bidf (s, (t, ()))) (bidf (s, (t', ()))) * k s) ∂τ = ENNReal.ofReal (wf s t * k s) := by
    filter_upwards [ae_good w1 w2] with s hs
    have mt : Measurable (fun t' => share (bidf (s, (t, ()))) (bidf (s, (t', ())))) :=
      m1.comp (measurable_prodMk_left (x := s))
    have i1 : Integrable (fun t' => share (bidf (s, (t, ()))) (bidf (s, (t', ())))) τ :=
      Integrable.mono' (integrable_const (1:ℝ)) mt.aestronglyMeasurable
        (Eventually.of_forall (fun t' => by
          rw [Real.norm_of_nonneg (share_mem _ _).1]; exact (share_mem _ _).2))
    rw [← ofReal_integral_eq_lintegral_ofReal (i1.mul_const _)
      (Eventually.of_forall (fun t' => mul_nonneg (share_mem _ _).1 (k0 s))),
      integral_mul_const, share_int hs ht]
  rw [lintegral_congr_ae inner]
  have wf0 : ∀ s, 0 ≤ wf s t := fun s => by
    unfold wf; split
    · positivity
    · exact ht.1.le
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall
    (fun s => mul_nonneg (wf0 s) (k0 s)))).symm
  refine Integrable.mono' (integrable_const C) ((wf_meas t).mul hk).aestronglyMeasurable ?_
  filter_upwards [ae_good w1 w2, kC] with s hs hk'
  have w1' : wf s t ≤ 1 := by
    unfold wf; split
    · rcases hs with h | h
      · have := h.1; have := h.2; nlinarith
      · rename_i c
        have : Real.sqrt t < 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht.1.le ht.2
        rw [h] at c; linarith
    · exact ht.2.le
  rw [Real.norm_of_nonneg (mul_nonneg (wf0 s) (k0 s))]
  exact le_trans (mul_le_of_le_one_left (k0 s) w1') hk'

lemma W_eq (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    play.W (σw w1 w2) ρ0 i t = ENNReal.ofReal (∫ s, wf s t ∂(σw w1 w2)) := by
  have h := lint_share hw i ht (fun _ => 1) measurable_const (fun _ => zero_le_one) (C := 1)
    (Eventually.of_forall (fun _ => le_rfl))
  simp only [mul_one] at h
  rw [← h, Play.W]
  exact lintegral_congr (fun ω => by rw [(upd_own hw i t ω).1])

lemma bid_le {s t : ℝ} (hs : Good s) (ht : t ∈ Ioo (0:ℝ) 1) : bidf (s, (t, ())) ≤ 1 := by
  have st1 : Real.sqrt t ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht.2.le
  unfold bidf; dsimp only; split_ifs with h
  · exact h.trans st1
  · linarith

lemma bid_meas_s (t : ℝ) : Measurable (fun s : ℝ => bidf (s, (t, ()))) :=
  bidf_meas.comp (by fun_prop : Measurable (fun s : ℝ => (s, (t, ()))))

lemma Pay_eq (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    play.Pay (σw w1 w2) ρ0 i t
      = ENNReal.ofReal (∫ s, wf s t * bidf (s, (t, ())) ∂(σw w1 w2)) := by
  have h := lint_share hw i ht (fun s => bidf (s, (t, ()))) (bid_meas_s hw t)
    (fun _ => bidf_nonneg _) (C := 1) ((ae_good w1 w2).mono (fun s hs => bid_le hw hs ht))
  rw [← h, Play.Pay]
  refine lintegral_congr (fun ω => ?_)
  rw [(upd_own hw i t ω).1, (upd_own hw i t ω).2]

lemma M_eq (i : Fin 2) (ω : ℝ × (Fin 2 → ℝ × Unit)) :
    play.M le_rfl i ω = bidf (ω.1, ((ω.2 i.rev).1, ())) := by
  have e : Finset.univ.erase i = {i.rev} := by fin_cases i <;> decide
  unfold Play.M
  simp only [e, Finset.sup'_singleton]
  rfl

lemma rival_meas : Measurable (fun p : ℝ × ℝ => bidf (p.1, (p.2, ()))) :=
  bidf_meas.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => (p.1, (p.2, ()))))

lemma measure_M (i : Fin 2) (A : Set ℝ) (hA : MeasurableSet A) :
    μ (σw w1 w2) ρ0 1 {ω | play.M le_rfl i ω ∈ A}
      = ∫⁻ s, τ {t | bidf (s, (t, ())) ∈ A} ∂(σw w1 w2) := by
  have := σw_prob hw
  have mA : MeasurableSet {p : ℝ × ℝ | bidf (p.1, (p.2, ())) ∈ A} := rival_meas hw hA
  have h := lint_rival hw i.rev
    ({p : ℝ × ℝ | bidf (p.1, (p.2, ())) ∈ A}.indicator 1) (measurable_one.indicator mA)
  have l : ∫⁻ ω, {p : ℝ × ℝ | bidf (p.1, (p.2, ())) ∈ A}.indicator 1 (ω.1, (ω.2 i.rev).1)
      ∂(μ (σw w1 w2) ρ0 1) = μ (σw w1 w2) ρ0 1 {ω | play.M le_rfl i ω ∈ A} := by
    have m2 : MeasurableSet {ω | play.M le_rfl i ω ∈ A} := play.Mm le_rfl i hA
    rw [← lintegral_indicator_one m2]
    refine lintegral_congr (fun ω => ?_)
    simp only [M_eq hw]
    rfl
  rw [l] at h
  rw [h]
  refine lintegral_congr (fun s => ?_)
  have m3 : MeasurableSet {t | bidf (s, (t, ())) ∈ A} := bid_meas_t s hA
  rw [← lintegral_indicator_one m3]
  refine lintegral_congr (fun t => ?_)
  rfl

lemma gf_mem {s d : ℝ} (hs : Good s) (hd0 : 0 ≤ d) (hd : d ≤ 2/3) : 0 ≤ gf s d ∧ gf s d ≤ 1 := by
  have s0 := good_nonneg hs
  unfold gf; split
  · norm_num
  · have m0 : 0 ≤ min s (3*d/2) := le_min s0.le (by linarith)
    exact ⟨sq_nonneg _, pow_le_one₀ m0 (le_trans (min_le_right _ _) (by linarith))⟩

lemma H_eq {d : ℝ} (i : Fin 2) (hd0 : 0 ≤ d) (hd : d ≤ 2/3) :
    play.H (σw w1 w2) ρ0 le_rfl i d = ∫ s, gf s d ∂(σw w1 w2) := by
  have := σw_prob hw
  have h : μ (σw w1 w2) ρ0 1 {ω | play.M le_rfl i ω < d}
      = ∫⁻ s, τ {t | bidf (s, (t, ())) < d} ∂(σw w1 w2) := measure_M hw i (Iio d) measurableSet_Iio
  have ae : ∀ᵐ s ∂(σw w1 w2), 0 ≤ gf s d ∧ gf s d ≤ 1 :=
    (ae_good w1 w2).mono (fun s hs => gf_mem hw hs hd0 hd)
  have gi : Integrable (fun s => gf s d) (σw w1 w2) :=
    Integrable.mono' (integrable_const (1:ℝ)) (gf_meas d).aestronglyMeasurable
      (ae.mono (fun s hs => by rw [Real.norm_of_nonneg hs.1]; exact hs.2))
  unfold Play.H
  rw [measureReal_def, h, lintegral_congr_ae (g := fun s => ENNReal.ofReal (gf s d))
    ((ae_good w1 w2).mono (fun s hs => below hs hd0 hd)),
    ← ofReal_integral_eq_lintegral_ofReal gi (ae.mono (fun s hs => hs.1)),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae.mono (fun s hs => hs.1)))]

/-! ### The integral over the signal is `Sform` -/

lemma part_pay {x a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, (x^3/3 + (Iic x).indicator (fun s => (x - s) * (1 + s^2)/2 - x^3/3) s)
      = (b - a) * (x^3/3) + (Fk x (cl a b x) - Fk x a) := by
  set k : ℝ → ℝ := fun s => (x - s) * (1 + s^2)/2 - x^3/3 with hk
  have kc : Continuous k := by rw [hk]; fun_prop
  have ii : ∀ u v : ℝ, IntervalIntegrable ((Iic x).indicator k) volume u v := fun u v =>
    ⟨(kc.intervalIntegrable u v).1.indicator measurableSet_Iic,
      (kc.intervalIntegrable u v).2.indicator measurableSet_Iic⟩
  set m := cl a b x with hm
  have am : a ≤ m := le_max_left _ _
  have mb : m ≤ b := max_le hab (min_le_right _ _)
  have low : ∫ s in a..m, (Iic x).indicator k s = ∫ s in a..m, k s := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall (fun s hs => ?_))
    rw [uIoc_of_le am] at hs
    refine indicator_of_mem (show s ≤ x from ?_) _
    have h1 : a < m := lt_of_lt_of_le hs.1 hs.2
    have : m ≤ x := by
      have h2 : m = min x b := by
        rw [hm]; unfold cl
        refine max_eq_right (le_of_lt (not_le.1 (fun c => ?_)))
        rw [hm] at h1; unfold cl at h1; rw [max_eq_left c] at h1; exact lt_irrefl _ h1
      rw [h2]; exact min_le_left _ _
    exact hs.2.trans this
  have high : ∫ s in m..b, (Iic x).indicator k s = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))
      (Eventually.of_forall (fun s hs => ?_)), intervalIntegral.integral_zero]
    rw [uIoc_of_le mb] at hs
    refine indicator_of_notMem (show ¬ s ≤ x from fun c => ?_) _
    have h1 : m < b := lt_of_lt_of_le hs.1 hs.2
    have : x ≤ m := by
      have h2 : min x b = x := min_eq_left (le_of_lt (not_le.1 (fun c' => by
        rw [hm] at h1; unfold cl at h1; rw [min_eq_right c', max_eq_right hab] at h1
        exact lt_irrefl _ h1)))
      rw [hm]; unfold cl; rw [h2]; exact le_max_right _ _
    linarith [hs.1]
  have ftc : ∫ s in a..m, k s = Fk x m - Fk x a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Fk x) (fun c _ => ?_)
      (kc.intervalIntegrable _ _)
    have h := ((((hasDerivAt_id c).const_mul (x/2 - x^3/3)).sub ((hasDerivAt_pow 2 c).div_const 4)).add
      (((hasDerivAt_pow 3 c).const_mul x).div_const 6)).sub ((hasDerivAt_pow 4 c).div_const 8)
    refine h.congr_deriv ?_
    simp only [hk]; push_cast; ring
  rw [intervalIntegral.integral_add intervalIntegrable_const (ii _ _),
    intervalIntegral.integral_const, ← intervalIntegral.integral_add_adjacent_intervals (ii a m)
      (ii m b), low, high, ftc, smul_eq_mul, add_zero]

lemma gf_ii {d a b : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 2/3) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s => gf s d) volume a b := by
  refine IntervalIntegrable.mono_fun (f := fun _ => (1:ℝ)) intervalIntegrable_const
    (gf_meas d).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall (fun s hs => ?_))
  rw [uIoc_of_le hab] at hs
  have s0 : 0 < s := lt_of_le_of_lt ha hs.1
  rw [norm_one]
  unfold gf; dsimp only; split
  · simp
  · have m0 : 0 ≤ min s (3*d/2) := le_min s0.le (by linarith)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ m0 (le_trans (min_le_right _ _) (by linarith))

lemma part_dev {y a b : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, gf s (2*y/3)
      = (cl a b (2*y/3) - a) + ((cl a b y)^3 - (cl a b (2*y/3))^3)/3 + y^2 * (b - cl a b y) := by
  set d := 2*y/3 with hd
  have d0 : 0 ≤ d := by rw [hd]; linarith
  have d1 : d ≤ 2/3 := by rw [hd]; linarith
  have dy : d ≤ y := by rw [hd]; linarith
  set p := cl a b d with hp
  set q := cl a b y with hq
  have ap : a ≤ p := le_max_left _ _
  have pq : p ≤ q := max_le_max le_rfl (min_le_min dy le_rfl)
  have qb : q ≤ b := max_le hab (min_le_right _ _)
  have ii : ∀ u v, a ≤ u → u ≤ v → IntervalIntegrable (fun s => gf s d) volume u v :=
    fun u v hu huv => gf_ii hw d0 d1 (ha.trans hu) huv
  have clt : ∀ z s : ℝ, a < s → s < cl a b z → s < z := by
    intro z s h1 h2
    unfold cl at h2
    rcases lt_max_iff.1 h2 with h | h
    · linarith
    · exact lt_of_lt_of_le h (min_le_left _ _)
  have cgt : ∀ z s : ℝ, s ≤ b → cl a b z < s → z < s := by
    intro z s h1 h2
    unfold cl at h2
    have := lt_of_le_of_lt (le_max_right _ _) h2
    rcases min_lt_iff.1 this with h | h
    · exact h
    · linarith
  have s1 : ∫ s in a..p, gf s d = p - a := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1:ℝ)) ?_,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    filter_upwards [Measure.ae_ne volume p] with s ne hs
    rw [uIoc_of_le ap] at hs
    have : s < d := clt d s hs.1 (lt_of_le_of_ne hs.2 ne)
    unfold gf; rw [if_pos this]
  have s2 : ∫ s in p..q, gf s d = (q^3 - p^3)/3 := by
    rw [intervalIntegral.integral_congr_ae (g := fun s => s^2) ?_, integral_pow]
    · norm_num
    filter_upwards [Measure.ae_ne volume q, Measure.ae_ne volume d] with s ne ned hs
    rw [uIoc_of_le pq] at hs
    have sa : a < s := lt_of_le_of_lt ap hs.1
    have sy : s < y := clt y s sa (lt_of_le_of_ne hs.2 ne)
    have ds : d < s := cgt d s (hs.2.trans qb) hs.1
    have e : min s (3*d/2) = s := min_eq_left (by rw [hd]; linarith)
    unfold gf; rw [if_neg (not_lt.2 ds.le), e]
  have s3 : ∫ s in q..b, gf s d = y^2 * (b - q) := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => y^2) ?_,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    refine Eventually.of_forall (fun s hs => ?_)
    rw [uIoc_of_le qb] at hs
    have ys : y < s := cgt y s hs.2 hs.1
    have ds : d ≤ s := dy.trans ys.le
    have e : min s (3*d/2) = y := by
      rw [show 3*d/2 = y by rw [hd]; ring]; exact min_eq_right ys.le
    unfold gf; rw [if_neg (not_lt.2 ds), e]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii a p le_rfl ap)
      (ii p b ap (pq.trans qb)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii p q ap pq) (ii q b (ap.trans pq) qb),
    s1, s2, s3]
  ring

/-- Following at signal `s` minus the fixed bid `d`, value `x`. -/
noncomputable def payf (x s : ℝ) : ℝ := x^3/3 + (Iic x).indicator (fun s => (x - s) * (1 + s^2)/2 - x^3/3) s

lemma payf_eq {s t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : Good s) :
    wf s t * (val t - bidf (s, (t, ()))) = payf (val t) s := by
  have s0 := good_nonneg hs
  have ms : max s 0 = s := max_eq_left s0.le
  have e : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
  unfold wf payf val bidf; dsimp only; rw [ms]
  by_cases c : s ≤ Real.sqrt t
  · rw [if_pos c, if_pos c, indicator_of_mem (show s ∈ Iic (Real.sqrt t) from c)]; ring
  · rw [if_neg c, if_neg c, indicator_of_notMem (show s ∉ Iic (Real.sqrt t) from c)]
    linear_combination (-(Real.sqrt t)/3) * e

/-- **The regret integral is the polynomial form.** -/
lemma int_S {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∫ s, (payf x s - (x - 2*y/3) * gf s (2*y/3)) ∂(σw w1 w2) = Sform w1 w2 x y := by
  have d0 : 0 ≤ 2*y/3 := by linarith
  have d1 : 2*y/3 ≤ 2/3 := by linarith
  have pm : Measurable (payf x) := by
    unfold payf
    exact measurable_const.add ((by fun_prop : Measurable
      (fun s : ℝ => (x - s) * (1 + s^2)/2 - x^3/3)).indicator measurableSet_Iic)
  have fm : Measurable (fun s => payf x s - (x - 2*y/3) * gf s (2*y/3)) :=
    pm.sub ((gf_meas _).const_mul _)
  have pii : ∀ a b : ℝ, IntervalIntegrable (payf x) volume a b := by
    intro a b
    have kc : Continuous (fun s : ℝ => (x - s) * (1 + s^2)/2 - x^3/3) := by fun_prop
    exact intervalIntegrable_const.add
      ⟨(kc.intervalIntegrable a b).1.indicator measurableSet_Iic,
        (kc.intervalIntegrable a b).2.indicator measurableSet_Iic⟩
  have bound : ∀ᵐ s ∂(σw w1 w2), ‖payf x s - (x - 2*y/3) * gf s (2*y/3)‖ ≤ 10 := by
    filter_upwards [ae_good w1 w2] with s hs
    have g := gf_mem hw hs d0 d1
    have s0 := good_nonneg hs
    have x3 : x^3 ≤ 1 := pow_le_one₀ hx0 hx1
    have x30 : 0 ≤ x^3 := pow_nonneg hx0 _
    have pb : -1 ≤ payf x s ∧ payf x s ≤ 2 := by
      unfold payf
      by_cases c : s ≤ x
      · rw [indicator_of_mem (show s ∈ Iic x from c)]
        have s1 : s ≤ 1 := c.trans hx1
        have s2 : s^2 ≤ 1 := pow_le_one₀ s0.le s1
        have h1 : 0 ≤ (x - s) * (1 + s^2) := mul_nonneg (by linarith) (by positivity)
        have h2 : (x - s) * (1 + s^2) ≤ 1 * 2 :=
          mul_le_mul (by linarith) (by linarith) (by positivity) zero_le_one
        constructor <;> linarith
      · rw [indicator_of_notMem (show s ∉ Iic x from c)]
        constructor <;> linarith
    have h1 : -2 ≤ (x - 2*y/3) * gf s (2*y/3) ∧ (x - 2*y/3) * gf s (2*y/3) ≤ 2 := by
      have a : |x - 2*y/3| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have b : |gf s (2*y/3)| ≤ 1 := by rw [abs_of_nonneg g.1]; exact g.2
      have := mul_le_mul a b (abs_nonneg _) zero_le_two
      rw [← abs_mul, mul_one] at this
      exact abs_le.1 this
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [pb.1, pb.2, h1.1, h1.2]
  have gi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (fun s => gf s (2*y/3)) volume a b :=
    fun a b ha hab => gf_ii hw d0 d1 ha hab
  have part : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∫ s in a..b, (payf x s - (x - 2*y/3) * gf s (2*y/3))
        = (b - a) * (x^3/3 - (x - 2*y/3) * y^2) + Tk a b x y := by
    intro a b ha hab
    rw [intervalIntegral.integral_sub (pii a b) ((gi a b ha hab).const_mul _),
      intervalIntegral.integral_const_mul, part_dev hw hy0 hy1 ha hab]
    have := part_pay hw (x := x) hab
    unfold payf
    rw [this]; unfold Tk; ring
  have at2 : payf x 2 - (x - 2*y/3) * gf 2 (2*y/3) = x^3/3 - (x - 2*y/3) * y^2 := by
    have a : (2:ℝ) ∉ Iic x := by
      rw [mem_Iic, not_le]; linarith
    have b : ¬ (2:ℝ) < 2*y/3 := not_lt.2 (by linarith)
    have c : min (2:ℝ) (3*(2*y/3)/2) = y := by
      rw [show 3*(2*y/3)/2 = y by ring]; exact min_eq_right (by linarith)
    unfold payf gf
    rw [indicator_of_notMem a, if_neg b, c, add_zero]
  rw [int_σ hw fm bound ((pii _ _).sub ((gi _ _ le_rfl (by norm_num)).const_mul _))
    ((pii _ _).sub ((gi _ _ (by norm_num) (by norm_num)).const_mul _)), at2,
    part 0 (1/4) le_rfl (by norm_num), part (1/4) (1/2) (by norm_num) (by norm_num)]
  unfold Sform; ring

/-! ### No regret -/

lemma sqrt_mem {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < val t ∧ val t < 1 := by
  refine ⟨Real.sqrt_pos.2 ht.1, ?_⟩
  unfold val; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht.1.le ht.2

lemma wf_bound {s t : ℝ} (hs : Good s) (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ wf s t ∧ wf s t ≤ 1 := by
  unfold wf; split
  · rename_i c
    have s1 : s ≤ 1 := by
      have := (sqrt_mem hw ht).2
      unfold val at this; linarith
    have s0 := good_nonneg hs
    have s2 : s^2 ≤ 1 := pow_le_one₀ s0.le s1
    constructor
    · positivity
    · linarith
  · exact ⟨ht.1.le, ht.2.le⟩

lemma wf_int {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : Integrable (fun s => wf s t) (σw w1 w2) := by
  have := σw_prob hw
  exact Integrable.mono' (integrable_const (1:ℝ)) (wf_meas t).aestronglyMeasurable
    ((ae_good w1 w2).mono (fun s hs => by
      have := wf_bound hw hs ht
      rw [Real.norm_of_nonneg this.1]; exact this.2))

lemma wb_int {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Integrable (fun s => wf s t * bidf (s, (t, ()))) (σw w1 w2) := by
  have := σw_prob hw
  refine Integrable.mono' (integrable_const (1:ℝ))
    ((wf_meas t).mul (bid_meas_s hw t)).aestronglyMeasurable
    ((ae_good w1 w2).mono (fun s hs => ?_))
  have a := wf_bound hw hs ht
  rw [Real.norm_of_nonneg (mul_nonneg a.1 (bidf_nonneg _))]
  exact mul_le_one₀ a.2 (bidf_nonneg _) (bid_le hw hs ht)

/-- Payoff of the follower with type `t`: `v W - Pay`. -/
lemma follow_eq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    val t * (∫ s, wf s t ∂(σw w1 w2)) - (∫ s, wf s t * bidf (s, (t, ())) ∂(σw w1 w2))
      = ∫ s, payf (val t) s ∂(σw w1 w2) := by
  rw [← integral_const_mul, ← integral_sub ((wf_int hw ht).const_mul _) (wb_int hw ht)]
  refine integral_congr_ae ((ae_good w1 w2).mono (fun s hs => ?_))
  change _ = payf (val t) s
  rw [← payf_eq hw ht hs]; ring

lemma payf_nonneg {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : Good s) : 0 ≤ payf (val t) s := by
  rw [← payf_eq hw ht hs]
  refine mul_nonneg (wf_bound hw hs ht).1 (sub_nonneg.2 ?_)
  have s0 := good_nonneg hs
  unfold val bidf; dsimp only; rw [max_eq_left s0.le]; split_ifs with h
  · exact h
  · have := Real.sqrt_nonneg t; linarith

/-- The gain from the fixed bid `d < v t`, `d ≤ 2/3`, is at most zero. -/
lemma gain {t d : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hd0 : 0 ≤ d) (hd : d ≤ 2/3) (hdv : d < val t)
    (hS : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y ≤ 3/2 * val t → 0 ≤ Sform w1 w2 (val t) y) :
    (val t - d) * (∫ s, gf s d ∂(σw w1 w2)) ≤ ∫ s, payf (val t) s ∂(σw w1 w2) := by
  have := σw_prob hw
  obtain ⟨x0, x1⟩ := sqrt_mem hw ht
  have y1 : 3*d/2 ≤ 1 := by linarith
  have e : d = 2*(3*d/2)/3 := by ring
  have h := int_S hw (x := val t) (y := 3*d/2) x0.le x1.le (by linarith) y1
  rw [← e] at h
  have S0 := hS (3*d/2) (by linarith) y1 (by linarith)
  have gi : Integrable (fun s => gf s d) (σw w1 w2) :=
    Integrable.mono' (integrable_const (1:ℝ)) (gf_meas d).aestronglyMeasurable
      ((ae_good w1 w2).mono (fun s hs => by
        have g := gf_mem hw hs hd0 hd
        rw [Real.norm_of_nonneg g.1]; exact g.2))
  have pi : Integrable (fun s => payf (val t) s) (σw w1 w2) := by
    refine ((((wf_int hw ht).const_mul (val t)).sub (wb_int hw ht))).congr
      ((ae_good w1 w2).mono (fun s hs => ?_))
    change val t * wf s t - wf s t * bidf (s, (t, ())) = payf (val t) s
    rw [← payf_eq hw ht hs]; ring
  rw [integral_sub pi (gi.const_mul _), integral_const_mul] at h
  linarith

lemma H23 (i : Fin 2) : play.H (σw w1 w2) ρ0 le_rfl i (2/3) = 1 := by
  have := σw_prob hw
  rw [H_eq hw i (by norm_num) le_rfl, integral_congr_ae (g := fun _ => (1:ℝ)) ?_]
  · simp
  filter_upwards [ae_good w1 w2] with s hs
  unfold gf; split
  · rfl
  · rename_i c
    rcases hs with h | h
    · exact absurd (lt_of_le_of_lt h.2 (by norm_num : (1:ℝ)/2 < 2/3)) c
    · rw [h]; norm_num

lemma H_le_one (i : Fin 2) (d : ℝ) : play.H (σw w1 w2) ρ0 le_rfl i d ≤ 1 := by
  have := σw_prob hw
  exact measureReal_le_one

/-- **No regret** of the play with weights `w1, w2` whenever `Sform ≥ 0` where needed. -/
theorem noRegret_of (hS : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → y ≤ 3/2 * x →
      0 ≤ Sform w1 w2 x y)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (i : Fin 2) :
    play.Pay (σw w1 w2) ρ0 i t ≤ ENNReal.ofReal (val t) * play.W (σw w1 w2) ρ0 i t ∧
    ∀ d : ℝ, 0 ≤ d → d < val t →
      ENNReal.ofReal ((val t - d) * play.H (σw w1 w2) ρ0 le_rfl i d) + play.Pay (σw w1 w2) ρ0 i t
        ≤ ENNReal.ofReal (val t) * play.W (σw w1 w2) ρ0 i t := by
  have := σw_prob hw
  obtain ⟨x0, x1⟩ := sqrt_mem hw ht
  have P0 : 0 ≤ ∫ s, wf s t * bidf (s, (t, ())) ∂(σw w1 w2) :=
    integral_nonneg_of_ae ((ae_good w1 w2).mono (fun s hs =>
      mul_nonneg (wf_bound hw hs ht).1 (bidf_nonneg _)))
  have F := follow_eq hw ht
  have F0 : 0 ≤ ∫ s, payf (val t) s ∂(σw w1 w2) :=
    integral_nonneg_of_ae ((ae_good w1 w2).mono (fun s hs => payf_nonneg hw ht hs))
  rw [Pay_eq hw i ht, W_eq hw i ht, ← ENNReal.ofReal_mul x0.le]
  refine ⟨ENNReal.ofReal_le_ofReal (by linarith), fun d hd0 hdv => ?_⟩
  have H0 : 0 ≤ play.H (σw w1 w2) ρ0 le_rfl i d := measureReal_nonneg
  rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) H0) P0]
  refine ENNReal.ofReal_le_ofReal ?_
  have key : (val t - d) * play.H (σw w1 w2) ρ0 le_rfl i d ≤ ∫ s, payf (val t) s ∂(σw w1 w2) := by
    rcases le_total d (2/3) with c | c
    · rw [H_eq hw i hd0 c]
      exact gain hw ht hd0 c hdv (fun y a b e => hS _ y x0.le x1.le a b e)
    · have h := gain hw ht (d := 2/3) (by norm_num) le_rfl (lt_of_le_of_lt c hdv)
        (fun y a b e => hS _ y x0.le x1.le a b e)
      rw [← H_eq hw i (by norm_num) le_rfl, H23 hw, mul_one] at h
      have := mul_le_mul_of_nonneg_left (H_le_one hw i d) (show 0 ≤ val t - d by linarith)
      linarith
  linarith

/-! ### Ties have probability 0, so the tie rule of a deviation is irrelevant -/

lemma M_ne (i : Fin 2) (d : ℝ) : ∀ᵐ ω ∂(μ (σw w1 w2) ρ0 1), play.M le_rfl i ω ≠ d := by
  have := σw_prob hw
  have h : μ (σw w1 w2) ρ0 1 {ω | play.M le_rfl i ω ∈ ({d} : Set ℝ)}
      = ∫⁻ s, τ {t | bidf (s, (t, ())) ∈ ({d} : Set ℝ)} ∂(σw w1 w2) :=
    measure_M hw i _ (measurableSet_singleton d)
  have z : ∫⁻ s, τ {t | bidf (s, (t, ())) ∈ ({d} : Set ℝ)} ∂(σw w1 w2) = 0 := by
    have sne : ∀ᵐ s ∂(σw w1 w2), s = d → s = 2 := by
      by_cases c : d = 2
      · exact Eventually.of_forall (fun s h => h.trans c)
      have : ∀ᵐ s ∂(σw w1 w2), s ≠ d := by
        unfold σw
        rw [ae_add_measure_iff, ae_add_measure_iff]
        refine ⟨⟨Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact Ne.symm c) _,
          Measure.ae_smul_measure (ae_restrict_of_ae (Measure.ae_ne volume d)) _⟩,
          Measure.ae_smul_measure (ae_restrict_of_ae (Measure.ae_ne volume d)) _⟩
      exact this.mono (fun s h e => absurd e h)
    rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
    filter_upwards [ae_good w1 w2, sne] with s hs hne
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [τ_ae_mem, tau_ne ((3*d/2)^2)] with t ht ne h
    have s0 := good_nonneg hs
    change bidf (s, (t, ())) = d at h
    unfold bidf at h; dsimp only at h; rw [max_eq_left s0.le] at h
    split_ifs at h with c
    · have h2 := hne h
      have : Real.sqrt t < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht.1.le ht.2
      linarith
    · have : Real.sqrt t = 3*d/2 := by linarith
      exact ne (by rw [← this, Real.sq_sqrt ht.1.le])
  rw [z] at h
  refine (measure_eq_zero_iff_ae_notMem.1 h).mono (fun ω hω e => hω e)

/-- **Every tie rule for the deviator.**  Whatever share `φ` of the object the fixed bid `d ≥ 0`
gets when it ties, it does not gain over following. -/
theorem noRegret_any_tie (hS : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → y ≤ 3/2 * x →
      0 ≤ Sform w1 w2 x y)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (i : Fin 2) (d : ℝ) (hd : 0 ≤ d)
    (φ : ℝ × (Fin 2 → ℝ × Unit) → ℝ) (φ0 : ∀ ω, 0 ≤ φ ω) (φ1 : ∀ ω, φ ω ≤ 1)
    (win : ∀ ω, play.M le_rfl i ω < d → φ ω = 1) (lose : ∀ ω, d < play.M le_rfl i ω → φ ω = 0) :
    ∫ ω, (val t - d) * φ ω ∂(μ (σw w1 w2) ρ0 1)
      ≤ val t * (play.W (σw w1 w2) ρ0 i t).toReal - (play.Pay (σw w1 w2) ρ0 i t).toReal := by
  have := σw_prob hw
  obtain ⟨x0, x1⟩ := sqrt_mem hw ht
  have m : MeasurableSet {ω | play.M le_rfl i ω < d} := measurableSet_lt (play.Mm le_rfl i)
    measurable_const
  have e : ∀ᵐ ω ∂(μ (σw w1 w2) ρ0 1),
      φ ω = {ω | play.M le_rfl i ω < d}.indicator (fun _ => (1:ℝ)) ω := by
    filter_upwards [M_ne hw i d] with ω h
    rcases lt_or_gt_of_ne h with c | c
    · rw [indicator_of_mem (show ω ∈ {ω | play.M le_rfl i ω < d} from c), win ω c]
    · rw [indicator_of_notMem (show ω ∉ {ω | play.M le_rfl i ω < d} from not_lt.2 c.le), lose ω c]
  have eint : ∫ ω, φ ω ∂(μ (σw w1 w2) ρ0 1) = play.H (σw w1 w2) ρ0 le_rfl i d := by
    rw [integral_congr_ae e, integral_indicator_const _ m, smul_eq_mul, mul_one]
    rfl
  have P0 : 0 ≤ ∫ s, wf s t * bidf (s, (t, ())) ∂(σw w1 w2) :=
    integral_nonneg_of_ae ((ae_good w1 w2).mono (fun s hs =>
      mul_nonneg (wf_bound hw hs ht).1 (bidf_nonneg _)))
  have W0 : 0 ≤ ∫ s, wf s t ∂(σw w1 w2) :=
    integral_nonneg_of_ae ((ae_good w1 w2).mono (fun s hs => (wf_bound hw hs ht).1))
  rw [integral_const_mul, eint, W_eq hw i ht, Pay_eq hw i ht, ENNReal.toReal_ofReal W0,
    ENNReal.toReal_ofReal P0, follow_eq hw ht]
  have H0 : 0 ≤ play.H (σw w1 w2) ρ0 le_rfl i d := measureReal_nonneg
  have F0 : 0 ≤ ∫ s, payf (val t) s ∂(σw w1 w2) :=
    integral_nonneg_of_ae ((ae_good w1 w2).mono (fun s hs => payf_nonneg hw ht hs))
  rcases lt_or_ge d (val t) with c | c
  · rcases le_total d (2/3) with c2 | c2
    · rw [H_eq hw i hd c2]
      exact gain hw ht hd c2 c (fun y a b e => hS _ y x0.le x1.le a b e)
    · have h := gain hw ht (d := 2/3) (by norm_num) le_rfl (lt_of_le_of_lt c2 c)
        (fun y a b e => hS _ y x0.le x1.le a b e)
      rw [← H_eq hw i (by norm_num) le_rfl, H23 hw, mul_one] at h
      have := mul_le_mul_of_nonneg_left (H_le_one hw i d) (show 0 ≤ val t - d by linarith)
      linarith
  · have := mul_nonpos_of_nonpos_of_nonneg (show val t - d ≤ 0 by linarith) H0
    linarith

/-! ### Revenue -/

/-- Expected price at signal `s`. -/
noncomputable def revf (s : ℝ) : ℝ := if s ≤ 1/2 then s - 7 * s^5/15 else 8/15

lemma price_eq (ω : ℝ × (Fin 2 → ℝ × Unit)) :
    play.p ω = max (bidf (ω.1, ω.2 0)) (bidf (ω.1, ω.2 1)) := by
  unfold Play.p
  refine le_antisymm (Finset.sup'_le _ _ (fun i _ => ?_)) (max_le ?_ ?_)
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact Finset.le_sup' (fun i => play.b i ω) (Finset.mem_univ (0 : Fin 2))
  · exact Finset.le_sup' (fun i => play.b i ω) (Finset.mem_univ (1 : Fin 2))

lemma int_gf2 {s : ℝ} (hs : Good s) : ∫ z in (0:ℝ)..(2/3), (1 - (gf s z)^2) = revf s := by
  have s0 := good_nonneg hs
  have gm : Measurable (fun z => 1 - (gf s z)^2) := by
    have : Measurable (fun z => gf s z) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        ((measurable_const.min (by fun_prop : Measurable (fun z : ℝ => 3*z/2))).pow_const 2)
    exact measurable_const.sub (this.pow_const 2)
  have ii : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2/3 →
      IntervalIntegrable (fun z => 1 - (gf s z)^2) volume a b := by
    intro a b ha hab hb
    refine IntervalIntegrable.mono_fun (f := fun _ => (1:ℝ)) intervalIntegrable_const
      gm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_uIoc).2
        (Eventually.of_forall (fun z hz => ?_)))
    rw [uIoc_of_le hab] at hz
    have g := gf_mem hw hs (ha.trans hz.1.le) (hz.2.trans hb)
    have g2 : (gf s z)^2 ≤ 1 := pow_le_one₀ g.1 g.2
    dsimp only
    rw [norm_one, Real.norm_of_nonneg (by linarith)]
    have := sq_nonneg (gf s z); linarith
  unfold revf
  rcases hs with h | h
  · rw [if_pos h.2]
    have s12 := h.2
    have h1 : 2*s/3 ≤ s := by linarith
    have h2 : s ≤ 2/3 := by linarith
    have e1 : ∫ z in (0:ℝ)..(2*s/3), (1 - (gf s z)^2)
        = ∫ z in (0:ℝ)..(2*s/3), (1 - (3*z/2)^4) := by
      refine intervalIntegral.integral_congr (fun z hz => ?_)
      rw [uIcc_of_le (by linarith : (0:ℝ) ≤ 2*s/3)] at hz
      have a : ¬ s < z := not_lt.2 (by linarith [hz.2])
      have b : min s (3*z/2) = 3*z/2 := min_eq_right (by linarith [hz.2])
      simp only [gf, if_neg a, b]; ring
    have e2 : ∫ z in (2*s/3)..s, (1 - (gf s z)^2) = ∫ z in (2*s/3)..s, (1 - s^4) := by
      refine intervalIntegral.integral_congr (fun z hz => ?_)
      rw [uIcc_of_le h1] at hz
      have a : ¬ s < z := not_lt.2 hz.2
      have b : min s (3*z/2) = s := min_eq_left (by linarith [hz.1])
      simp only [gf, if_neg a, b]; ring
    have e3 : ∫ z in s..(2/3), (1 - (gf s z)^2) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))
        (Eventually.of_forall (fun z hz => ?_)), intervalIntegral.integral_zero]
      rw [uIoc_of_le h2] at hz
      simp only [gf, if_pos hz.1]; norm_num
    have c : Continuous (fun z : ℝ => (3*z/2)^4) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 s le_rfl s0.le h2)
        (ii s (2/3) s0.le h2 le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (ii 0 (2*s/3) le_rfl (by linarith) (by linarith))
        (ii (2*s/3) s (by linarith) h1 h2), e1, e2, e3,
      intervalIntegral.integral_sub intervalIntegrable_const (c.intervalIntegrable _ _)]
    have f : (fun z : ℝ => (3*z/2)^4) = fun z => (81/16) * z^4 := by funext z; ring
    rw [f, intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]; push_cast; ring
  · have n : ¬ s ≤ 1/2 := by rw [h]; norm_num
    rw [if_neg n]
    have e : ∫ z in (0:ℝ)..(2/3), (1 - (gf s z)^2) = ∫ z in (0:ℝ)..(2/3), (1 - (81/16) * z^4) := by
      refine intervalIntegral.integral_congr (fun z hz => ?_)
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2/3)] at hz
      have a : ¬ s < z := not_lt.2 (by rw [h]; linarith [hz.2])
      have b : min s (3*z/2) = 3*z/2 := min_eq_right (by rw [h]; linarith [hz.2])
      simp only [gf, if_neg a, b]; ring
    have c : Continuous (fun z : ℝ => (81/16) * z^4) := by fun_prop
    rw [e, intervalIntegral.integral_sub intervalIntegrable_const (c.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
    norm_num

/-- Expected price at one signal. -/
lemma price_at {s : ℝ} (hs : Good s) :
    ∫⁻ x, ENNReal.ofReal (play.p (s, x)) ∂(π ρ0 1) = ENNReal.ofReal (revf s) := by
  have s0 := good_nonneg hs
  have pm : Measurable (fun x : Fin 2 → ℝ × Unit => play.p (s, x)) :=
    play.pm.comp measurable_prodMk_left
  rw [lintegral_eq_lintegral_meas_le (π ρ0 1) (f := fun x => play.p (s, x))
    (Eventually.of_forall (fun x => play.p0 _)) pm.aemeasurable]
  have meas : ∀ z ∈ Ioi (0:ℝ), π ρ0 1 {x | z ≤ play.p (s, x)}
      = (Ioc (0:ℝ) (2/3)).indicator (fun z => ENNReal.ofReal (1 - (gf s z)^2)) z := by
    intro z hz
    have z0 : 0 ≤ z := le_of_lt hz
    set A : Set (ℝ × Unit) := {y | bidf (s, y) < z} with hA
    have mA : MeasurableSet A := measurableSet_lt
      (bidf_meas.comp measurable_prodMk_left) measurable_const
    have e : {x : Fin 2 → ℝ × Unit | z ≤ play.p (s, x)} = (univ.pi (fun _ : Fin 2 => A))ᶜ := by
      ext x
      simp only [mem_setOf_eq, mem_compl_iff, mem_univ_pi, price_eq hw, hA, Fin.forall_fin_two,
        le_max_iff, not_and_or, not_lt]
    have νA : ν ρ0 A = τ {t | bidf (s, (t, ())) < z} := by
      have mp : MeasurePreserving Prod.fst (ν ρ0) τ := by unfold ν; exact measurePreserving_fst
      rw [← mp.measure_preimage (measurableSet_lt (bid_meas_t s) measurable_const).nullMeasurableSet]
      rfl
    have pbox : π ρ0 1 (univ.pi (fun _ : Fin 2 => A)) = ν ρ0 A ^ 2 := by
      unfold π; rw [Measure.pi_pi, Fin.prod_univ_two, sq]
    rw [e, prob_compl_eq_one_sub (MeasurableSet.univ_pi (fun _ => mA)), pbox, νA]
    by_cases c : z ≤ 2/3
    · have g := gf_mem hw hs z0 c
      rw [indicator_of_mem (show z ∈ Ioc (0:ℝ) (2/3) from ⟨hz, c⟩), below hs z0 c,
        ← ENNReal.ofReal_pow g.1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sq_nonneg _)]
    · rw [indicator_of_notMem (show z ∉ Ioc (0:ℝ) (2/3) from fun h => c h.2)]
      have one : τ {t | bidf (s, (t, ())) < z} = 1 := by
        refine le_antisymm prob_le_one ?_
        have h := below hs (d := 2/3) (by norm_num) le_rfl
        have g : gf s (2/3) = 1 := by
          unfold gf; split
          · rfl
          · rename_i c'
            rcases hs with h | h
            · exact absurd (lt_of_le_of_lt h.2 (by norm_num : (1:ℝ)/2 < 2/3)) c'
            · rw [h]; norm_num
        rw [g, ENNReal.ofReal_one] at h
        rw [← h]
        exact measure_mono (fun t ht => lt_trans ht (not_le.1 c))
      rw [one, one_pow, tsub_self]
  rw [setLIntegral_congr_fun measurableSet_Ioi meas, setLIntegral_indicator measurableSet_Ioc,
    inter_eq_left.2 (show Ioc (0:ℝ) (2/3) ⊆ Ioi 0 from fun z hz => hz.1)]
  have nn : ∀ z ∈ Ioc (0:ℝ) (2/3), 0 ≤ 1 - (gf s z)^2 := by
    intro z hz
    have g := gf_mem hw hs hz.1.le hz.2
    have := pow_le_one₀ (n := 2) g.1 g.2
    linarith
  have gm : Measurable (fun z => 1 - (gf s z)^2) := by
    have : Measurable (fun z => gf s z) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        ((measurable_const.min (by fun_prop : Measurable (fun z : ℝ => 3*z/2))).pow_const 2)
    exact measurable_const.sub (this.pow_const 2)
  have i : IntegrableOn (fun z => 1 - (gf s z)^2) (Ioc 0 (2/3)) := by
    refine Integrable.mono' (integrable_const (1:ℝ)) gm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall (fun z hz => ?_)))
    rw [Real.norm_of_nonneg (nn z hz)]
    have := sq_nonneg (gf s z); linarith
  rw [← ofReal_integral_eq_lintegral_ofReal i ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall nn)), ← intervalIntegral.integral_of_le (by norm_num), int_gf2 hw hs]

/-- **Revenue** (expected price, which is the expected payment of the winner). -/
theorem revenue : ∫ ω, play.p ω ∂(μ (σw w1 w2) ρ0 1)
    = (1 - w1 - w2) * (8/15) + 4 * w1 * (1/32 - 7/90 * (1/4)^6)
      + 4 * w2 * ((1/8 - 1/32) - 7/90 * ((1/2)^6 - (1/4)^6)) := by
  have := σw_prob hw
  have revm : Measurable revf :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) measurable_const
  have revb : ∀ᵐ s ∂(σw w1 w2), 0 ≤ revf s ∧ revf s ≤ 1 := by
    refine (ae_good w1 w2).mono (fun s hs => ?_)
    unfold revf; split
    · rename_i c
      have s0 := good_nonneg hs
      have s4 : s^4 ≤ (1/2)^4 := pow_le_pow_left₀ s0.le c 4
      have e : s^5 = s * s^4 := by ring
      have h1 := mul_le_mul_of_nonneg_left s4 s0.le
      have s50 : 0 ≤ s^5 := pow_nonneg s0.le _
      constructor <;> nlinarith
    · norm_num
  have ri : Integrable revf (σw w1 w2) := Integrable.mono' (integrable_const (1:ℝ))
    revm.aestronglyMeasurable (revb.mono (fun s hs => by
      rw [Real.norm_of_nonneg hs.1]; exact hs.2))
  have l : ∫⁻ ω, ENNReal.ofReal (play.p ω) ∂(μ (σw w1 w2) ρ0 1)
      = ENNReal.ofReal (∫ s, revf s ∂(σw w1 w2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal ri (revb.mono (fun s hs => hs.1)), μ,
      lintegral_prod (fun ω => ENNReal.ofReal (play.p ω)) play.pm.ennreal_ofReal.aemeasurable]
    exact lintegral_congr_ae ((ae_good w1 w2).mono (fun s hs => price_at hw hs))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun ω => play.p0 ω))
    play.pm.aestronglyMeasurable, l,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (revb.mono (fun s hs => hs.1)))]
  have c : Continuous (fun s : ℝ => s - 7 * s^5/15) := by fun_prop
  have piece : ∀ a b : ℝ, a ≤ b → b ≤ 1/2 →
      IntervalIntegrable revf volume a b ∧
      ∫ s in a..b, revf s = (b^2 - a^2)/2 - 7/90 * (b^6 - a^6) := by
    intro a b hab hb
    have eq : EqOn (fun s : ℝ => s - 7 * s^5/15) revf (uIcc a b) := by
      intro s hs
      rw [uIcc_of_le hab] at hs
      simp only [revf, if_pos (hs.2.trans hb)]
    refine ⟨(c.intervalIntegrable a b).congr (eq.mono uIoc_subset_uIcc), ?_⟩
    rw [← intervalIntegral.integral_congr eq]
    have f : (fun s : ℝ => s - 7 * s^5/15) = fun s => s^1 - (7/15) * s^5 := by funext s; ring
    have c1 : Continuous (fun s : ℝ => s^1) := by fun_prop
    have c5 : Continuous (fun s : ℝ => (7/15) * s^5) := by fun_prop
    rw [f, intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c5.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    push_cast; ring
  have p1 := piece 0 (1/4) (by norm_num) (by norm_num)
  have p2 := piece (1/4) (1/2) (by norm_num) le_rfl
  rw [int_σ hw revm (C := 1) (revb.mono (fun s hs => by
    rw [Real.norm_of_nonneg hs.1]; exact hs.2)) p1.1 p2.1, p1.2, p2.2]
  have two : revf 2 = 8/15 := by
    unfold revf; rw [if_neg (by norm_num)]
  rw [two]; norm_num

end Play

/-! ## The statements -/

/-- The weights of the second play: price rounds with probabilities `3/25` and `1/10`. -/
lemma wts2 : Wts (3/25) (1/10) := ⟨by norm_num, by norm_num, by norm_num⟩
/-- No price rounds: the equilibrium. -/
lemma wts0 : Wts 0 0 := ⟨le_rfl, le_rfl, by norm_num⟩

instance : IsProbabilityMeasure (σw (3/25) (1/10)) := σw_prob wts2
instance : IsProbabilityMeasure (σw 0 0) := σw_prob wts0

lemma S0 (x y : ℝ) (hx : 0 ≤ x) (_ : x ≤ 1) (hy : 0 ≤ y) (_ : y ≤ 1) (_ : y ≤ 3/2 * x) :
    0 ≤ Sform 0 0 x y := by
  have e : Sform 0 0 x y = (x - y)^2 * (x + 2*y) / 3 := by unfold Sform; ring
  rw [e]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)

lemma S2 (x y : ℝ) (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ y) (d : y ≤ 1) (e : y ≤ 3/2 * x) :
    0 ≤ Sform (3/25) (1/10) x y := S_nonneg a b c d e

/-- Two bidders, values with distribution `x²`.  The play with public prices has no regret
against any fixed bid, for every type `t` in `(0,1)`. -/
theorem second_play (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (i : Fin 2) :
    play.Pay (σw (3/25) (1/10)) ρ0 i t
      ≤ ENNReal.ofReal (val t) * play.W (σw (3/25) (1/10)) ρ0 i t ∧
    ∀ d : ℝ, 0 ≤ d → d < val t →
      ENNReal.ofReal ((val t - d) * play.H (σw (3/25) (1/10)) ρ0 le_rfl i d)
          + play.Pay (σw (3/25) (1/10)) ρ0 i t
        ≤ ENNReal.ofReal (val t) * play.W (σw (3/25) (1/10)) ρ0 i t :=
  noRegret_of wts2 S2 ht i

/-- The same in the form of the earlier files. -/
theorem second_play_noRegret : play.NoRegret (σw (3/25) (1/10)) ρ0 le_rfl val :=
  fun i => τ_ae_mem.mono (fun t ht => second_play t ht i)

theorem second_play_any_tie (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (i : Fin 2) (d : ℝ) (hd : 0 ≤ d)
    (φ : ℝ × (Fin 2 → ℝ × Unit) → ℝ) (φ0 : ∀ ω, 0 ≤ φ ω) (φ1 : ∀ ω, φ ω ≤ 1)
    (win : ∀ ω, play.M le_rfl i ω < d → φ ω = 1) (lose : ∀ ω, d < play.M le_rfl i ω → φ ω = 0) :
    ∫ ω, (val t - d) * φ ω ∂(μ (σw (3/25) (1/10)) ρ0 1)
      ≤ val t * (play.W (σw (3/25) (1/10)) ρ0 i t).toReal
        - (play.Pay (σw (3/25) (1/10)) ρ0 i t).toReal :=
  noRegret_any_tie wts2 S2 ht i d hd φ φ0 φ1 win lose

theorem second_play_revenue :
    ∫ ω, play.p ω ∂(μ (σw (3/25) (1/10)) ρ0 1) = 718867/1536000 := by
  rw [revenue wts2]; norm_num

/-- The equilibrium in the same model: no price rounds. -/
theorem equilibrium_noRegret : play.NoRegret (σw 0 0) ρ0 le_rfl val :=
  fun i => τ_ae_mem.mono (fun t ht => noRegret_of wts0 S0 ht i)

theorem equilibrium_revenue : ∫ ω, play.p ω ∂(μ (σw 0 0) ρ0 1) = 8/15 := by
  rw [revenue wts0]; norm_num

/-- In the equilibrium everybody bids `beta(type)`. -/
theorem equilibrium_bids (i : Fin 2) :
    ∀ᵐ ω ∂(μ (σw 0 0) ρ0 1), play.b i ω = beta val 1 (ω.2 i).1 := by
  have good : ∀ᵐ ω ∂(μ (σw 0 0) ρ0 1), ω.1 = 2 := by
    have h : ∀ᵐ s ∂(σw 0 0), s = 2 := by
      unfold σw
      rw [ae_add_measure_iff, ae_add_measure_iff]
      refine ⟨⟨Measure.ae_smul_measure (by rw [ae_dirac_eq]; rfl) _, ?_⟩, ?_⟩ <;> simp
    exact (Measure.quasiMeasurePreserving_fst (μ := σw 0 0) (ν := π ρ0 1)).ae h
  filter_upwards [good, types_ae_μ (k := 1) (σw 0 0) ρ0] with ω hs ht
  have t0 := (ht i).1
  have t1 := (ht i).2
  have st : Real.sqrt (ω.2 i).1 < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt t0.le t1
  have n : ¬ max ω.1 0 ≤ Real.sqrt (ω.2 i).1 := by
    rw [hs, max_eq_left zero_le_two]; exact not_le.2 (by linarith)
  have b : play.b i ω = 2/3 * Real.sqrt (ω.2 i).1 := by
    change bidf (ω.1, ω.2 i) = _
    unfold bidf; rw [if_neg n]
  have e : beta val 1 (ω.2 i).1 = 2/3 * Real.sqrt (ω.2 i).1 := by
    set t := (ω.2 i).1
    have h : ∫ r in (0:ℝ)..t, Real.sqrt r = t * Real.sqrt t * (2/3) := by
      simp only [Real.sqrt_eq_rpow]
      rw [integral_rpow (Or.inl (by norm_num)), show (1:ℝ)/2 + 1 = 1 + 1/2 by norm_num,
        Real.rpow_add t0, Real.rpow_one, Real.zero_rpow (by norm_num)]
      ring
    unfold beta val
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one, pow_one]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le t0.le, h]
    have := t0.ne'
    field_simp
  rw [b, e]

end B91
