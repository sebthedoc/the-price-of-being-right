import Mathlib

/-! # an explicit distance bound for low-regret play in a first-price auction
## Two bidders, values uniform on (0,1), `v(t) = t`

Outcome `ω = (s, x)`: `s` the common signal, `x i = (type, own randomness)` of bidder `i`; types
uniform on (0,1), `μ = σ ⊗ (τ ⊗ ρ)²`.  A `Play 1 S R` gives measurable bids `≥ 0` and any tie rule.

Final statements, at the end, namespace `B81`:
* `master`                Theorem 1:  `Q + D1 ≤ ρ + E(t_max - t_w)`, `D4 ≤ ρ`, `D1 ≤ ρ`
* `distance_bound`        `Σ E (min(b_i,1/2) - t_i/2)² ≤ ρ + 11 √ρ`
* `distance_bound_eps`    regret `≤ ε`, no bid above value:  the same with `ρ = 2ε(1 + ln(1/ε))`
* `zero_regret`           `ρ = 0` gives `b_i = t_i/2` a.s.
* `regret_of_deviations`  regret against actual deviation plays implies the hypothesis `Regret`
* `equilibrium_example`, `sqrt_term_needed`   non-vacuity; `√ρ` cannot be dropped -/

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


lemma types_ae : ∀ᵐ x ∂(π ρ k), ∀ i, (x i).1 ∈ Ioo (0:ℝ) 1 := by
  rw [ae_all_iff]; intro i
  have h1 : ∀ᵐ y ∂(ν ρ), y.1 ∈ Ioo (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := ρ)).ae τ_ae_mem
  exact (measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) i).quasiMeasurePreserving.ae h1

lemma ν_fst_le {y : ℝ} (hy : 0 < y) : ν ρ {z | z.1 ≤ y} = ENNReal.ofReal (min y 1) := by
  have : {z : ℝ × R | z.1 ≤ y} = Iic y ×ˢ univ := by ext z; simp
  rw [this, ν, Measure.prod_prod, measure_univ, mul_one, τ_Iic hy]


variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]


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


namespace Play
variable (G : Play k S R)

/-- Probability (under the tie rule) that bidder `i` with type `t` wins. -/
noncomputable def W (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω)) ∂(μ σ ρ k)
/-- Expected payment of bidder `i` with type `t`. -/
noncomputable def Pay (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω) * G.b i (upd i t ω)) ∂(μ σ ρ k)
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

end B73

/-! ## The pairing inequality (Lemma 1 and the step of Theorem 1, two bidders) -/

namespace B81
open B73
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

lemma ν_lt {r : ℝ} (h1 : r ≤ 1) : ν ρ {z | z.1 < r} = ENNReal.ofReal r := by
  have : {z : ℝ × R | z.1 < r} = Iio r ×ˢ univ := by ext z; simp
  rw [this, ν, Measure.prod_prod, measure_univ, mul_one, τ, Measure.restrict_apply measurableSet_Iio]
  have e : Iio r ∩ Ioo (0:ℝ) 1 = Ioo 0 r := by
    ext a; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le h1⟩⟩
  rw [e, Real.volume_Ioo, sub_zero]

lemma ν_mem : ∀ᵐ y ∂(ν ρ), y.1 ∈ Ioo (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := ρ)).ae τ_ae_mem

lemma ν_ne (a : ℝ) : ∀ᵐ y ∂(ν ρ), y.1 ≠ a :=
  (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := ρ)).ae
    (show ∀ᵐ x ∂τ, x ≠ a from by unfold τ; exact ae_restrict_of_ae (Measure.ae_ne volume a))

section pair
variable (w : ℝ → ℝ≥0∞) (hw : Measurable w)
include hw

/-- `E[c₁ c₂ w(max t)] ≤ E[c₁ t w] + E[c₂ t w]` for `0 ≤ c ≤ 1`. -/
lemma pair_le (c₁ c₂ : ℝ × R → ℝ≥0∞) (h1 : Measurable c₁) (h2 : Measurable c₂)
    (b1 : ∀ y, c₁ y ≤ 1) (b2 : ∀ y, c₂ y ≤ 1) :
    ∫⁻ y, ∫⁻ z, c₁ y * c₂ z * w (max y.1 z.1) ∂(ν ρ) ∂(ν ρ)
      ≤ ∫⁻ y, c₁ y * (ENNReal.ofReal y.1 * w y.1) ∂(ν ρ)
        + ∫⁻ y, c₂ y * (ENNReal.ofReal y.1 * w y.1) ∂(ν ρ) := by
  have half : ∀ (c d : ℝ × R → ℝ≥0∞), Measurable c → Measurable d → (∀ y, d y ≤ 1) →
      ∫⁻ y, ∫⁻ z, {z : ℝ × R | z.1 ≤ y.1}.indicator (fun z => c y * w y.1 * d z) z ∂(ν ρ) ∂(ν ρ)
        ≤ ∫⁻ y, c y * (ENNReal.ofReal y.1 * w y.1) ∂(ν ρ) := by
    intro c d hc hd bd
    refine lintegral_mono_ae ?_
    filter_upwards [ν_mem ρ] with y hy
    have hs : MeasurableSet {z : ℝ × R | z.1 ≤ y.1} := measurableSet_le measurable_fst measurable_const
    rw [lintegral_indicator hs, lintegral_const_mul _ hd]
    calc c y * w y.1 * ∫⁻ z in {z : ℝ × R | z.1 ≤ y.1}, d z ∂(ν ρ)
        ≤ c y * w y.1 * ∫⁻ z in {z : ℝ × R | z.1 ≤ y.1}, 1 ∂(ν ρ) := by
          gcongr with z; exact bd z
      _ = c y * (ENNReal.ofReal y.1 * w y.1) := by
          rw [setLIntegral_one, ν_fst_le' ρ hy.1.le hy.2.le]; ring
  have m : ∀ (c d : ℝ × R → ℝ≥0∞), Measurable c → Measurable d →
      Measurable (fun a : (ℝ × R) × (ℝ × R) =>
        {z : ℝ × R | z.1 ≤ a.1.1}.indicator (fun z => c a.1 * w a.1.1 * d z) a.2) := by
    intro c d hc hd
    have e : (fun a : (ℝ × R) × (ℝ × R) =>
        {z : ℝ × R | z.1 ≤ a.1.1}.indicator (fun z => c a.1 * w a.1.1 * d z) a.2)
        = {a : (ℝ × R) × (ℝ × R) | a.2.1 ≤ a.1.1}.indicator
          (fun a => c a.1 * w a.1.1 * d a.2) := rfl
    rw [e]
    exact (((hc.comp measurable_fst).mul (hw.comp (measurable_fst.comp measurable_fst))).mul
      (hd.comp measurable_snd)).indicator (measurableSet_le
        (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst))
  have A := half c₁ c₂ h1 h2 b2
  have B := half c₂ c₁ h2 h1 b1
  have m12 := m c₁ c₂ h1 h2
  have m21 := m c₂ c₁ h2 h1
  have sw : ∫⁻ y, ∫⁻ z, {z : ℝ × R | z.1 ≤ y.1}.indicator (fun z => c₂ y * w y.1 * c₁ z) z
      ∂(ν ρ) ∂(ν ρ) = ∫⁻ y, ∫⁻ z, {y : ℝ × R | y.1 ≤ z.1}.indicator
        (fun _ => c₂ z * w z.1 * c₁ y) y ∂(ν ρ) ∂(ν ρ) := by
    rw [lintegral_lintegral_swap m21.aemeasurable]
    rfl
  rw [sw] at B
  refine le_trans ?_ (add_le_add A B)
  have i1 : Measurable (fun y : ℝ × R => ∫⁻ z, {z : ℝ × R | z.1 ≤ y.1}.indicator
      (fun z => c₁ y * w y.1 * c₂ z) z ∂(ν ρ)) := Measurable.lintegral_prod_right' (ν := ν ρ) m12
  rw [← lintegral_add_left i1]
  refine lintegral_mono (fun y => ?_)
  have i2 : Measurable (fun z : ℝ × R => {z : ℝ × R | z.1 ≤ y.1}.indicator
      (fun z => c₁ y * w y.1 * c₂ z) z) := m12.comp (measurable_prodMk_left (x := y))
  rw [← lintegral_add_left i2]
  refine lintegral_mono (fun z => ?_)
  rcases le_total z.1 y.1 with h | h
  · refine le_trans (le_of_eq ?_) le_self_add
    rw [indicator_of_mem (show z ∈ {z : ℝ × R | z.1 ≤ y.1} from h), max_eq_left h]; ring
  · refine le_trans (le_of_eq ?_) le_add_self
    rw [indicator_of_mem (show y ∈ {y : ℝ × R | y.1 ≤ z.1} from h), max_eq_right h]; ring

/-- `E[w(max of two types)] = 2 E[t w(t)]`. -/
lemma pair_all :
    ∫⁻ y, ∫⁻ z, w (max y.1 z.1) ∂(ν ρ) ∂(ν ρ)
      = 2 * ∫⁻ y, ENNReal.ofReal y.1 * w y.1 ∂(ν ρ) := by
  have m1 : Measurable (fun a : (ℝ × R) × (ℝ × R) =>
      {a : (ℝ × R) × (ℝ × R) | a.2.1 < a.1.1}.indicator (fun a => w a.1.1) a) :=
    (hw.comp (measurable_fst.comp measurable_fst)).indicator (measurableSet_lt
      (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst))
  have m2 : Measurable (fun a : (ℝ × R) × (ℝ × R) =>
      {a : (ℝ × R) × (ℝ × R) | a.1.1 < a.2.1}.indicator (fun a => w a.2.1) a) :=
    (hw.comp (measurable_fst.comp measurable_snd)).indicator (measurableSet_lt
      (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd))
  have V : ∫⁻ y, ∫⁻ z, {a : (ℝ × R) × (ℝ × R) | a.2.1 < a.1.1}.indicator (fun a => w a.1.1) (y, z)
      ∂(ν ρ) ∂(ν ρ) = ∫⁻ y, ENNReal.ofReal y.1 * w y.1 ∂(ν ρ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ν_mem ρ] with y hy
    have hs : MeasurableSet {z : ℝ × R | z.1 < y.1} := measurableSet_lt measurable_fst measurable_const
    have e : (fun z => {a : (ℝ × R) × (ℝ × R) | a.2.1 < a.1.1}.indicator (fun a => w a.1.1) (y, z))
        = {z : ℝ × R | z.1 < y.1}.indicator (fun _ => w y.1) := rfl
    rw [e, lintegral_indicator_const hs, ν_lt ρ hy.2.le, mul_comm]
  have V2 : ∫⁻ y, ∫⁻ z, {a : (ℝ × R) × (ℝ × R) | a.1.1 < a.2.1}.indicator (fun a => w a.2.1) (y, z)
      ∂(ν ρ) ∂(ν ρ) = ∫⁻ y, ENNReal.ofReal y.1 * w y.1 ∂(ν ρ) := by
    rw [lintegral_lintegral_swap m2.aemeasurable, ← V]
    rfl
  rw [two_mul]
  conv_rhs => arg 1; rw [← V]
  conv_rhs => arg 2; rw [← V2]
  rw [← lintegral_add_left (Measurable.lintegral_prod_right' (ν := ν ρ) m1)]
  refine lintegral_congr (fun y => ?_)
  have i1 : Measurable (fun z => {a : (ℝ × R) × (ℝ × R) | a.2.1 < a.1.1}.indicator
      (fun a => w a.1.1) (y, z)) := m1.comp (measurable_prodMk_left (x := y))
  rw [← lintegral_add_left i1]
  refine lintegral_congr_ae ?_
  filter_upwards [ν_ne ρ y.1] with z hz
  rcases lt_or_gt_of_ne hz with h | h
  · rw [indicator_of_mem (show (y, z) ∈ {a : (ℝ × R) × (ℝ × R) | a.2.1 < a.1.1} from h),
      indicator_of_notMem (show (y, z) ∉ {a : (ℝ × R) × (ℝ × R) | a.1.1 < a.2.1} from
        not_lt.2 h.le), add_zero, max_eq_left h.le]
  · rw [indicator_of_notMem (show (y, z) ∉ {a : (ℝ × R) × (ℝ × R) | a.2.1 < a.1.1} from
        not_lt.2 h.le), indicator_of_mem (show (y, z) ∈ {a : (ℝ × R) × (ℝ × R) | a.1.1 < a.2.1}
        from h), zero_add, max_eq_right h.le]
end pair

lemma π_two (f : (ℝ × R) → (ℝ × R) → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    ∫⁻ x, f (x 0) (x 1) ∂(π ρ 1) = ∫⁻ y, ∫⁻ z, f y z ∂(ν ρ) ∂(ν ρ) := by
  have h := (measurePreserving_finTwoArrow (ν ρ)).lintegral_comp hf
  rw [lintegral_prod _ hf.aemeasurable] at h
  exact h

variable (G : Play 1 S R)

/-- Largest of the two types. -/
def tmx (ω : S × (Fin 2 → ℝ × R)) : ℝ := max (ω.2 0).1 (ω.2 1).1

lemma am (i : Fin 2) : Measurable (fun ω : S × (Fin 2 → ℝ × R) => (ω.2 i).1) :=
  measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
lemma tmx_m : Measurable (tmx : S × (Fin 2 → ℝ × R) → ℝ) := (am 0).max (am 1)

/-- `Σ E[b_j t_j w(t_j)] ≤ E[p w(t_max)]`. -/
lemma key (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hT : ∫⁻ y, ENNReal.ofReal y.1 * w y.1 ∂(ν ρ) ≠ ∞) :
    ∑ j, ∫⁻ ω, (ENNReal.ofReal (ω.2 j).1 * w (ω.2 j).1) * ENNReal.ofReal (G.b j ω) ∂(μ σ ρ 1)
      ≤ ∫⁻ ω, w (tmx ω) * ENNReal.ofReal (G.p ω) ∂(μ σ ρ 1) := by
  have hwj : ∀ j : Fin 2, Measurable (fun ω : S × (Fin 2 → ℝ × R) =>
      ENNReal.ofReal (ω.2 j).1 * w (ω.2 j).1) :=
    fun j => (am j).ennreal_ofReal.mul (hw.comp (am j))
  have hwm : Measurable (fun ω : S × (Fin 2 → ℝ × R) => w (tmx ω)) := hw.comp tmx_m
  have htop := layer σ ρ G.p G.pm _ hwm
  have hbot := fun j => layer σ ρ (G.b j) (G.bm j) _ (hwj j)
  simp only [← (hbot _).2, ← htop.2]
  rw [← lintegral_finsetSum _ (fun j _ => (hbot j).1)]
  refine lintegral_mono (fun sz => ?_)
  obtain ⟨s, z⟩ := sz
  simp only
  set T := ∫⁻ y, ENNReal.ofReal y.1 * w y.1 ∂(ν ρ) with hTd
  set g : ℝ × R → ℝ≥0∞ := fun y => ENNReal.ofReal y.1 * w y.1 with hg
  have gm : Measurable g := measurable_fst.ennreal_ofReal.mul (hw.comp measurable_fst)
  have hBm : ∀ j, Measurable (fun y : ℝ × R => G.B j (s, y)) :=
    fun j => (G.hBm j).comp measurable_prodMk_left
  set Lo : Fin 2 → Set (ℝ × R) := fun j => {y | G.B j (s, y) < z} with hLo
  have Lm : ∀ j, MeasurableSet (Lo j) := fun j => measurableSet_lt (hBm j) measurable_const
  set c : Fin 2 → ℝ × R → ℝ≥0∞ := fun j => (Lo j).indicator 1 with hc
  have cm : ∀ j, Measurable (c j) := fun j => measurable_one.indicator (Lm j)
  have c1 : ∀ j y, c j y ≤ 1 := fun j y => indicator_le_self' (fun _ _ => zero_le) y
  set C : Fin 2 → ℝ≥0∞ := fun j => ∫⁻ y, c j y * g y ∂(ν ρ) with hC
  set D : Fin 2 → ℝ≥0∞ := fun j => ∫⁻ y, (Lo j)ᶜ.indicator g y ∂(ν ρ) with hD
  have CD : ∀ j, D j + C j = T := by
    intro j
    rw [hD, hC, hTd]; simp only
    rw [← lintegral_add_left (gm.indicator (Lm j).compl)]
    refine lintegral_congr (fun y => ?_)
    by_cases h : y ∈ Lo j
    · simp [hc, h, hg]
    · simp [hc, h, hg]
  have lhs : ∀ j : Fin 2, (∫⁻ x, {x : Fin 2 → ℝ × R | z ≤ G.b j (s, x)}.indicator
      (fun x => ENNReal.ofReal (x j).1 * w (x j).1) x ∂(π ρ 1)) = D j := by
    intro j
    rw [hD]; simp only
    rw [← (measurePreserving_eval (fun _ : Fin 2 => ν ρ) j).lintegral_comp
      (gm.indicator (Lm j).compl), π]
    refine lintegral_congr (fun x => ?_)
    by_cases h : z ≤ G.B j (s, x j)
    · rw [indicator_of_mem (show x ∈ {x : Fin 2 → ℝ × R | z ≤ G.b j (s, x)} from h),
        indicator_of_mem (show Function.eval j x ∈ (Lo j)ᶜ from not_lt.2 h)]
    · rw [indicator_of_notMem (show x ∉ {x : Fin 2 → ℝ × R | z ≤ G.b j (s, x)} from h),
        indicator_of_notMem (show Function.eval j x ∉ (Lo j)ᶜ from fun h' => h' (not_le.1 h))]
  simp only [lhs]
  rw [Fin.sum_univ_two]
  set W2 : (ℝ × R) → (ℝ × R) → ℝ≥0∞ := fun y y' => w (max y.1 y'.1) with hW2
  have W2m : Measurable (Function.uncurry W2) :=
    hw.comp ((measurable_fst.comp measurable_fst).max (measurable_fst.comp measurable_snd))
  set E : ℝ≥0∞ := ∫⁻ y, ∫⁻ y', c 0 y * c 1 y' * w (max y.1 y'.1) ∂(ν ρ) ∂(ν ρ) with hE
  set P : (ℝ × R) → (ℝ × R) → ℝ≥0∞ := fun y y' => (1 - c 0 y * c 1 y') * W2 y y' with hP
  have cc : Measurable (Function.uncurry fun y y' : ℝ × R => c 0 y * c 1 y') :=
    ((cm 0).comp measurable_fst).mul ((cm 1).comp measurable_snd)
  have Pm : Measurable (Function.uncurry P) := (measurable_const.sub cc).mul W2m
  have rhs : (∫⁻ x, {x : Fin 2 → ℝ × R | z ≤ G.p (s, x)}.indicator
      (fun x => w (tmx (s, x))) x ∂(π ρ 1)) = ∫⁻ y, ∫⁻ y', P y y' ∂(ν ρ) ∂(ν ρ) := by
    rw [← π_two ρ P Pm]
    refine lintegral_congr (fun x => ?_)
    have hp : z ≤ G.p (s, x) ↔ ¬ (x 0 ∈ Lo 0 ∧ x 1 ∈ Lo 1) := by
      have : G.p (s, x) = max (G.B 0 (s, x 0)) (G.B 1 (s, x 1)) := by
        refine le_antisymm (Finset.sup'_le _ _ (fun i _ => ?_))
          (max_le (G.b_le_p 0 (s, x)) (G.b_le_p 1 (s, x)))
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      rw [this, le_max_iff]
      simp only [hLo, mem_setOf_eq, not_and_or, not_lt]
    by_cases h : x 0 ∈ Lo 0 ∧ x 1 ∈ Lo 1
    · rw [indicator_of_notMem (show x ∉ {x : Fin 2 → ℝ × R | z ≤ G.p (s, x)} from
        fun h' => (hp.1 h') h)]
      simp [hP, hc, h.1, h.2]
    · rw [indicator_of_mem (show x ∈ {x : Fin 2 → ℝ × R | z ≤ G.p (s, x)} from hp.2 h)]
      have : c 0 (x 0) * c 1 (x 1) = 0 := by
        rcases not_and_or.1 h with h' | h' <;> simp [hc, h']
      simp only [hP, this, tsub_zero, one_mul]
      rfl
  rw [rhs]
  have PE : ∫⁻ y, ∫⁻ y', P y y' ∂(ν ρ) ∂(ν ρ) + E = 2 * T := by
    have mm : Measurable (fun y => ∫⁻ y', P y y' ∂(ν ρ)) := Pm.lintegral_prod_right'
    rw [hTd, ← pair_all ρ w hw, hE, ← lintegral_add_left mm]
    refine lintegral_congr (fun y => ?_)
    have i1 : Measurable (fun y' => P y y') := Pm.comp (measurable_prodMk_left (x := y))
    rw [← lintegral_add_left i1]
    refine lintegral_congr (fun y' => ?_)
    have : c 0 y * c 1 y' ≤ 1 := mul_le_one' (c1 0 y) (c1 1 y')
    simp only [hP, hW2]
    rw [← add_mul, tsub_add_cancel_of_le this, one_mul]
  have EC : E ≤ C 0 + C 1 := pair_le ρ w hw (c 0) (c 1) (cm 0) (cm 1) (c1 0) (c1 1)
  have CT : ∀ j, C j ≤ T := fun j => CD j ▸ le_add_self
  have Ef : E ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ne_top_of_le_ne_top hT (CT 0), ne_top_of_le_ne_top hT (CT 1)⟩) EC
  refine ENNReal.le_of_add_le_add_right Ef ?_
  rw [PE, two_mul]
  conv_rhs => arg 1; rw [← CD 0]
  conv_rhs => arg 2; rw [← CD 1]
  calc D 0 + D 1 + E ≤ D 0 + D 1 + (C 0 + C 1) := by gcongr
    _ = D 0 + C 0 + (D 1 + C 1) := by ring

/-! ## The regret condition -/

/-- Probability that the rival of `i` bids below `d`. -/
noncomputable def H (i : Fin 2) (d : ℝ) : ℝ := (μ σ ρ 1).real {ω | G.b i.rev ω < d}

lemma H_mono (i : Fin 2) : Monotone (H σ ρ G i) := fun a b hab =>
  measureReal_mono (fun ω (h : G.b i.rev ω < a) => lt_of_lt_of_le h hab)
lemma H0 (i d) : 0 ≤ H σ ρ G i d := measureReal_nonneg
lemma H1 (i d) : H σ ρ G i d ≤ 1 := measureReal_le_one

/-- `r i t` bounds the regret of bidder `i` with type `t` against the bids `β(s) = s/2`, `s ≤ t`. -/
def Regret (r : Fin 2 → ℝ → ℝ) : Prop :=
  ∀ i, ∀ᵐ t ∂τ, ∀ s ∈ Ioc (0:ℝ) t,
    ENNReal.ofReal ((t - s/2) * H σ ρ G i (s/2)) + G.Pay σ ρ i t
      ≤ ENNReal.ofReal t * G.W σ ρ i t + ENNReal.ofReal (r i t)

/-- Weighted regret `Σ_i ∫ r_i(t)/t dt`. -/
noncomputable def wreg (r : Fin 2 → ℝ → ℝ) : ℝ≥0∞ := ∑ i, ∫⁻ t, ENNReal.ofReal (r i t / t) ∂τ

/-- The distance to the equilibrium `t ↦ t/2`. -/
noncomputable def dist2 : ℝ≥0∞ :=
  ∑ i, ∫⁻ ω, ENNReal.ofReal ((min (G.b i ω) (1/2) - (ω.2 i).1 / 2)^2) ∂(μ σ ρ 1)

/-- Bregman distance of `Φ`, `Φ' y = min (2y) 1`, at `(m, a/2)`. -/
noncomputable def breg (m a : ℝ) : ℝ := (min m (1/2) - a/2)^2 + max (m - 1/2) 0 * (1 - a)
noncomputable def Qt : ℝ≥0∞ :=
  ∑ i, ∫⁻ ω, ENNReal.ofReal (breg (G.b i ω) (ω.2 i).1) ∂(μ σ ρ 1)
/-- `E[p (1/t_w - 1/t_max)]`. -/
noncomputable def D1 : ℝ≥0∞ :=
  ∫⁻ ω, ∑ i, ENNReal.ofReal (G.q i ω * G.p ω * ((ω.2 i).1⁻¹ - (tmx ω)⁻¹)) ∂(μ σ ρ 1)
/-- `E[t_max - t_w]`. -/
noncomputable def Tm : ℝ≥0∞ :=
  ∫⁻ ω, ∑ i, ENNReal.ofReal (G.q i ω * (tmx ω - (ω.2 i).1)) ∂(μ σ ρ 1)
/-- Overshoot `Σ E (b_i - 1/2)⁺`. -/
noncomputable def D4 : ℝ≥0∞ := ∑ i, ∫⁻ ω, ENNReal.ofReal (G.b i ω - 1/2) ∂(μ σ ρ 1)

/-! ## Elementary integrals -/

lemma lint_τ {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ f t) :
    ∫⁻ t, ENNReal.ofReal (f t) ∂τ = ENNReal.ofReal (∫ t in (0:ℝ)..1, f t) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  unfold τ
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  exact (ae_restrict_mem measurableSet_Ioo).mono h0

lemma lint_type (i : Fin 2) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g (ω.2 i).1 ∂(μ σ ρ 1) = ∫⁻ t, g t ∂τ := by
  have h := fubini_type σ ρ i (fun _ => 1) measurable_const g hg
  simpa using h

lemma type_ae : ∀ᵐ ω ∂(μ σ ρ 1), ∀ i : Fin 2, (ω.2 i).1 ∈ Ioo (0:ℝ) 1 :=
  types_ae_μ σ ρ

lemma lint_tmx : ∫⁻ ω, ENNReal.ofReal (tmx ω) ∂(μ σ ρ 1) = ENNReal.ofReal (2/3) := by
  have m2 : Measurable (Function.uncurry fun y y' : ℝ × R => ENNReal.ofReal (max y.1 y'.1)) :=
    ((measurable_fst.comp measurable_fst).max (measurable_fst.comp measurable_snd)).ennreal_ofReal
  have h1 : ∫⁻ ω, ENNReal.ofReal (tmx ω) ∂(μ σ ρ 1)
      = ∫⁻ x, ENNReal.ofReal (max (x 0).1 (x 1).1) ∂(π ρ 1) := by
    rw [μ, lintegral_prod (fun ω : S × (Fin 2 → ℝ × R) => ENNReal.ofReal (tmx ω))
      tmx_m.ennreal_ofReal.aemeasurable]
    simp [tmx]
  rw [h1, π_two ρ (fun y y' => ENNReal.ofReal (max y.1 y'.1)) m2,
    pair_all ρ (fun t => ENNReal.ofReal t) ENNReal.measurable_ofReal]
  have h2 : ∫⁻ y, ENNReal.ofReal y.1 * ENNReal.ofReal y.1 ∂(ν ρ) = ENNReal.ofReal (1/3) := by
    have hp : MeasurePreserving Prod.fst (ν ρ) τ := by unfold ν; exact measurePreserving_fst
    rw [hp.lintegral_comp (f := fun t => ENNReal.ofReal t * ENNReal.ofReal t)
      (ENNReal.measurable_ofReal.mul ENNReal.measurable_ofReal)]
    have : ∫⁻ t, ENNReal.ofReal t * ENNReal.ofReal t ∂τ = ∫⁻ t, ENNReal.ofReal (t^2) ∂τ := by
      refine lintegral_congr_ae ?_
      filter_upwards [τ_ae_mem] with t ht
      rw [← ENNReal.ofReal_mul ht.1.le, sq]
    rw [this, lint_τ (by fun_prop) (fun t _ => sq_nonneg t), integral_pow]
    norm_num
  rw [h2, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-! ## Theorem 1 -/

lemma breg_id {m a : ℝ} :
    breg m a + a * m = (min m (1/2))^2 + max (m - 1/2) 0 + a^2/4 := by
  unfold breg
  rcases le_total m (1/2) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

lemma breg_nonneg {m a : ℝ} (ha : a ≤ 1) : 0 ≤ breg m a :=
  add_nonneg (sq_nonneg _) (mul_nonneg (le_max_right _ _) (by linarith))

/-- Pointwise: `Φ(m) + ∫₀¹ (t/2) 1{2m < t} dt = 1/4 + (m - 1/2)⁺`. -/
lemma phi_pt {m : ℝ} (hm : 0 ≤ m) :
    ENNReal.ofReal ((min m (1/2))^2 + max (m - 1/2) 0)
      + ∫⁻ t, (Ioi (2*m)).indicator (fun t => ENNReal.ofReal (t/2)) t ∂τ
      = ENNReal.ofReal (1/4) + ENNReal.ofReal (m - 1/2) := by
  have h2 : ∫⁻ t, (Ioi (2*m)).indicator (fun t => ENNReal.ofReal (t/2)) t ∂τ
      = ENNReal.ofReal (1/4 - (min m (1/2))^2) := by
    rw [lintegral_indicator measurableSet_Ioi, τ, Measure.restrict_restrict measurableSet_Ioi]
    have e : Ioi (2*m) ∩ Ioo (0:ℝ) 1 = Ioo (2 * min m (1/2)) 1 := by
      ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      rcases le_total m (1/2) with h | h
      · rw [min_eq_left h]
        exact ⟨fun x => ⟨x.1, x.2.2⟩, fun x => ⟨x.1, by linarith [x.1], x.2⟩⟩
      · rw [min_eq_right h]
        constructor
        · rintro ⟨x1, _, x2⟩; exact absurd x2 (by push Not; linarith)
        · rintro ⟨x1, x2⟩; exact absurd x2 (by push Not; linarith)
    have hc0 : 0 ≤ min m (1/2) := le_min hm (by norm_num)
    have hc1 : min m (1/2) ≤ 1/2 := min_le_right _ _
    rw [e, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_div, integral_id]
      congr 1; ring
    · exact (show Continuous fun t : ℝ => t/2 by fun_prop).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      show (0:ℝ) ≤ t/2
      linarith [ht.1]
  have hc0 : 0 ≤ min m (1/2) := le_min hm (by norm_num)
  have hc1 : min m (1/2) ≤ 1/2 := min_le_right _ _
  have hs : (min m (1/2))^2 ≤ 1/4 := by nlinarith
  rw [h2, ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (le_max_right _ _)) (by linarith)]
  have e : (min m (1/2))^2 + max (m - 1/2) 0 + (1/4 - (min m (1/2))^2) = 1/4 + max (m-1/2) 0 := by
    ring
  rw [e, ENNReal.ofReal_add (by norm_num) (le_max_right _ _)]
  congr 1
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
  exact max_eq_left zero_le

lemma sum_rev (f : Fin 2 → ℝ≥0∞) : ∑ i : Fin 2, f i.rev = ∑ i, f i := by
  simp [Fin.sum_univ_two, add_comm]

/-- **Theorem 1** (two bidders, uniform values), with the slack `X` of the regret condition:
`Q + D1 + ∫r ≤ ρ + E(t_max - t_w)`, the overshoot is at most `ρ`, `D1 ≤ ρ`, and
`x_i(t) = u_i(t) + r_i(t) - (t/2) H_i(t/2)` has `Σ ∫ x_i/t ≤ ρ`. -/
theorem master (r : Fin 2 → ℝ → ℝ) (rm : ∀ i, Measurable (r i)) (r0 : ∀ i t, 0 ≤ r i t)
    (hR : Regret σ ρ G r) (hρ : wreg r ≠ ∞) :
    Qt σ ρ G + D1 σ ρ G ≤ wreg r + Tm σ ρ G ∧ D4 σ ρ G ≤ wreg r ∧ D1 σ ρ G ≤ wreg r ∧
    ∑ i, ∫⁻ t, ENNReal.ofReal ((t * (G.W σ ρ i t).toReal - (G.Pay σ ρ i t).toReal + r i t
      - t/2 * H σ ρ G i (t/2)) / t) ∂τ ≤ wreg r := by
  set x : Fin 2 → ℝ → ℝ := fun i t => t * (G.W σ ρ i t).toReal - (G.Pay σ ρ i t).toReal + r i t
      - t/2 * H σ ρ G i (t/2) with hx
  have Hm : ∀ i, Measurable (fun t : ℝ => H σ ρ G i (t/2)) := fun i =>
    (H_mono σ ρ G i).measurable.comp (measurable_id.div_const 2)
  have xm : ∀ i, Measurable (x i) := fun i =>
    (((measurable_id.mul (G.W_meas σ ρ i).ennreal_toReal).sub
      (G.Pay_meas σ ρ i).ennreal_toReal).add (rm i)).sub ((measurable_id.div_const 2).mul (Hm i))
  have pt : ∀ i, ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1 ∧ 0 ≤ x i t ∧
      G.W σ ρ i t = ENNReal.ofReal (G.W σ ρ i t).toReal ∧
      G.Pay σ ρ i t = ENNReal.ofReal (G.Pay σ ρ i t).toReal := by
    intro i
    filter_upwards [hR i, τ_ae_mem] with t ht hI
    have hW : G.W σ ρ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t)
    have h := ht t ⟨hI.1, le_rfl⟩
    have fin : ENNReal.ofReal t * G.W σ ρ i t + ENNReal.ofReal (r i t) ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW, ENNReal.ofReal_ne_top⟩
    have hP : G.Pay σ ρ i t ≠ ∞ := ne_top_of_le_ne_top fin (le_trans le_add_self h)
    refine ⟨hI, ?_, (ENNReal.ofReal_toReal hW).symm, (ENNReal.ofReal_toReal hP).symm⟩
    have := ENNReal.toReal_mono fin h
    have h0 : 0 ≤ (t - t/2) * H σ ρ G i (t/2) := mul_nonneg (by linarith [hI.1]) (H0 _ _ _ _ _)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hP, ENNReal.toReal_ofReal h0,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hI.1.le, ENNReal.toReal_ofReal (r0 i t)] at this
    simp only [hx]; linarith
  have qm : ∀ i, Measurable (fun ω => ENNReal.ofReal (G.q i ω)) := fun i =>
    (G.hqm i).ennreal_ofReal
  have bm : ∀ i, Measurable (fun ω => ENNReal.ofReal (G.b i ω)) := fun i =>
    (G.bm i).ennreal_ofReal
  have qbm : ∀ i, Measurable (fun ω => ENNReal.ofReal (G.q i ω * G.b i ω)) := fun i =>
    ((G.hqm i).mul (G.bm i)).ennreal_ofReal
  have sumq : ∀ ω, ∑ i, ENNReal.ofReal (G.q i ω) = 1 := fun ω => by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => G.hq0 i ω), G.hq1, ENNReal.ofReal_one]
  -- integrals against the type of bidder i
  have fW : ∀ (i : Fin 2) (g : ℝ → ℝ≥0∞), Measurable g →
      ∫⁻ ω, ENNReal.ofReal (G.q i ω) * g (ω.2 i).1 ∂(μ σ ρ 1) = ∫⁻ t, g t * G.W σ ρ i t ∂τ :=
    fun i g hg => fubini_type σ ρ i _ (qm i) g hg
  have fP : ∀ (i : Fin 2) (g : ℝ → ℝ≥0∞), Measurable g →
      ∫⁻ ω, ENNReal.ofReal (G.q i ω * G.b i ω) * g (ω.2 i).1 ∂(μ σ ρ 1)
        = ∫⁻ t, g t * G.Pay σ ρ i t ∂τ :=
    fun i g hg => fubini_type σ ρ i _ (qbm i) g hg
  set X := ∑ i, ∫⁻ t, ENNReal.ofReal (x i t / t) ∂τ with hXd
  set Xs := ∑ i, ∫⁻ t, ENNReal.ofReal (x i t) ∂τ with hXsd
  set Rs := ∑ i, ∫⁻ t, ENNReal.ofReal (r i t) ∂τ with hRsd
  set K1 := ∑ i, ∫⁻ t, ENNReal.ofReal t⁻¹ * G.Pay σ ρ i t ∂τ with hK1d
  set K2 := ∫⁻ ω, ENNReal.ofReal (tmx ω)⁻¹ * ENNReal.ofReal (G.p ω) ∂(μ σ ρ 1) with hK2d
  set Gs := ∑ i : Fin 2, ∫⁻ ω, ENNReal.ofReal (1/2 - G.b i ω) ∂(μ σ ρ 1) with hGsd
  set B := ∑ i, ∫⁻ ω, ENNReal.ofReal (G.b i ω) ∂(μ σ ρ 1) with hBd
  set Bc := ∑ i, ∫⁻ ω, ENNReal.ofReal (1 - (ω.2 i).1) * ENNReal.ofReal (G.b i ω) ∂(μ σ ρ 1) with hBcd
  set Tb := ∑ i, ∫⁻ ω, ENNReal.ofReal ((ω.2 i).1 * G.b i ω) ∂(μ σ ρ 1) with hTbd
  set Ep := ∑ i, ∫⁻ t, G.Pay σ ρ i t ∂τ with hEpd
  set Tw := ∑ i, ∫⁻ t, ENNReal.ofReal t * G.W σ ρ i t ∂τ with hTwd
  set Ts := ∑ i, ∫⁻ t, ENNReal.ofReal (t/2 * H σ ρ G i (t/2)) ∂τ with hTsd
  set Ph := ∑ i : Fin 2, ∫⁻ ω, ENNReal.ofReal ((min (G.b i ω) (1/2))^2 + max (G.b i ω - 1/2) 0)
    ∂(μ σ ρ 1) with hPhd
  have am' : ∀ i : Fin 2, Measurable (fun ω : S × (Fin 2 → ℝ × R) => (ω.2 i).1) := fun i => am i
  -- G-terms through the rival's bid
  have half : ∀ i : Fin 2, ∫⁻ t, ENNReal.ofReal (H σ ρ G i (t/2) / 2) ∂τ
      = ∫⁻ ω, ENNReal.ofReal (1/2 - G.b i.rev ω) ∂(μ σ ρ 1) := by
    intro i
    have hs : MeasurableSet {a : ℝ × (S × (Fin 2 → ℝ × R)) | G.b i.rev a.2 < a.1/2} :=
      measurableSet_lt ((G.bm _).comp measurable_snd) (measurable_fst.div_const 2)
    have e1 : ∀ t, ENNReal.ofReal (H σ ρ G i (t/2) / 2)
        = ∫⁻ ω, ENNReal.ofReal (1/2) * {a : ℝ × (S × (Fin 2 → ℝ × R)) | G.b i.rev a.2 < a.1/2}.indicator
            1 (t, ω) ∂(μ σ ρ 1) := by
      intro t
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have : ∫⁻ ω, {a : ℝ × (S × (Fin 2 → ℝ × R)) | G.b i.rev a.2 < a.1/2}.indicator 1 (t, ω)
          ∂(μ σ ρ 1) = (μ σ ρ 1) {ω | G.b i.rev ω < t/2} :=
        lintegral_indicator_one (measurableSet_lt (G.bm _) measurable_const)
      rw [this, H, div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), ofReal_measureReal, one_div]
    simp only [e1]
    have m : Measurable (Function.uncurry fun (t : ℝ) (ω : S × (Fin 2 → ℝ × R)) =>
        ENNReal.ofReal (1/2) * {a : ℝ × (S × (Fin 2 → ℝ × R)) | G.b i.rev a.2 < a.1/2}.indicator
          1 (t, ω)) := (measurable_one.indicator hs).const_mul _
    rw [lintegral_lintegral_swap m.aemeasurable]
    refine lintegral_congr (fun ω => ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have e2 : (fun t : ℝ => {a : ℝ × (S × (Fin 2 → ℝ × R)) | G.b i.rev a.2 < a.1/2}.indicator
        (1 : ℝ × (S × (Fin 2 → ℝ × R)) → ℝ≥0∞) (t, ω)) = (Ioi (2 * G.b i.rev ω)).indicator 1 := by
      funext t
      by_cases h : G.b i.rev ω < t/2
      · rw [indicator_of_mem (show (t,ω) ∈ {a : ℝ × (S × (Fin 2 → ℝ × R)) | G.b i.rev a.2 < a.1/2} from h),
          indicator_of_mem (show t ∈ Ioi (2 * G.b i.rev ω) by rw [mem_Ioi]; linarith)]
        rfl
      · rw [indicator_of_notMem (show (t,ω) ∉ {a : ℝ × (S × (Fin 2 → ℝ × R)) | G.b i.rev a.2 < a.1/2} from h),
          indicator_of_notMem (show t ∉ Ioi (2 * G.b i.rev ω) by rw [mem_Ioi]; intro h'; apply h; linarith)]
    rw [e2, lintegral_indicator_one measurableSet_Ioi]
    have hb := G.b0 i.rev ω
    have e3 : τ (Ioi (2 * G.b i.rev ω)) = ENNReal.ofReal (1 - 2 * G.b i.rev ω) := by
      unfold τ
      rw [Measure.restrict_apply measurableSet_Ioi]
      have : Ioi (2 * G.b i.rev ω) ∩ Ioo (0:ℝ) 1 = Ioo (2 * G.b i.rev ω) 1 := by
        ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩
      rw [this, Real.volume_Ioo]
    rw [e3, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  -- E1
  have E1 : X + K1 + Gs = 1 + wreg r := by
    have s1 : (1:ℝ≥0∞) = ∑ i, ∫⁻ t, G.W σ ρ i t ∂τ := by
      have : ∀ i, ∫⁻ t, G.W σ ρ i t ∂τ = ∫⁻ ω, ENNReal.ofReal (G.q i ω) ∂(μ σ ρ 1) := by
        intro i
        have := fW i (fun _ => 1) measurable_const
        simpa using this.symm
      simp only [this]
      rw [← lintegral_finsetSum _ (fun i _ => qm i)]
      simp [sumq]
    have s2 : Gs = ∑ i, ∫⁻ t, ENNReal.ofReal (H σ ρ G i (t/2) / 2) ∂τ := by
      simp only [half, hGsd]
      exact (sum_rev (fun i => ∫⁻ ω, ENNReal.ofReal (1/2 - G.b i ω) ∂(μ σ ρ 1))).symm
    rw [hXd, hK1d, s2, s1, wreg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have m1 : Measurable (fun t => ENNReal.ofReal (x i t / t)) :=
      ((xm i).div measurable_id).ennreal_ofReal
    have m2 : Measurable (fun t => ENNReal.ofReal t⁻¹ * G.Pay σ ρ i t) :=
      measurable_inv.ennreal_ofReal.mul (G.Pay_meas σ ρ i)
    have m3 : Measurable (fun t => ENNReal.ofReal (H σ ρ G i (t/2) / 2)) :=
      ((Hm i).div_const 2).ennreal_ofReal
    have m12 : Measurable (fun t => ENNReal.ofReal (x i t / t)
        + ENNReal.ofReal t⁻¹ * G.Pay σ ρ i t) := m1.add m2
    rw [← lintegral_add_left m1, ← lintegral_add_left m12,
      ← lintegral_add_left (G.W_meas σ ρ i)]
    refine lintegral_congr_ae ?_
    filter_upwards [pt i] with t ⟨hI, hx0, hW, hP⟩
    have t0 := hI.1
    have P0 : 0 ≤ (G.Pay σ ρ i t).toReal := ENNReal.toReal_nonneg
    have W0 : 0 ≤ (G.W σ ρ i t).toReal := ENNReal.toReal_nonneg
    have G0 := H0 σ ρ G i (t/2)
    rw [hP, hW, ← ENNReal.ofReal_mul (inv_nonneg.2 t0.le),
      ← ENNReal.ofReal_add (div_nonneg hx0 t0.le) (mul_nonneg (inv_nonneg.2 t0.le) P0),
      ← ENNReal.ofReal_add (add_nonneg (div_nonneg hx0 t0.le)
        (mul_nonneg (inv_nonneg.2 t0.le) P0)) (div_nonneg G0 zero_le_two),
      ← ENNReal.ofReal_add W0 (div_nonneg (r0 i t) t0.le)]
    congr 1
    simp only [hx]; field_simp; ring
  -- E2
  have E2 : Gs + B = 1 + D4 σ ρ G := by
    have one : (1:ℝ≥0∞) = ∑ i : Fin 2, ∫⁻ ω, ENNReal.ofReal (1/2) ∂(μ σ ρ 1) := by
      simp only [lintegral_const, measure_univ, mul_one, Fin.sum_univ_two]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [hGsd, hBd, D4, one, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← lintegral_add_right _ (bm i), ← lintegral_add_left measurable_const]
    refine lintegral_congr (fun ω => ?_)
    have hb := G.b0 i ω
    rcases le_total (G.b i ω) (1/2) with h | h
    · rw [ENNReal.ofReal_of_nonpos (show G.b i ω - 1/2 ≤ 0 by linarith), add_zero,
        ← ENNReal.ofReal_add (by linarith) hb]
      congr 1; ring
    · rw [ENNReal.ofReal_of_nonpos (show 1/2 - G.b i ω ≤ 0 by linarith), zero_add,
        ← ENNReal.ofReal_add (by norm_num) (by linarith)]
      congr 1; ring
  -- E3
  have tmx_pos : ∀ᵐ ω ∂(μ σ ρ 1), ∀ i : Fin 2,
      0 < (ω.2 i).1 ∧ (ω.2 i).1 ≤ tmx ω ∧ tmx ω ≤ 1 := by
    filter_upwards [type_ae σ ρ] with ω h i
    refine ⟨(h i).1, ?_, max_le (h 0).2.le (h 1).2.le⟩
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have E3 : K1 = D1 σ ρ G + K2 := by
    have k1 : K1 = ∫⁻ ω, ∑ i, ENNReal.ofReal (G.q i ω * G.b i ω) * ENNReal.ofReal ((ω.2 i).1)⁻¹
        ∂(μ σ ρ 1) := by
      rw [lintegral_finsetSum _ (fun i _ => (show Measurable (fun ω => ENNReal.ofReal
        (G.q i ω * G.b i ω) * ENNReal.ofReal ((ω.2 i).1)⁻¹) from
        (qbm i).mul (am' i).inv.ennreal_ofReal))]
      exact Finset.sum_congr rfl (fun i _ => (fP i _ measurable_inv.ennreal_ofReal).symm)
    have md : Measurable (fun ω => ∑ i, ENNReal.ofReal (G.q i ω * G.p ω
        * ((ω.2 i).1⁻¹ - (tmx ω)⁻¹))) := by
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact (((G.hqm i).mul G.pm).mul ((am' i).inv.sub tmx_m.inv)).ennreal_ofReal
    rw [k1, D1, hK2d, ← lintegral_add_left md]
    refine lintegral_congr_ae ?_
    filter_upwards [tmx_pos] with ω h
    have p0 := G.p0 ω
    have e : ∀ i, ENNReal.ofReal (G.q i ω * G.b i ω) * ENNReal.ofReal ((ω.2 i).1)⁻¹
        = ENNReal.ofReal (G.q i ω * G.p ω * ((ω.2 i).1⁻¹ - (tmx ω)⁻¹))
          + ENNReal.ofReal (G.q i ω) * (ENNReal.ofReal (tmx ω)⁻¹ * ENNReal.ofReal (G.p ω)) := by
      intro i
      have q0 := G.hq0 i ω
      have t0 := (h i).1
      have M0 : 0 < tmx ω := lt_of_lt_of_le t0 (h i).2.1
      have d0 : 0 ≤ (ω.2 i).1⁻¹ - (tmx ω)⁻¹ := sub_nonneg.2 (inv_anti₀ t0 (h i).2.1)
      rw [G.q_b, ← ENNReal.ofReal_mul (mul_nonneg q0 p0),
        ← ENNReal.ofReal_mul (inv_nonneg.2 M0.le), ← ENNReal.ofReal_mul q0,
        ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg q0 p0) d0)
          (mul_nonneg q0 (mul_nonneg (inv_nonneg.2 M0.le) p0))]
      congr 1; ring
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sumq, one_mul]
  -- K and K'
  have hp1 : MeasurePreserving Prod.fst (ν ρ) τ := by unfold ν; exact measurePreserving_fst
  have KB : B ≤ K2 := by
    have T : ∫⁻ y, ENNReal.ofReal y.1 * ENNReal.ofReal y.1⁻¹ ∂(ν ρ) ≠ ∞ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      refine (lintegral_mono_ae (g := fun _ => 1) ?_).trans (by simp)
      filter_upwards [ν_mem ρ] with y hy
      rw [← ENNReal.ofReal_mul hy.1.le, mul_inv_cancel₀ hy.1.ne', ENNReal.ofReal_one]
    have := key σ ρ G (fun t => ENNReal.ofReal t⁻¹) measurable_inv.ennreal_ofReal T
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl (fun i _ => lintegral_congr_ae ?_)
    filter_upwards [tmx_pos] with ω h
    have t0 := (h i).1
    rw [← ENNReal.ofReal_mul t0.le, mul_inv_cancel₀ t0.ne', ENNReal.ofReal_one, one_mul]
  have KP : Ep + Bc ≤ K2 := by
    have T : ∫⁻ y, ENNReal.ofReal y.1 * ENNReal.ofReal (y.1⁻¹ - 1) ∂(ν ρ) ≠ ∞ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      refine (lintegral_mono_ae (g := fun _ => 1) ?_).trans (by simp)
      filter_upwards [ν_mem ρ] with y hy
      rw [← ENNReal.ofReal_mul hy.1.le, mul_sub, mul_inv_cancel₀ hy.1.ne', mul_one]
      exact ENNReal.ofReal_le_one.2 (by linarith [hy.1])
    have h := key σ ρ G (fun t => ENNReal.ofReal (t⁻¹ - 1))
      (measurable_inv.sub_const 1).ennreal_ofReal T
    have bc : Bc = ∑ i, ∫⁻ ω, (ENNReal.ofReal (ω.2 i).1 * ENNReal.ofReal ((ω.2 i).1⁻¹ - 1))
        * ENNReal.ofReal (G.b i ω) ∂(μ σ ρ 1) := by
      refine Finset.sum_congr rfl (fun i _ => lintegral_congr_ae ?_)
      filter_upwards [tmx_pos] with ω h
      have t0 := (h i).1
      rw [← ENNReal.ofReal_mul t0.le, mul_sub, mul_inv_cancel₀ t0.ne', mul_one]
    have ep : Ep = ∫⁻ ω, ENNReal.ofReal (G.p ω) ∂(μ σ ρ 1) := by
      have : ∀ i, ∫⁻ t, G.Pay σ ρ i t ∂τ = ∫⁻ ω, ENNReal.ofReal (G.q i ω * G.b i ω) ∂(μ σ ρ 1) := by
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
    rw [← lintegral_add_left mp]
    refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [tmx_pos] with ω h
    have M0 : 0 < tmx ω := lt_of_lt_of_le (h 0).1 (h 0).2.1
    have : (1:ℝ) ≤ (tmx ω)⁻¹ := one_le_inv_iff₀.2 ⟨M0, (h 0).2.2⟩
    have e : ENNReal.ofReal (tmx ω)⁻¹ = 1 + ENNReal.ofReal ((tmx ω)⁻¹ - 1) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
      congr 1; ring
    rw [e, add_mul, one_mul]
  have BT : Bc + Tb = B := by
    rw [hBcd, hTbd, hBd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have m1 : Measurable (fun ω => ENNReal.ofReal (1 - (ω.2 i).1) * ENNReal.ofReal (G.b i ω)) :=
      (measurable_const.sub (am' i)).ennreal_ofReal.mul (bm i)
    rw [← lintegral_add_left m1]
    refine lintegral_congr_ae ?_
    filter_upwards [tmx_pos] with ω h
    have t0 := (h i).1
    have t1 : (ω.2 i).1 ≤ 1 := (h i).2.1.trans (h i).2.2
    have hb := G.b0 i ω
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add
      (mul_nonneg (by linarith) hb) (mul_nonneg t0.le hb)]
    congr 1; ring
  -- E4
  have E4 : Qt σ ρ G + Tb = Ph + ENNReal.ofReal (1/6) := by
    have sq : ∀ i : Fin 2, ∫⁻ ω, ENNReal.ofReal ((ω.2 i).1^2/4) ∂(μ σ ρ 1)
        = ENNReal.ofReal (1/12) := by
      intro i
      rw [lint_type σ ρ i (fun t => ENNReal.ofReal (t^2/4))
        ((measurable_id.pow_const 2).div_const 4).ennreal_ofReal,
        lint_τ (by fun_prop) (fun t _ => by positivity), intervalIntegral.integral_div, integral_pow]
      norm_num
    have six : ENNReal.ofReal (1/6) = ∑ i : Fin 2, ∫⁻ ω, ENNReal.ofReal ((ω.2 i).1^2/4)
        ∂(μ σ ρ 1) := by
      rw [Fin.sum_univ_two, sq, sq, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [six, hTbd, hPhd, Qt, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have mq : Measurable (fun ω => ENNReal.ofReal (breg (G.b i ω) (ω.2 i).1)) := by
      unfold breg
      exact (((((G.bm i).min measurable_const).sub ((am' i).div_const 2)).pow_const 2).add
        ((((G.bm i).sub_const _).max measurable_const).mul
          (measurable_const.sub (am' i)))).ennreal_ofReal
    have mp : Measurable (fun ω => ENNReal.ofReal ((min (G.b i ω) (1/2))^2
        + max (G.b i ω - 1/2) 0)) :=
      ((((G.bm i).min measurable_const).pow_const 2).add
        (((G.bm i).sub_const _).max measurable_const)).ennreal_ofReal
    rw [← lintegral_add_left mq, ← lintegral_add_left mp]
    refine lintegral_congr_ae ?_
    filter_upwards [tmx_pos] with ω h
    have t0 := (h i).1
    have t1 : (ω.2 i).1 ≤ 1 := (h i).2.1.trans (h i).2.2
    have hb := G.b0 i ω
    rw [← ENNReal.ofReal_add (breg_nonneg t1) (mul_nonneg t0.le hb),
      ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (le_max_right _ _)) (by positivity), breg_id]
  have E4' : Ph + Ts = ENNReal.ofReal (1/2) + D4 σ ρ G := by
    have s2 : Ts = ∑ i : Fin 2, ∫⁻ ω, ∫⁻ t, (Ioi (2 * G.b i ω)).indicator
        (fun t => ENNReal.ofReal (t/2)) t ∂τ ∂(μ σ ρ 1) := by
      rw [← sum_rev (fun i => ∫⁻ ω, ∫⁻ t, (Ioi (2 * G.b i ω)).indicator
        (fun t => ENNReal.ofReal (t/2)) t ∂τ ∂(μ σ ρ 1)), hTsd]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hs : MeasurableSet {a : ℝ × (S × (Fin 2 → ℝ × R)) | G.b i.rev a.2 < a.1/2} :=
        measurableSet_lt ((G.bm _).comp measurable_snd) (measurable_fst.div_const 2)
      have m : Measurable (Function.uncurry fun (t : ℝ) (ω : S × (Fin 2 → ℝ × R)) =>
          {a : ℝ × (S × (Fin 2 → ℝ × R)) | G.b i.rev a.2 < a.1/2}.indicator
            (fun a => ENNReal.ofReal (a.1/2)) (t, ω)) :=
        (measurable_fst.div_const 2).ennreal_ofReal.indicator hs
      have e1 : ∀ t ∈ Ioo (0:ℝ) 1, ENNReal.ofReal (t/2 * H σ ρ G i (t/2))
          = ∫⁻ ω, {a : ℝ × (S × (Fin 2 → ℝ × R)) | G.b i.rev a.2 < a.1/2}.indicator
              (fun a => ENNReal.ofReal (a.1/2)) (t, ω) ∂(μ σ ρ 1) := by
        intro t ht
        have : (fun ω => {a : ℝ × (S × (Fin 2 → ℝ × R)) | G.b i.rev a.2 < a.1/2}.indicator
            (fun a => ENNReal.ofReal (a.1/2)) (t, ω))
            = {ω : S × (Fin 2 → ℝ × R) | G.b i.rev ω < t/2}.indicator
              (fun _ => ENNReal.ofReal (t/2)) := rfl
        rw [this, lintegral_indicator_const (measurableSet_lt (G.bm _) measurable_const), H,
          ENNReal.ofReal_mul (by linarith [ht.1]), ofReal_measureReal]
      rw [lintegral_congr_ae (τ_ae_mem.mono (fun t ht => e1 t ht)),
        lintegral_lintegral_swap m.aemeasurable]
      refine lintegral_congr (fun ω => lintegral_congr (fun t => ?_))
      by_cases h : G.b i.rev ω < t/2
      · rw [indicator_of_mem (show (t,ω) ∈ {a : ℝ × (S × (Fin 2 → ℝ × R)) | G.b i.rev a.2 < a.1/2} from h),
          indicator_of_mem (show t ∈ Ioi (2 * G.b i.rev ω) by rw [mem_Ioi]; linarith)]
      · rw [indicator_of_notMem (show (t,ω) ∉ {a : ℝ × (S × (Fin 2 → ℝ × R)) | G.b i.rev a.2 < a.1/2} from h),
          indicator_of_notMem (show t ∉ Ioi (2 * G.b i.rev ω) by rw [mem_Ioi]; intro h'; apply h; linarith)]
    have half' : ENNReal.ofReal (1/2)
        = ∑ i : Fin 2, ∫⁻ ω, ENNReal.ofReal (1/4) ∂(μ σ ρ 1) := by
      simp only [lintegral_const, measure_univ, mul_one, Fin.sum_univ_two]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [hPhd, s2, D4, half', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have mp : Measurable (fun ω => ENNReal.ofReal ((min (G.b i ω) (1/2))^2
        + max (G.b i ω - 1/2) 0)) :=
      ((((G.bm i).min measurable_const).pow_const 2).add
        (((G.bm i).sub_const _).max measurable_const)).ennreal_ofReal
    rw [← lintegral_add_left mp, ← lintegral_add_left measurable_const]
    exact lintegral_congr (fun ω => phi_pt (G.b0 i ω))
  -- E5
  have E5 : Ts + Ep + Xs = Tw + Rs := by
    rw [hTsd, hEpd, hXsd, hTwd, hRsd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have m1 : Measurable (fun t => ENNReal.ofReal (t/2 * H σ ρ G i (t/2))) :=
      ((measurable_id.div_const 2).mul (Hm i)).ennreal_ofReal
    have m12 : Measurable (fun t => ENNReal.ofReal (t/2 * H σ ρ G i (t/2)) + G.Pay σ ρ i t) :=
      m1.add (G.Pay_meas σ ρ i)
    have m3 : Measurable (fun t => ENNReal.ofReal t * G.W σ ρ i t) :=
      measurable_id.ennreal_ofReal.mul (G.W_meas σ ρ i)
    rw [← lintegral_add_left m1, ← lintegral_add_left m12, ← lintegral_add_left m3]
    refine lintegral_congr_ae ?_
    filter_upwards [pt i] with t ⟨hI, hx0, hW, hP⟩
    have t0 := hI.1
    have P0 : 0 ≤ (G.Pay σ ρ i t).toReal := ENNReal.toReal_nonneg
    have W0 : 0 ≤ (G.W σ ρ i t).toReal := ENNReal.toReal_nonneg
    have G0 : 0 ≤ t/2 * H σ ρ G i (t/2) := mul_nonneg (by linarith) (H0 _ _ _ _ _)
    rw [hP, hW, ← ENNReal.ofReal_mul t0.le, ← ENNReal.ofReal_add G0 P0,
      ← ENNReal.ofReal_add (add_nonneg G0 P0) hx0,
      ← ENNReal.ofReal_add (mul_nonneg t0.le W0) (r0 i t)]
    congr 1
    simp only [hx]; ring
  -- E6
  have E6 : Tw + Tm σ ρ G = ENNReal.ofReal (2/3) := by
    have tw : Tw = ∫⁻ ω, ∑ i, ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (ω.2 i).1 ∂(μ σ ρ 1) := by
      rw [lintegral_finsetSum _ (fun i _ => (show Measurable (fun ω =>
        ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (ω.2 i).1) from
        (qm i).mul (am' i).ennreal_ofReal))]
      exact Finset.sum_congr rfl (fun i _ => (fW i _ ENNReal.measurable_ofReal).symm)
    have mw : Measurable (fun ω => ∑ i, ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (ω.2 i).1) :=
      Finset.measurable_sum _ (fun i _ => (qm i).mul (am' i).ennreal_ofReal)
    rw [tw, Tm, ← lintegral_add_left mw, ← lint_tmx σ ρ]
    refine lintegral_congr_ae ?_
    filter_upwards [tmx_pos] with ω h
    have e : ∀ i, ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (ω.2 i).1
        + ENNReal.ofReal (G.q i ω * (tmx ω - (ω.2 i).1))
        = ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (tmx ω) := by
      intro i
      have q0 := G.hq0 i ω
      have t0 := (h i).1.le
      have d0 : 0 ≤ tmx ω - (ω.2 i).1 := by linarith [(h i).2.1]
      rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (mul_nonneg q0 t0) (mul_nonneg q0 d0),
        ← ENNReal.ofReal_mul q0]
      congr 1; ring
    rw [← Finset.sum_add_distrib]
    simp only [e]
    rw [← Finset.sum_mul, sumq, one_mul]
  have XsX : Xs ≤ X := by
    refine Finset.sum_le_sum (fun i _ => lintegral_mono_ae ?_)
    filter_upwards [pt i] with t ⟨hI, hx0, _⟩
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hI.1]; nlinarith [hI.2])
  have Rsρ : Rs ≤ wreg r := by
    refine Finset.sum_le_sum (fun i _ => lintegral_mono_ae ?_)
    filter_upwards [τ_ae_mem] with t hI
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hI.1]; nlinarith [hI.2, r0 i t])
  -- finiteness
  have f1 : X + K1 + Gs ≠ ∞ := E1 ▸ ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hρ⟩
  obtain ⟨f2, fGs⟩ := ENNReal.add_ne_top.1 f1
  obtain ⟨fX, fK1⟩ := ENNReal.add_ne_top.1 f2
  obtain ⟨fD1, fK2⟩ := ENNReal.add_ne_top.1 (E3 ▸ fK1)
  have fB : B ≠ ∞ := ne_top_of_le_ne_top fK2 KB
  have fD4 : D4 σ ρ G ≠ ∞ := by
    have : (1:ℝ≥0∞) + D4 σ ρ G ≠ ∞ := E2 ▸ ENNReal.add_ne_top.2 ⟨fGs, fB⟩
    exact (ENNReal.add_ne_top.1 this).2
  have fBc : Bc ≠ ∞ := ne_top_of_le_ne_top fB (BT ▸ le_self_add)
  have fTb : Tb ≠ ∞ := ne_top_of_le_ne_top fB (BT ▸ le_add_self)
  have fEp : Ep ≠ ∞ := ne_top_of_le_ne_top fK2 (le_trans le_self_add KP)
  have fXs : Xs ≠ ∞ := ne_top_of_le_ne_top fX XsX
  have fRs : Rs ≠ ∞ := ne_top_of_le_ne_top hρ Rsρ
  obtain ⟨fTw, fTm⟩ := ENNReal.add_ne_top.1 (E6 ▸ ENNReal.ofReal_ne_top)
  have fPT : Ph + Ts ≠ ∞ := E4' ▸ ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, fD4⟩
  obtain ⟨fPh, fTs⟩ := ENNReal.add_ne_top.1 fPT
  have fQT : Qt σ ρ G + Tb ≠ ∞ := E4 ▸ ENNReal.add_ne_top.2 ⟨fPh, ENNReal.ofReal_ne_top⟩
  have fQ := (ENNReal.add_ne_top.1 fQT).1
  -- real equations
  have R1 := congrArg ENNReal.toReal E1
  have R2 := congrArg ENNReal.toReal E2
  have R3 := congrArg ENNReal.toReal E3
  have R4 := congrArg ENNReal.toReal E4
  have R4' := congrArg ENNReal.toReal E4'
  have R5 := congrArg ENNReal.toReal E5
  have R6 := congrArg ENNReal.toReal E6
  have RB := ENNReal.toReal_mono fK2 KB
  have RP := ENNReal.toReal_mono fK2 KP
  have RT := congrArg ENNReal.toReal BT
  have RX := ENNReal.toReal_mono fX XsX
  rw [ENNReal.toReal_add f2 fGs, ENNReal.toReal_add fX fK1,
    ENNReal.toReal_add ENNReal.one_ne_top hρ, ENNReal.toReal_one] at R1
  rw [ENNReal.toReal_add fGs fB, ENNReal.toReal_add ENNReal.one_ne_top fD4,
    ENNReal.toReal_one] at R2
  rw [ENNReal.toReal_add fD1 fK2] at R3
  rw [ENNReal.toReal_add fQ fTb, ENNReal.toReal_add fPh ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/6)] at R4
  rw [ENNReal.toReal_add fPh fTs, ENNReal.toReal_add ENNReal.ofReal_ne_top fD4,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] at R4'
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨fTs, fEp⟩) fXs, ENNReal.toReal_add fTs fEp,
    ENNReal.toReal_add fTw fRs] at R5
  rw [ENNReal.toReal_add fTw fTm, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2/3)] at R6
  rw [ENNReal.toReal_add fEp fBc] at RP
  rw [ENNReal.toReal_add fBc fTb] at RT
  have nRs : 0 ≤ Rs.toReal := ENNReal.toReal_nonneg
  have nX : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  have nD1 : 0 ≤ (D1 σ ρ G).toReal := ENNReal.toReal_nonneg
  have nD4 : 0 ≤ (D4 σ ρ G).toReal := ENNReal.toReal_nonneg
  have key1 : X.toReal + (D1 σ ρ G).toReal + (D4 σ ρ G).toReal ≤ (wreg r).toReal := by linarith
  have key2 : (Qt σ ρ G).toReal + (D1 σ ρ G).toReal ≤ (wreg r).toReal + (Tm σ ρ G).toReal := by
    linarith
  have le_of : ∀ a b : ℝ≥0∞, a ≠ ∞ → b ≠ ∞ → a.toReal ≤ b.toReal → a ≤ b :=
    fun a b ha hb h => (ENNReal.toReal_le_toReal ha hb).1 h
  refine ⟨le_of _ _ (ENNReal.add_ne_top.2 ⟨fQ, fD1⟩) (ENNReal.add_ne_top.2 ⟨hρ, fTm⟩) ?_,
    le_of _ _ fD4 hρ (by linarith), le_of _ _ fD1 hρ (by linarith), le_of _ _ fX hρ (by linarith)⟩
  rw [ENNReal.toReal_add fQ fD1, ENNReal.toReal_add hρ fTm]
  exact key2

/-! ## Few low bids (in place of Lemma 3) -/

/-- Real analysis: a monotone `G : [0,1]`-valued function satisfying the regret inequality against
the single deviation "type `s` bids `(s - δ)/2`" is small near zero. -/
lemma low_mass (G x : ℝ → ℝ) (Gm : Monotone G) (G0 : ∀ t, 0 ≤ G t) (G1 : ∀ t, G t ≤ 1)
    (xm : Measurable x) (x0 : ∀ᵐ t ∂τ, 0 ≤ x t) (X : ℝ) (X0 : 0 ≤ X)
    (hX : ∫⁻ t, ENNReal.ofReal (x t / t) ∂τ ≤ ENNReal.ofReal X)
    (h : ∀ δ ∈ Ioc (0:ℝ) (1/4), ∀ᵐ s ∂τ, δ < s → G (s - δ) * (s + δ) / 2 ≤ x s + s * G s / 2)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 3/4) : G t ≤ 8/3 * t + 9 * X / t := by
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = t/3 := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδd]; linarith
  have δ1 : δ ≤ 1/4 := by rw [hδd]; linarith
  set γ : ℝ → ℝ := fun u => G u / u with hγ
  have γm : Measurable γ := Gm.measurable.div measurable_id
  have γ0 : ∀ u, 0 < u → 0 ≤ γ u := fun u hu => div_nonneg (G0 u) hu.le
  have γb : ∀ u, 0 < u → γ u ≤ 1/u := fun u hu => div_le_div_of_nonneg_right (G1 u) hu.le
  have γint : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable γ volume a b := by
    intro a b ha hab
    refine (intervalIntegrable_const (c := 1/a)).mono_fun γm.aestronglyMeasurable ?_
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := lt_trans ha hu.1
    rw [Real.norm_of_nonneg (γ0 u hu0), Real.norm_of_nonneg (by positivity)]
    exact (γb u hu0).trans (one_div_le_one_div_of_le ha hu.1.le)
  -- integrability of x/t and x/t²
  have x1 : ∀ a : ℝ, 0 < a → a ≤ 1 → IntervalIntegrable (fun s => x s / s^2) volume a 1 ∧
      ∫ s in a..1, x s / s^2 ≤ X / a := by
    intro a ha ha1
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
    have hτ : volume.restrict (Ioc a 1) ≤ τ := by
      unfold τ
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Measure.restrict_mono (Ioo_subset_Ioo ha.le le_rfl) le_rfl
    have hint' : Integrable (fun s => x s / s) (volume.restrict (Ioc a 1)) := hint.mono_measure hτ
    have hle : ∀ᵐ s ∂(volume.restrict (Ioc a 1)), 0 ≤ x s / s^2 ∧ x s / s^2 ≤ (x s / s) * (1/a) := by
      have e1 := ae_mono hτ hnn
      filter_upwards [e1, ae_restrict_mem measurableSet_Ioc] with s h1 h2
      have s0 : 0 < s := lt_trans ha h2.1
      have e : x s / s^2 = (x s / s) * (1/s) := by field_simp
      rw [e]
      exact ⟨mul_nonneg h1 (by positivity),
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ha h2.1.le) h1⟩
    have hint2 : Integrable (fun s => x s / s^2) (volume.restrict (Ioc a 1)) := by
      refine (hint'.mul_const (1/a)).mono' (xm.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
      filter_upwards [hle] with s hs
      rw [Real.norm_of_nonneg hs.1]; exact hs.2
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).2 hint2, ?_⟩
    rw [intervalIntegral.integral_of_le ha1]
    calc ∫ s in Ioc a 1, x s / s^2
        ≤ ∫ s in Ioc a 1, (x s / s) * (1/a) :=
          integral_mono_ae hint2 (hint'.mul_const _) (hle.mono (fun s hs => hs.2))
      _ = (∫ s in Ioc a 1, x s / s) * (1/a) := integral_mul_const _ _
      _ ≤ X * (1/a) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (integral_mono_measure hτ hnn hint).trans hI
      _ = X / a := by ring
  -- the supremum of γ
  set S := sSup (γ '' Icc (3*δ) 1) with hS
  have bdd : BddAbove (γ '' Icc (3*δ) 1) := by
    refine ⟨1/(3*δ), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h3 : 0 < 3*δ := by linarith
    exact (γb u (lt_of_lt_of_le h3 hu.1)).trans (one_div_le_one_div_of_le h3 hu.1)
  have ne : (γ '' Icc (3*δ) 1).Nonempty := ⟨_, ⟨1, ⟨by linarith, le_rfl⟩, rfl⟩⟩
  have leS : ∀ u ∈ Icc (3*δ) 1, γ u ≤ S := fun u hu => le_csSup bdd ⟨u, hu, rfl⟩
  have S0 : 0 ≤ S := (γ0 1 one_pos).trans (leS 1 ⟨by linarith, le_rfl⟩)
  have step : ∀ u ∈ Icc (3*δ) 1, γ u ≤ max 2 (16/9 + S/3 + 2*X/(3*δ^2)) := by
    intro u hu
    have u0 : 0 < u := lt_of_lt_of_le (by linarith) hu.1
    by_cases hu2 : 1 - 2*δ < u
    · refine le_trans ?_ (le_max_left _ _)
      refine (γb u u0).trans ?_
      rw [div_le_iff₀ u0]; linarith
    push Not at hu2
    refine le_trans ?_ (le_max_right _ _)
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = u + δ := ⟨_, rfl⟩
    have L4 : 4*δ ≤ L := by rw [hL]; linarith [hu.1]
    have L1 : L ≤ 1 - δ := by rw [hL]; linarith
    have L0 : 0 < L := by linarith
    have L1' : L ≤ 1 := by linarith
    obtain ⟨xint, xle⟩ := x1 L L0 L1'
    have Lδ : L - δ = u := by rw [hL]; ring
    have i1 : IntervalIntegrable (fun s => γ (s - δ)) volume L 1 := by
      have := (γint (L - δ) (1 - δ) (by linarith) (by linarith)).comp_sub_right δ
      simpa using this
    have i2 : IntervalIntegrable γ volume L 1 := γint L 1 L0 L1'
    have i3 : IntervalIntegrable (fun s : ℝ => δ^2 * S / s^2) volume L 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le L1']
      refine continuousOn_const.div (by fun_prop : Continuous fun s : ℝ => s^2).continuousOn
        (fun s hs => ?_)
      have : 0 < s := lt_of_lt_of_le L0 hs.1
      exact (pow_pos this 2).ne'
    have key : ∫ s in L..1, γ (s - δ) ≤ ∫ s in L..1, (γ s + δ^2 * S / s^2 + 2 * (x s / s^2)) := by
      refine intervalIntegral.integral_mono_ae_restrict L1' i1 ((i2.add i3).add (xint.const_mul 2)) ?_
      have hτ : volume.restrict (Icc L 1) ≤ τ := by
        unfold τ
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact Measure.restrict_mono (Ioo_subset_Ioo L0.le le_rfl) le_rfl
      filter_upwards [ae_mono hτ (h δ ⟨δ0, δ1⟩), ae_restrict_mem measurableSet_Icc] with s hs hsI
      have s0 : 0 < s := lt_of_lt_of_le L0 hsI.1
      have sd : 0 < s - δ := by linarith [hsI.1]
      have hs' := hs (by linarith [hsI.1])
      have gS : γ (s - δ) ≤ S := leS _ ⟨by linarith [hsI.1, hu.1], by linarith [hsI.2]⟩
      have eG : G (s - δ) = γ (s - δ) * (s - δ) := by
        show G (s-δ) = G (s-δ) / (s-δ) * (s-δ)
        rw [div_mul_cancel₀ _ sd.ne']
      have eG' : G s = γ s * s := by
        show G s = G s / s * s
        rw [div_mul_cancel₀ _ s0.ne']
      rw [eG, eG'] at hs'
      have g0 := γ0 (s - δ) sd
      have s2 : 0 < s^2 := pow_pos s0 2
      have : γ (s - δ) * s^2 ≤ γ s * s^2 + δ^2 * S + 2 * x s := by
        have := mul_le_mul_of_nonneg_left gS (sq_nonneg δ)
        nlinarith [hs', this]
      have e : γ s + δ^2 * S / s^2 + 2 * (x s / s^2) = (γ s * s^2 + δ^2 * S + 2 * x s) / s^2 := by
        field_simp
      rw [e, le_div_iff₀ s2]; exact this
    rw [intervalIntegral.integral_add (i2.add i3) (xint.const_mul 2),
      intervalIntegral.integral_add i2 i3, intervalIntegral.integral_const_mul] at key
    rw [intervalIntegral.integral_comp_sub_right, Lδ] at key
    have i3v : ∫ s in L..1, δ^2 * S / s^2 ≤ δ * S / 4 := by
      have : ∫ s in L..1, δ^2 * S / s^2 = δ^2 * S * (1/L - 1) := by
        have e : (fun s : ℝ => δ^2 * S / s^2) = fun s => δ^2 * S * s^(-2:ℤ) := by
          funext s; rw [zpow_neg, div_eq_mul_inv]; norm_cast
        rw [e, intervalIntegral.integral_const_mul, integral_zpow]
        · norm_num
          try ring_nf
          try simp
        · right; refine ⟨by norm_num, ?_⟩
          rw [uIcc_of_le L1']; intro h; linarith [h.1]
      rw [this]
      have h1 : 1/L - 1 ≤ 1/(4*δ) := by
        have := one_div_le_one_div_of_le (by linarith : (0:ℝ) < 4*δ) L4
        linarith
      have h2 : δ^2 * S * (1/(4*δ)) = δ * S / 4 := by field_simp
      exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg δ) S0)).trans h2.le
    have xv : ∫ s in L..1, x s / s^2 ≤ X / (4*δ) :=
      xle.trans (div_le_div_of_nonneg_left X0 (by linarith) L4)
    have split : (∫ s in u..(1-δ), γ s) + ∫ s in (1-δ)..1, γ s
        = (∫ s in u..L, γ s) + ∫ s in L..1, γ s := by
      rw [intervalIntegral.integral_add_adjacent_intervals (γint _ _ u0 (by linarith))
          (γint _ _ (by linarith) (by linarith)),
        intervalIntegral.integral_add_adjacent_intervals (γint _ _ u0 (by linarith))
          (γint _ _ L0 L1')]
    have tail : ∫ s in (1-δ)..1, γ s ≤ 4/3 * δ := by
      have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : 1 - δ ≤ 1)
        (γint (1-δ) 1 (by linarith) (by linarith)) (intervalIntegrable_const (c := (4/3:ℝ)))
        (fun s hs => by
          have s0 : 0 < s := by linarith [hs.1]
          refine (γb s s0).trans ?_
          rw [div_le_iff₀ s0]; linarith [hs.1])
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    have low : G u * δ / L ≤ ∫ s in u..L, γ s := by
      have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : u ≤ L)
        (intervalIntegrable_const (c := G u / L)) (γint u L u0 (by linarith))
        (fun s hs => by
          have s0 : 0 < s := lt_of_lt_of_le u0 hs.1
          exact div_le_div₀ (G0 s) (Gm hs.1) s0 hs.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      have e : (L - u) * (G u / L) = G u * δ / L := by rw [hL]; ring
      linarith
    have main : G u * δ / L ≤ 4/3 * δ + δ * S / 4 + X / (2*δ) := by
      have e : X / (2*δ) = 2 * (X / (4*δ)) := by ring
      rw [e]; linarith
    have gL : G u / L ≤ 4/3 + S/4 + X/(2*δ^2) := by
      have e1 : G u * δ / L = (G u / L) * δ := by ring
      have e2 : 4/3 * δ + δ * S / 4 + X / (2*δ) = (4/3 + S/4 + X/(2*δ^2)) * δ := by
        field_simp
      rw [e1, e2] at main
      exact le_of_mul_le_mul_right main δ0
    have : γ u ≤ 4/3 * (G u / L) := by
      show G u / u ≤ 4/3 * (G u / L)
      rw [← mul_div_assoc, div_le_div_iff₀ u0 L0]
      have : L ≤ 4/3 * u := by rw [hL]; linarith [hu.1]
      nlinarith [mul_le_mul_of_nonneg_left this (G0 u)]
    have e : 4/3 * (4/3 + S/4 + X/(2*δ^2)) = 16/9 + S/3 + 2*X/(3*δ^2) := by ring
    linarith [mul_le_mul_of_nonneg_left gL (show (0:ℝ) ≤ 4/3 by norm_num)]
  have Sle : S ≤ max 2 (16/9 + S/3 + 2*X/(3*δ^2)) := by
    refine csSup_le ne ?_
    rintro _ ⟨u, hu, rfl⟩
    exact step u hu
  have Xd : 0 ≤ X/δ^2 := div_nonneg X0 (sq_nonneg _)
  have Sb : S ≤ 8/3 + X/δ^2 := by
    rcases le_max_iff.1 Sle with h2 | h2
    · linarith
    · have e : 2*X/(3*δ^2) = 2/3 * (X/δ^2) := by ring
      rw [e] at h2; linarith
  have h3 := (leS (3*δ) ⟨le_rfl, by linarith⟩).trans Sb
  have e3 : t = 3*δ := by rw [hδd]; ring
  have h4 : G (3*δ) / (3*δ) ≤ 8/3 + X/δ^2 := h3
  rw [div_le_iff₀ (by linarith)] at h4
  have e4 : (8/3 + X/δ^2) * (3*δ) = 8/3 * (3*δ) + 9 * X / (3*δ) := by field_simp; ring
  rw [e3]; linarith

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

/-! ## The target statements -/

/-- **Distance bound.**  Two bidders, values uniform, `v(t) = t`: every play with weighted regret
`ρ` satisfies `Σ_i E (min(b_i, 1/2) - t_i/2)² ≤ ρ + 11 √ρ`. -/
theorem distance_bound (r : Fin 2 → ℝ → ℝ) (rm : ∀ i, Measurable (r i)) (r0 : ∀ i t, 0 ≤ r i t)
    (hR : Regret σ ρ G r) :
    dist2 σ ρ G ≤ wreg r + 11 * wreg r ^ (1/2 : ℝ) := by
  by_cases hρ : wreg r = ∞
  · rw [hρ, top_add]; exact le_top
  obtain ⟨hQ, hD4, hD1, hX⟩ := master σ ρ G r rm r0 hR hρ
  have tmx_pos : ∀ᵐ ω ∂(μ σ ρ 1), ∀ i : Fin 2,
      0 < (ω.2 i).1 ∧ (ω.2 i).1 ≤ tmx ω ∧ tmx ω ≤ 1 := by
    filter_upwards [type_ae σ ρ] with ω h i
    refine ⟨(h i).1, ?_, max_le (h 0).2.le (h 1).2.le⟩
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  set X := (wreg r).toReal with hXd
  have X0 : 0 ≤ X := ENNReal.toReal_nonneg
  have eX : wreg r = ENNReal.ofReal X := (ENNReal.ofReal_toReal hρ).symm
  -- few low bids
  have low : ∀ i : Fin 2, ∀ t : ℝ, 0 < t → t ≤ 3/4 → H σ ρ G i (t/2) ≤ 8/3 * t + 9 * X / t := by
    intro i t ht ht1
    set x : ℝ → ℝ := fun t => t * (G.W σ ρ i t).toReal - (G.Pay σ ρ i t).toReal + r i t
      - t/2 * H σ ρ G i (t/2) with hx
    have xm : Measurable x :=
      (((measurable_id.mul (G.W_meas σ ρ i).ennreal_toReal).sub
        (G.Pay_meas σ ρ i).ennreal_toReal).add (rm i)).sub ((measurable_id.div_const 2).mul
          ((H_mono σ ρ G i).measurable.comp (measurable_id.div_const 2)))
    have reg : ∀ᵐ s ∂τ, s ∈ Ioo (0:ℝ) 1 ∧ ∀ d ∈ Ioc (0:ℝ) s,
        (s - d/2) * H σ ρ G i (d/2) + (G.Pay σ ρ i s).toReal
          ≤ s * (G.W σ ρ i s).toReal + r i s := by
      filter_upwards [hR i, τ_ae_mem] with s hs hI
      refine ⟨hI, fun d hd => ?_⟩
      have hW : G.W σ ρ i s ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i s)
      have h := hs d hd
      have fin : ENNReal.ofReal s * G.W σ ρ i s + ENNReal.ofReal (r i s) ≠ ∞ :=
        ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW, ENNReal.ofReal_ne_top⟩
      have hP : G.Pay σ ρ i s ≠ ∞ := ne_top_of_le_ne_top fin (le_trans le_add_self h)
      have := ENNReal.toReal_mono fin h
      have h0 : 0 ≤ (s - d/2) * H σ ρ G i (d/2) :=
        mul_nonneg (by linarith [hd.1, hd.2]) (H0 _ _ _ _ _)
      rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hP, ENNReal.toReal_ofReal h0,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW) ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hI.1.le, ENNReal.toReal_ofReal (r0 i s)] at this
    refine low_mass (fun t => H σ ρ G i (t/2)) x
      (fun a b hab => H_mono σ ρ G i (by linarith)) (fun _ => H0 _ _ _ _ _)
      (fun _ => H1 _ _ _ _ _) xm ?_ X X0 ?_ ?_ ht ht1
    · filter_upwards [reg] with s ⟨hI, h⟩
      have := h s ⟨hI.1, le_rfl⟩
      have e : s - s/2 = s/2 := by ring
      rw [e] at this
      simp only [hx]; linarith
    · rw [← eX]
      refine le_trans ?_ hX
      exact Finset.single_le_sum (f := fun i => ∫⁻ t, ENNReal.ofReal
        ((t * (G.W σ ρ i t).toReal - (G.Pay σ ρ i t).toReal + r i t
          - t/2 * H σ ρ G i (t/2)) / t) ∂τ) (fun _ _ => zero_le) (Finset.mem_univ i)
    · intro δ hδ
      filter_upwards [reg] with s ⟨hI, h⟩ hs
      have := h (s - δ) ⟨by linarith, by linarith [hδ.1]⟩
      have e : s - (s - δ)/2 = (s + δ)/2 := by ring
      rw [e] at this
      simp only [hx]
      linarith
  -- the misallocation term
  have TmD : ∀ t : ℝ, 0 < t → Tm σ ρ G ≤ ENNReal.ofReal (2/t) * D1 σ ρ G
      + ENNReal.ofReal (H σ ρ G 0 (t/2)) := by
    intro t ht
    have m0 : Measurable (fun ω => ∑ i, ENNReal.ofReal (G.q i ω * G.p ω
        * ((ω.2 i).1⁻¹ - (tmx ω)⁻¹))) := by
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact (((G.hqm i).mul G.pm).mul ((am i).inv.sub tmx_m.inv)).ennreal_ofReal
    have ms : MeasurableSet {ω : S × (Fin 2 → ℝ × R) | G.b 1 ω < t/2} :=
      measurableSet_lt (G.bm 1) measurable_const
    have e : ENNReal.ofReal (H σ ρ G 0 (t/2))
        = ∫⁻ ω, {ω | G.b 1 ω < t/2}.indicator 1 ω ∂(μ σ ρ 1) := by
      rw [lintegral_indicator_one ms, H, ofReal_measureReal]
      rfl
    rw [Tm, D1, e, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (m0.const_mul _)]
    refine lintegral_mono_ae ?_
    filter_upwards [tmx_pos] with ω h
    have p0 := G.p0 ω
    by_cases hp : t/2 ≤ G.p ω
    · refine le_trans ?_ le_self_add
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have q0 := G.hq0 i ω
      have a0 := (h i).1
      have M0 : 0 < tmx ω := lt_of_lt_of_le a0 (h i).2.1
      have d0 : 0 ≤ tmx ω - (ω.2 i).1 := by linarith [(h i).2.1]
      have inv : tmx ω - (ω.2 i).1 ≤ (ω.2 i).1⁻¹ - (tmx ω)⁻¹ := by
        rw [inv_sub_inv a0.ne' M0.ne', le_div_iff₀ (mul_pos a0 M0)]
        have : (ω.2 i).1 * tmx ω ≤ 1 :=
          mul_le_one₀ ((h i).2.1.trans (h i).2.2) M0.le (h i).2.2
        nlinarith [mul_le_mul_of_nonneg_left this d0]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 ≤ 2/t * G.p ω := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht]; linarith
      have d1 : 0 ≤ (ω.2 i).1⁻¹ - (tmx ω)⁻¹ := d0.trans inv
      have : G.q i ω * (tmx ω - (ω.2 i).1) * 1
          ≤ G.q i ω * ((ω.2 i).1⁻¹ - (tmx ω)⁻¹) * (2/t * G.p ω) :=
        mul_le_mul (mul_le_mul_of_nonneg_left inv q0) h1 zero_le_one (mul_nonneg q0 d1)
      rw [mul_one] at this
      refine this.trans (le_of_eq ?_); ring
    · refine le_trans ?_ le_add_self
      have hb : G.b 1 ω < t/2 := lt_of_le_of_lt (G.b_le_p 1 ω) (not_le.1 hp)
      rw [indicator_of_mem (show ω ∈ {ω | G.b 1 ω < t/2} from hb), Pi.one_apply]
      calc ∑ i, ENNReal.ofReal (G.q i ω * (tmx ω - (ω.2 i).1))
          ≤ ∑ i, ENNReal.ofReal (G.q i ω) := by
            refine Finset.sum_le_sum (fun i _ => ENNReal.ofReal_le_ofReal ?_)
            refine mul_le_of_le_one_right (G.hq0 i ω) ?_
            linarith [(h i).1, (h i).2.2]
        _ = 1 := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => G.hq0 i ω), G.hq1, ENNReal.ofReal_one]
  have Tm1 : Tm σ ρ G ≤ 1 := by
    refine (lintegral_mono_ae (g := fun _ => 1) ?_).trans (by simp)
    filter_upwards [tmx_pos] with ω h
    calc ∑ i, ENNReal.ofReal (G.q i ω * (tmx ω - (ω.2 i).1))
        ≤ ∑ i, ENNReal.ofReal (G.q i ω) := by
          refine Finset.sum_le_sum (fun i _ => ENNReal.ofReal_le_ofReal ?_)
          refine mul_le_of_le_one_right (G.hq0 i ω) ?_
          linarith [(h i).1, (h i).2.2]
      _ = 1 := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => G.hq0 i ω), G.hq1, ENNReal.ofReal_one]
  have fTm : Tm σ ρ G ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top Tm1
  have T1 : (Tm σ ρ G).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top Tm1
  have Tt : ∀ t : ℝ, 0 < t → t ≤ 3/4 → (Tm σ ρ G).toReal ≤ 8/3 * t + 11 * X / t := by
    intro t ht ht1
    have h1 : Tm σ ρ G ≤ ENNReal.ofReal (2/t * X + (8/3 * t + 9 * X / t)) := by
      refine (TmD t ht).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ← eX]
      exact add_le_add (mul_le_mul' le_rfl hD1) (ENNReal.ofReal_le_ofReal (low 0 t ht ht1))
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    have e : 2/t * X + (8/3 * t + 9 * X / t) = 8/3 * t + 11 * X / t := by ring
    linarith
  have Tsq : (Tm σ ρ G).toReal ≤ 11 * Real.sqrt X := by
    rcases eq_or_lt_of_le X0 with h0 | h0
    · rw [← h0, Real.sqrt_zero, mul_zero]
      by_contra hc
      push Not at hc
      obtain ⟨t, ht, htl⟩ : ∃ t : ℝ, 0 < t ∧ t < min (3/4) ((Tm σ ρ G).toReal / 3) := by
        have : 0 < min (3/4) ((Tm σ ρ G).toReal / 3) := lt_min (by norm_num) (by linarith)
        exact ⟨_/2, half_pos this, half_lt_self this⟩
      have := Tt t ht (htl.le.trans (min_le_left _ _))
      rw [← h0, mul_zero, zero_div, add_zero] at this
      linarith [htl.trans_le (min_le_right _ _)]
    · have s0 : 0 < Real.sqrt X := Real.sqrt_pos.2 h0
      have ss : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt X0
      by_cases hs : Real.sqrt X ≤ 3/8
      · have := Tt (2 * Real.sqrt X) (by linarith) (by linarith)
        have e : 11 * X / (2 * Real.sqrt X) = 11/2 * Real.sqrt X := by
          rw [div_eq_iff (by positivity)]; nlinarith [ss]
        rw [e] at this
        linarith
      · push Not at hs; linarith
  -- assemble
  have dQ : dist2 σ ρ G ≤ Qt σ ρ G := by
    refine Finset.sum_le_sum (fun i _ => lintegral_mono_ae ?_)
    filter_upwards [tmx_pos] with ω h
    refine ENNReal.ofReal_le_ofReal ?_
    unfold breg
    exact le_add_of_nonneg_right (mul_nonneg (le_max_right _ _)
      (by linarith [(h i).2.1.trans (h i).2.2]))
  have sq : wreg r ^ (1/2 : ℝ) = ENNReal.ofReal (Real.sqrt X) := by
    rw [eX, ENNReal.ofReal_rpow_of_nonneg X0 (by norm_num), ← Real.sqrt_eq_rpow]
  refine dQ.trans ((le_trans le_self_add hQ).trans (add_le_add le_rfl ?_))
  rw [sq, show (11:ℝ≥0∞) = ENNReal.ofReal 11 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_toReal fTm]
  exact ENNReal.ofReal_le_ofReal Tsq

/-- **Every type regrets at most `ε`** against every bid, and nobody bids above the value:
the bound holds with `ρ = 2 ε (1 + ln(1/ε))`. -/
theorem distance_bound_eps (ε : ℝ) (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    (above : ∀ i s t u, t ∈ Ioo (0:ℝ) 1 → G.B i (s, (t, u)) ≤ t)
    (hR : ∀ i, ∀ᵐ t ∂τ, ∀ d : ℝ, 0 ≤ d →
      ENNReal.ofReal ((t - d) * H σ ρ G i d) + G.Pay σ ρ i t
        ≤ ENNReal.ofReal t * G.W σ ρ i t + ENNReal.ofReal ε) :
    dist2 σ ρ G ≤ ENNReal.ofReal (2 * ε * (1 + Real.log (1/ε)))
      + 11 * ENNReal.ofReal (2 * ε * (1 + Real.log (1/ε))) ^ (1/2 : ℝ) := by
  set r : Fin 2 → ℝ → ℝ := fun _ t => max (min ε t) 0 with hr
  have rm : ∀ i, Measurable (r i) := fun _ =>
    (measurable_const.min measurable_id).max measurable_const
  have pay : ∀ i : Fin 2, ∀ t ∈ Ioo (0:ℝ) 1, G.Pay σ ρ i t ≤ ENNReal.ofReal t * G.W σ ρ i t := by
    intro i t ht
    rw [Play.Pay, Play.W, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono (fun ω => ?_)
    have hb : G.b i (upd i t ω) ≤ t := by
      have e : (upd i t ω).2 i = (t, (ω.2 i).2) := by simp [upd]
      show G.B i ((upd i t ω).1, (upd i t ω).2 i) ≤ t
      rw [e]; exact above i _ t _ ht
    rw [← ENNReal.ofReal_mul ht.1.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm t]
    exact mul_le_mul_of_nonneg_left hb (G.hq0 i _)
  have reg : Regret σ ρ G r := by
    intro i
    filter_upwards [hR i, τ_ae_mem] with t h hI s hs
    have e : r i t = min ε t := max_eq_left (le_min ε0.le hI.1.le)
    rw [e]
    have d0 : 0 ≤ s/2 := by linarith [hs.1]
    rcases le_total ε t with h' | h'
    · rw [min_eq_left h']; exact h _ d0
    · rw [min_eq_right h', add_comm (ENNReal.ofReal t * G.W σ ρ i t)]
      refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (pay i t hI)
      have h1 := H1 σ ρ G i (s/2)
      have h2 := H0 σ ρ G i (s/2)
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ t - s/2 by linarith [hs.2, hI.1])]
  have w : wreg r = ENNReal.ofReal (2 * ε * (1 + Real.log (1/ε))) := by
    have m : ∀ i : Fin 2, ∫⁻ t, ENNReal.ofReal (r i t / t) ∂τ
        = ENNReal.ofReal (ε * (1 + Real.log (1/ε))) := by
      intro i
      have e : ∫⁻ t, ENNReal.ofReal (r i t / t) ∂τ
          = ∫⁻ t, ENNReal.ofReal (min 1 (ε/t)) ∂τ := by
        refine lintegral_congr_ae ?_
        filter_upwards [τ_ae_mem] with t ht
        congr 1
        simp only [hr]
        rw [max_eq_left (le_min ε0.le ht.1.le)]
        rcases le_total ε t with h | h
        · rw [min_eq_left h, min_eq_right ((div_le_one ht.1).2 h)]
        · rw [min_eq_right h, min_eq_left ((one_le_div ht.1).2 h), div_self ht.1.ne']
      rw [e, lint_min one_pos ε0 (by linarith)]
    have L : 0 ≤ Real.log (1/ε) := Real.log_nonneg (by rw [le_div_iff₀ ε0]; linarith)
    rw [wreg, Fin.sum_univ_two, m 0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have := distance_bound σ ρ G r rm (fun _ _ => le_max_right _ _) reg
  rwa [w] at this

/-- **Zero regret gives the equilibrium**: `b_i = t_i / 2` almost surely. -/
theorem zero_regret (hR : Regret σ ρ G (fun _ _ => 0)) :
    ∀ᵐ ω ∂(μ σ ρ 1), ∀ i, G.b i ω = (ω.2 i).1 / 2 := by
  have h := distance_bound σ ρ G (fun _ _ => 0) (fun _ => measurable_const) (fun _ _ => le_rfl) hR
  have w : wreg (fun _ _ => (0:ℝ)) = 0 := by simp [wreg]
  rw [w, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, add_zero] at h
  have h0 := le_antisymm h zero_le
  rw [dist2, Finset.sum_eq_zero_iff] at h0
  rw [ae_all_iff]; intro i
  have m : Measurable (fun ω : S × (Fin 2 → ℝ × R) =>
      ENNReal.ofReal ((min (G.b i ω) (1/2) - (ω.2 i).1 / 2)^2)) :=
    ((((G.bm i).min measurable_const).sub ((am i).div_const 2)).pow_const 2).ennreal_ofReal
  have := (lintegral_eq_zero_iff m).1 (h0 i (Finset.mem_univ i))
  filter_upwards [this, type_ae σ ρ] with ω hω ht
  have h1 : (min (G.b i ω) (1/2) - (ω.2 i).1 / 2)^2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
  have h2 : min (G.b i ω) (1/2) = (ω.2 i).1 / 2 := by
    have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  rcases le_total (G.b i ω) (1/2) with h3 | h3
  · rwa [min_eq_left h3] at h2
  · rw [min_eq_right h3] at h2; linarith [(ht i).2]

/-! ## The regret condition from actual deviations -/

/-- `G' i d` is the play in which bidder `i` always bids `d` (with any tie rule).  If no such
deviation gains more than `r i t`, then `Regret` holds. -/
theorem regret_of_deviations (r : Fin 2 → ℝ → ℝ) (G' : Fin 2 → ℝ → Play 1 S R)
    (hd : ∀ i d, 0 ≤ d → ∀ y, (G' i d).B i y = d)
    (ho : ∀ i d, 0 ≤ d → ∀ j, j ≠ i → (G' i d).B j = G.B j)
    (h : ∀ i, ∀ᵐ t ∂τ, ∀ s ∈ Ioc (0:ℝ) t,
      ENNReal.ofReal t * (G' i (s/2)).W σ ρ i t + G.Pay σ ρ i t
        ≤ (G' i (s/2)).Pay σ ρ i t + (ENNReal.ofReal t * G.W σ ρ i t + ENNReal.ofReal (r i t))) :
    Regret σ ρ G r := by
  intro i
  filter_upwards [h i, τ_ae_mem] with t ht hI s hs
  have d0 : 0 ≤ s/2 := by linarith [hs.1]
  set G1 := G' i (s/2) with hG1
  have eB : ∀ y, G1.B i y = s/2 := hd i _ d0
  have HW : ENNReal.ofReal (H σ ρ G i (s/2)) ≤ G1.W σ ρ i t := by
    have ms : MeasurableSet {ω : S × (Fin 2 → ℝ × R) | G.b i.rev ω < s/2} :=
      measurableSet_lt (G.bm _) measurable_const
    rw [H, ofReal_measureReal, Play.W, ← lintegral_indicator_one ms]
    refine lintegral_mono (fun ω => ?_)
    by_cases hb : G.b i.rev ω < s/2
    swap
    · rw [indicator_of_notMem (show ω ∉ {ω | G.b i.rev ω < s/2} from hb)]; exact zero_le
    rw [indicator_of_mem (show ω ∈ {ω | G.b i.rev ω < s/2} from hb), Pi.one_apply]
    have ne : i.rev ≠ i := by fin_cases i <;> decide
    have hz : G1.q i.rev (upd i t ω) = 0 := by
      by_contra hne
      have := G1.hqw _ _ hne i
      have e1 : (upd i t ω).2 i.rev = ω.2 i.rev := by simp [upd, Function.update_of_ne ne]
      rw [eB, ho i _ d0 _ ne, e1] at this
      exact absurd this (not_le.2 hb)
    have hq : G1.q i (upd i t ω) = 1 := by
      have h1 := G1.hq1 (upd i t ω)
      rw [Fin.sum_univ_two] at h1
      have h2 : G1.q i (upd i t ω) + G1.q i.rev (upd i t ω) = 1 := by
        fin_cases i
        · exact h1
        · rw [add_comm]; exact h1
      rwa [hz, add_zero] at h2
    rw [hq, ENNReal.ofReal_one]
  have PW : G1.Pay σ ρ i t = ENNReal.ofReal (s/2) * G1.W σ ρ i t := by
    rw [Play.Pay, Play.W, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr (fun ω => ?_)
    have : G1.b i (upd i t ω) = s/2 := eB _
    rw [this, mul_comm, ENNReal.ofReal_mul d0]
  have h' := ht s hs
  rw [← hG1, PW] at h'
  have fW : G1.W σ ρ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G1.W_le_one σ ρ i t)
  have split : ENNReal.ofReal t * G1.W σ ρ i t
      = ENNReal.ofReal (s/2) * G1.W σ ρ i t + ENNReal.ofReal (t - s/2) * G1.W σ ρ i t := by
    rw [← add_mul, ← ENNReal.ofReal_add d0 (by linarith [hs.2, hI.1])]
    congr 2; ring
  rw [split, add_assoc] at h'
  have h'' := (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fW)).1 h'
  refine le_trans (add_le_add ?_ le_rfl) h''
  rw [ENNReal.ofReal_mul (by linarith [hs.2, hI.1])]
  exact mul_le_mul' le_rfl HW

/-! ## Examples: the hypothesis is satisfiable, and the square root cannot be dropped -/

/-- Signal `true` with probability `q`. -/
noncomputable def σq (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1-q) • Measure.dirac false

lemma σq_lint (q : ℝ) (g : Bool → ℝ≥0∞) :
    ∫⁻ s, g s ∂(σq q) = ENNReal.ofReal q * g true + ENNReal.ofReal (1-q) * g false := by
  simp [σq, lintegral_add_measure]

lemma σq_prob {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) : IsProbabilityMeasure (σq q) := by
  constructor
  have := σq_lint q (fun _ => 1)
  simp only [lintegral_const, one_mul, mul_one] at this
  rw [this, ← ENNReal.ofReal_add q0 (by linarith)]
  norm_num

lemma lint_coord (j : Fin 2) (g : S → ℝ → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ω, g ω.1 (ω.2 j).1 ∂(μ σ ρ 1) = ∫⁻ s, ∫⁻ a, g s a ∂τ ∂σ := by
  have m : Measurable (fun ω : S × (Fin 2 → ℝ × R) => g ω.1 (ω.2 j).1) :=
    hg.comp (measurable_fst.prodMk (am j))
  rw [μ, lintegral_prod (fun ω : S × (Fin (1+1) → ℝ × R) => g ω.1 (ω.2 j).1) m.aemeasurable]
  refine lintegral_congr (fun s => ?_)
  have hp : MeasurePreserving (fun x : Fin 2 → ℝ × R => (x j).1) (π ρ 1) τ := by
    have h1 : MeasurePreserving Prod.fst (ν ρ) τ := by unfold ν; exact measurePreserving_fst
    exact h1.comp (measurePreserving_eval (fun _ : Fin 2 => ν ρ) j)
  exact hp.lintegral_comp (hg.comp measurable_prodMk_left)

/-- Bids: everybody bids 0 when the signal is `true`, the equilibrium `t/2` otherwise. -/
noncomputable def exB (_ : Fin 2) (y : Bool × (ℝ × Unit)) : ℝ :=
  if y.1 then 0 else max 0 (min y.2.1 1) / 2

lemma exB_m (i) : Measurable (exB i) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
    ((measurable_const.max ((measurable_fst.comp measurable_snd).min measurable_const)).div_const 2)

noncomputable def exG : Play 1 Bool Unit :=
  mkPlay exB exB_m (fun i y => by
    unfold exB; split
    · exact le_rfl
    · exact div_nonneg (le_max_left _ _) zero_le_two)

lemma exq (i : Fin 2) (s : Bool) (x : Fin 2 → ℝ × Unit) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : (x i.rev).1 ∈ Ioo (0:ℝ) 1) (hne : (x i.rev).1 ≠ t) :
    exG.q i (upd i t (s, x)) = if s then 1/2 else if (x i.rev).1 < t then 1 else 0 := by
  have r : i.rev ≠ i := by fin_cases i <;> decide
  set ω := upd i t (s, x) with hω
  have e1 : ω.2 i = (t, (x i).2) := by simp [hω, upd]
  have e2 : ω.2 i.rev = x i.rev := by simp [hω, upd, Function.update_of_ne r]
  have s1 : ω.1 = s := rfl
  have cl : ∀ a : ℝ, a ∈ Ioo (0:ℝ) 1 → max 0 (min a 1) = a := fun a h => by
    rw [min_eq_left h.2.le, max_eq_right h.1.le]
  have bi : exB i (ω.1, ω.2 i) = if s then 0 else t/2 := by
    simp only [exB, s1, e1, cl t ht]
  have bj : exB i.rev (ω.1, ω.2 i.rev) = if s then 0 else (x i.rev).1/2 := by
    simp only [exB, s1, e2, cl _ ha]
  have sum : exG.q i ω + exG.q i.rev ω = 1 := by
    have := exG.hq1 ω
    rw [Fin.sum_univ_two] at this
    fin_cases i
    · exact this
    · rw [add_comm]; exact this
  cases s
  · simp only [Bool.false_eq_true, if_false] at bi bj ⊢
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h]
      have : exG.q i.rev ω = 0 := by
        by_contra hq
        have := exG.hqw _ _ hq i
        change exB i (ω.1, ω.2 i) ≤ exB i.rev (ω.1, ω.2 i.rev) at this
        rw [bi, bj] at this; linarith
      linarith
    · rw [if_neg (not_lt.2 h.le)]
      by_contra hq
      have := exG.hqw _ _ hq i.rev
      change exB i.rev (ω.1, ω.2 i.rev) ≤ exB i (ω.1, ω.2 i) at this
      rw [bi, bj] at this; linarith
  · simp only [if_true] at bi bj ⊢
    have all : ∀ j, exB j (ω.1, ω.2 j) = 0 := fun j => by simp [exB, s1]
    show evenTie exB i ω = 1/2
    unfold evenTie
    simp [all]

/-- For `q ∈ [0, 1)` the example satisfies `Regret` with `r(t) = min(q t/2, q²/(8(1-q)))`,
and its distance to the equilibrium is `q/6`. -/
theorem example_play {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) [IsProbabilityMeasure (σq q)] :
    Regret (σq q) (Measure.dirac ()) exG (fun _ t => max (min (q*t/2) (q^2/(8*(1-q)))) 0) ∧
    dist2 (σq q) (Measure.dirac ()) exG = ENNReal.ofReal (q/6) := by
  have q1' : 0 < 1 - q := by linarith
  have cl : ∀ a : ℝ, a ∈ Ioo (0:ℝ) 1 → max 0 (min a 1) = a := fun a h => by
    rw [min_eq_left h.2.le, max_eq_right h.1.le]
  have τlt : ∀ t : ℝ, t ≤ 1 → τ (Iio t) = ENNReal.ofReal t := by
    intro t ht
    have h := ν_lt (Measure.dirac ()) ht
    have e : {z : ℝ × Unit | z.1 < t} = Iio t ×ˢ univ := by ext z; simp
    rwa [e, ν, Measure.prod_prod, measure_univ, mul_one] at h
  constructor
  · intro i
    filter_upwards [τ_ae_mem] with t ht s hs
    have r : i.rev ≠ i := by fin_cases i <;> decide
    have s0 := hs.1
    have s1 : s ≤ 1 := hs.2.trans ht.2.le
    have ae : ∀ᵐ ω ∂(μ (σq q) (Measure.dirac ()) 1),
        (ω.2 i.rev).1 ∈ Ioo (0:ℝ) 1 ∧ (ω.2 i.rev).1 ≠ t := by
      filter_upwards [type_ae (σq q) (Measure.dirac ()), types_ne (σq q) (Measure.dirac ()) i i.rev r t]
        with ω h1 h2
      exact ⟨h1 _, h2⟩
    have mlt : MeasurableSet (Iio t) := measurableSet_Iio
    -- winning probability
    set w : Bool → ℝ → ℝ≥0∞ := fun c a =>
      if c then ENNReal.ofReal (1/2) else (Iio t).indicator 1 a with hw
    have wm : Measurable (Function.uncurry w) := by
      refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const ?_
      exact (measurable_one.indicator mlt).comp measurable_snd
    have W : exG.W (σq q) (Measure.dirac ()) i t = ENNReal.ofReal (q/2 + (1-q)*t) := by
      have : exG.W (σq q) (Measure.dirac ()) i t
          = ∫⁻ ω, w ω.1 (ω.2 i.rev).1 ∂(μ (σq q) (Measure.dirac ()) 1) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae] with ω h
        have := exq i ω.1 ω.2 t ht h.1 h.2
        rw [show (ω.1, ω.2) = ω from rfl] at this
        rw [this]
        cases hc : ω.1
        · by_cases hl : (ω.2 i.rev).1 < t
          · simp [hw, hl]
          · simp [hw, hl]
        · simp [hw]
      rw [this, lint_coord (σq q) (Measure.dirac ()) i.rev w wm, σq_lint]
      have h1 : ∫⁻ a, w true a ∂τ = ENNReal.ofReal (1/2) := by simp [hw]
      have h2 : ∫⁻ a, w false a ∂τ = ENNReal.ofReal t := by
        simp only [hw, Bool.false_eq_true, if_false]
        rw [lintegral_indicator_one mlt, τlt t ht.2.le]
      rw [h1, h2, ← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_mul q1'.le,
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg q1'.le ht.1.le)]
      congr 1; ring
    -- payment
    have P : exG.Pay (σq q) (Measure.dirac ()) i t = ENNReal.ofReal ((1-q)*t*(t/2)) := by
      set pw : Bool → ℝ → ℝ≥0∞ := fun c a =>
        if c then 0 else (Iio t).indicator (fun _ => ENNReal.ofReal (t/2)) a with hpw
      have pm : Measurable (Function.uncurry pw) := by
        refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const ?_
        exact (measurable_const.indicator mlt).comp measurable_snd
      have : exG.Pay (σq q) (Measure.dirac ()) i t
          = ∫⁻ ω, pw ω.1 (ω.2 i.rev).1 ∂(μ (σq q) (Measure.dirac ()) 1) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae] with ω h
        have hq := exq i ω.1 ω.2 t ht h.1 h.2
        rw [show (ω.1, ω.2) = ω from rfl] at hq
        have hb : exG.b i (upd i t ω) = if ω.1 then 0 else t/2 := by
          have e1 : (upd i t ω).2 i = (t, (ω.2 i).2) := by simp [upd]
          show exB i ((upd i t ω).1, (upd i t ω).2 i) = _
          rw [e1]; simp only [exB, cl t ht]; rfl
        rw [hq, hb]
        cases hc : ω.1
        · by_cases hl : (ω.2 i.rev).1 < t
          · simp [hpw, hl]
          · simp [hpw, hl]
        · simp [hpw]
      rw [this, lint_coord (σq q) (Measure.dirac ()) i.rev pw pm, σq_lint]
      have h1 : ∫⁻ a, pw true a ∂τ = 0 := by simp [hpw]
      have h2 : ∫⁻ a, pw false a ∂τ = ENNReal.ofReal (t/2) * ENNReal.ofReal t := by
        simp only [hpw, Bool.false_eq_true, if_false]
        rw [lintegral_indicator_const mlt, τlt t ht.2.le]
      rw [h1, h2, mul_zero, zero_add, ← ENNReal.ofReal_mul (by linarith [ht.1]),
        ← ENNReal.ofReal_mul q1'.le]
      congr 1; ring
    -- rival below s/2
    have Hv : H (σq q) (Measure.dirac ()) exG i (s/2) = q + (1-q)*s := by
      set hw' : Bool → ℝ → ℝ≥0∞ := fun c a => if c then 1 else (Iio s).indicator 1 a with hhw
      have hm' : Measurable (Function.uncurry hw') := by
        refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const ?_
        exact (measurable_one.indicator measurableSet_Iio).comp measurable_snd
      have ms : MeasurableSet {ω : Bool × (Fin 2 → ℝ × Unit) | exG.b i.rev ω < s/2} :=
        measurableSet_lt (exG.bm _) measurable_const
      have : (μ (σq q) (Measure.dirac ()) 1) {ω | exG.b i.rev ω < s/2}
          = ENNReal.ofReal (q + (1-q)*s) := by
        rw [← lintegral_indicator_one ms]
        have : ∫⁻ ω, {ω | exG.b i.rev ω < s/2}.indicator 1 ω ∂(μ (σq q) (Measure.dirac ()) 1)
            = ∫⁻ ω, hw' ω.1 (ω.2 i.rev).1 ∂(μ (σq q) (Measure.dirac ()) 1) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae] with ω h
          have hb : exG.b i.rev ω = if ω.1 then 0 else (ω.2 i.rev).1/2 := by
            show exB i.rev (ω.1, ω.2 i.rev) = _
            simp only [exB, cl _ h.1]
          cases hc : ω.1
          · rw [hc] at hb
            simp only [Bool.false_eq_true, if_false] at hb
            simp only [hhw, Bool.false_eq_true, if_false]
            by_cases hl : (ω.2 i.rev).1 < s
            · rw [indicator_of_mem (show ω ∈ {ω | exG.b i.rev ω < s/2} by
                  show exG.b i.rev ω < s/2
                  rw [hb]; linarith),
                indicator_of_mem (show (ω.2 i.rev).1 ∈ Iio s from hl)]
              rfl
            · rw [indicator_of_notMem (show ω ∉ {ω | exG.b i.rev ω < s/2} by
                  intro h'
                  change exG.b i.rev ω < s/2 at h'
                  rw [hb] at h'; exact hl (by linarith)),
                indicator_of_notMem (show (ω.2 i.rev).1 ∉ Iio s from hl)]
          · rw [hc] at hb
            simp only [if_true] at hb
            rw [indicator_of_mem (show ω ∈ {ω | exG.b i.rev ω < s/2} by
              show exG.b i.rev ω < s/2
              rw [hb]; linarith)]
            simp [hhw]
        rw [this, lint_coord (σq q) (Measure.dirac ()) i.rev hw' hm', σq_lint]
        have h1 : ∫⁻ a, hw' true a ∂τ = 1 := by simp [hhw]
        have h2 : ∫⁻ a, hw' false a ∂τ = ENNReal.ofReal s := by
          simp only [hhw, Bool.false_eq_true, if_false]
          rw [lintegral_indicator_one measurableSet_Iio, τlt s s1]
        rw [h1, h2, mul_one, ← ENNReal.ofReal_mul q1'.le,
          ← ENNReal.ofReal_add q0 (mul_nonneg q1'.le s0.le)]
      rw [H, measureReal_def, this, ENNReal.toReal_ofReal
        (add_nonneg q0 (mul_nonneg q1'.le s0.le))]
    -- the regret
    have rn : 0 ≤ min (q*t/2) (q^2/(8*(1-q))) := by
      have := ht.1
      exact le_min (by positivity) (div_nonneg (sq_nonneg _) (by linarith))
    have h1 : 0 ≤ (t - s/2) * (q + (1-q)*s) :=
      mul_nonneg (by linarith [hs.2, ht.1]) (add_nonneg q0 (mul_nonneg q1'.le s0.le))
    have h2 : 0 ≤ (1-q)*t*(t/2) := mul_nonneg (mul_nonneg q1'.le ht.1.le) (by linarith [ht.1])
    have h3 : 0 ≤ q/2 + (1-q)*t := add_nonneg (by linarith) (mul_nonneg q1'.le ht.1.le)
    rw [Hv, W, P, max_eq_left rn, ← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_mul ht.1.le,
      ← ENNReal.ofReal_add (mul_nonneg ht.1.le h3) rn]
    refine ENNReal.ofReal_le_ofReal ?_
    have key : (t - s/2) * (q + (1-q)*s) + (1-q)*t*(t/2) - t * (q/2 + (1-q)*t)
        = (q*(t-s) - (1-q)*(t-s)^2)/2 := by ring
    have b1 : (q*(t-s) - (1-q)*(t-s)^2)/2 ≤ q*t/2 := by
      nlinarith [mul_nonneg q1'.le (sq_nonneg (t-s)), mul_nonneg q0 s0.le]
    have b2 : (q*(t-s) - (1-q)*(t-s)^2)/2 ≤ q^2/(8*(1-q)) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (q - 2*(1-q)*(t-s))]
    linarith [le_min b1 b2]
  · have one : ∀ i : Fin 2, ∫⁻ ω, ENNReal.ofReal ((min (exG.b i ω) (1/2) - (ω.2 i).1 / 2)^2)
        ∂(μ (σq q) (Measure.dirac ()) 1) = ENNReal.ofReal (q/12) := by
      intro i
      set g : Bool → ℝ → ℝ≥0∞ := fun c a => if c then ENNReal.ofReal (a^2/4) else 0 with hg
      have gm : Measurable (Function.uncurry g) := by
        refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_ measurable_const
        exact ((measurable_snd.pow_const 2).div_const 4).ennreal_ofReal
      have : ∫⁻ ω, ENNReal.ofReal ((min (exG.b i ω) (1/2) - (ω.2 i).1 / 2)^2)
          ∂(μ (σq q) (Measure.dirac ()) 1)
          = ∫⁻ ω, g ω.1 (ω.2 i).1 ∂(μ (σq q) (Measure.dirac ()) 1) := by
        refine lintegral_congr_ae ?_
        filter_upwards [type_ae (σq q) (Measure.dirac ())] with ω h
        have hb : exG.b i ω = if ω.1 then 0 else (ω.2 i).1/2 := by
          show exB i (ω.1, ω.2 i) = _
          simp only [exB, cl _ (h i)]
        rw [hb]
        cases hc : ω.1
        · have : (ω.2 i).1/2 ≤ 1/2 := by linarith [(h i).2]
          simp only [hg, Bool.false_eq_true, if_false]
          rw [min_eq_left this, sub_self, zero_pow two_ne_zero, ENNReal.ofReal_zero]
        · simp only [hg, if_true]
          rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1/2)]
          congr 1; ring
      rw [this, lint_coord (σq q) (Measure.dirac ()) i g gm, σq_lint]
      have h1 : ∫⁻ a, g true a ∂τ = ENNReal.ofReal (1/12) := by
        simp only [hg, if_true]
        rw [lint_τ (by fun_prop) (fun t _ => by positivity), intervalIntegral.integral_div,
          integral_pow]
        norm_num
      have h2 : ∫⁻ a, g false a ∂τ = 0 := by simp [hg]
      rw [h1, h2, mul_zero, add_zero, ← ENNReal.ofReal_mul q0]
      congr 1; ring
    rw [dist2, Fin.sum_univ_two, one, one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring

/-- **The hypothesis is not empty**: the equilibrium `b = t/2` has no regret. -/
theorem equilibrium_example : ∃ (σ : Measure Bool) (_ : IsProbabilityMeasure σ) (G : Play 1 Bool Unit),
    Regret σ (Measure.dirac ()) G (fun _ _ => 0) ∧ dist2 σ (Measure.dirac ()) G = 0 := by
  haveI := σq_prob (q := 0) le_rfl zero_le_one
  obtain ⟨h1, h2⟩ := example_play (q := 0) le_rfl one_pos
  refine ⟨σq 0, this, exG, ?_, by simpa using h2⟩
  have e : (fun (_ : Fin 2) (t : ℝ) => max (min (0*t/2) ((0:ℝ)^2/(8*(1-0)))) 0) = fun _ _ => 0 := by
    funext i t; simp
  rwa [e] at h1

/-- **The square root term cannot be dropped**: there is a play with `ρ < distance`. -/
theorem sqrt_term_needed : ∃ (σ : Measure Bool) (_ : IsProbabilityMeasure σ) (G : Play 1 Bool Unit)
    (r : Fin 2 → ℝ → ℝ), (∀ i, Measurable (r i)) ∧ (∀ i t, 0 ≤ r i t) ∧
    Regret σ (Measure.dirac ()) G r ∧ wreg r < dist2 σ (Measure.dirac ()) G := by
  haveI := σq_prob (q := 1/10) (by norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := example_play (q := 1/10) (by norm_num) (by norm_num)
  refine ⟨σq (1/10), this, exG, _, fun i => ?_, fun i t => le_max_right _ _, h1, ?_⟩
  · exact ((((measurable_const.mul measurable_id).div_const 2).min measurable_const).max
      measurable_const)
  rw [h2]
  have m : ∫⁻ t, ENNReal.ofReal (max (min ((1/10)*t/2) ((1/10:ℝ)^2/(8*(1-1/10)))) 0 / t) ∂τ
      = ENNReal.ofReal (1/720 * (1 + Real.log 36)) := by
    have e : ∫⁻ t, ENNReal.ofReal (max (min ((1/10)*t/2) ((1/10:ℝ)^2/(8*(1-1/10)))) 0 / t) ∂τ
        = ∫⁻ t, ENNReal.ofReal (min (1/20) ((1/720)/t)) ∂τ := by
      refine lintegral_congr_ae ?_
      filter_upwards [τ_ae_mem] with t ht
      have t0 := ht.1
      have a : (1/10:ℝ)^2/(8*(1-1/10)) = 1/720 := by norm_num
      rw [a, max_eq_left (le_min (by positivity) (by norm_num))]
      congr 1
      rw [← min_div_div_right t0.le]
      congr 1
      field_simp
      try ring
    rw [e, lint_min (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have L : Real.log 36 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (36:ℝ) < 2.7^5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have L0 : 0 ≤ Real.log 36 := Real.log_nonneg (by norm_num)
  rw [wreg, Fin.sum_univ_two, m, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)

end B81

#print axioms B81.distance_bound
#print axioms B81.distance_bound_eps
