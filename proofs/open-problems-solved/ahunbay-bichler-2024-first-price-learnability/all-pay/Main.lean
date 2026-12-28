import Mathlib

/-!
# All-pay auction with common-signal play

`k+1` bidders (`k ≥ 1`).  Outcome `ω = (s, x)`: `s` the common signal, `x i = (type, own randomness)`
of bidder `i`; types uniform on (0,1), everything independent: `μ = σ ⊗ ⊗ᵢ (τ ⊗ ρ)`.
Every bidder pays the own bid; the winner, if any, has a highest bid (any tie rule).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AP

/-- Law of a type: uniform on (0,1). -/
noncomputable def τ : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure τ := ⟨by simp [τ]⟩
instance : NullSingletonClass τ := by unfold τ; infer_instance

lemma τ_ae_mem : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo

lemma τ_Iio {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : τ (Iio y) = ENNReal.ofReal y := by
  rw [τ, Measure.restrict_apply measurableSet_Iio, inter_comm, Ioo_inter_Iio, min_eq_right h1,
    Real.volume_Ioo, sub_zero]

lemma τ_Iic2 {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : τ (Iic y) = ENNReal.ofReal y := by
  have : (Iio y : Set ℝ) =ᵐ[τ] Iic y :=
    (show (Iio y : Set ℝ) =ᵐ[volume] Iic y from Iio_ae_eq_Iic).filter_mono
      (ae_mono Measure.restrict_le_self)
  rw [← measure_congr this, τ_Iio h0 h1]

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]

/-- Common-signal play with an arbitrary tie rule.  `B i (s, type, own randomness)` is the bid,
`q i ω` the probability that `i` wins. -/
structure Play (k : ℕ) (S R : Type*) [MeasurableSpace S] [MeasurableSpace R] where
  B : Fin (k+1) → S × (ℝ × R) → ℝ
  hBm : ∀ i, Measurable (B i)
  hB0 : ∀ i y, 0 ≤ B i y
  q : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → ℝ
  hqm : ∀ i, Measurable (q i)
  hq0 : ∀ i ω, 0 ≤ q i ω
  hq1 : ∀ ω, ∑ i, q i ω ≤ 1
  hqw : ∀ i ω, q i ω ≠ 0 → ∀ j, B j (ω.1, ω.2 j) ≤ B i (ω.1, ω.2 i)

variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- Law of (type, own randomness) of one bidder. -/
noncomputable def ν : Measure (ℝ × R) := τ.prod ρ
instance : IsProbabilityMeasure (ν ρ) := by unfold ν; infer_instance
noncomputable def π (k : ℕ) : Measure (Fin (k+1) → ℝ × R) := Measure.pi fun _ => ν ρ
instance : IsProbabilityMeasure (π ρ k) := by unfold π; infer_instance
noncomputable def μ (k : ℕ) : Measure (S × (Fin (k+1) → ℝ × R)) := σ.prod (π ρ k)
instance : IsProbabilityMeasure (μ σ ρ k) := by unfold μ; infer_instance

lemma ν_fst {A : Set ℝ} (hA : MeasurableSet A) : ν ρ {y | y.1 ∈ A} = τ A := by
  have : {y : ℝ × R | y.1 ∈ A} = A ×ˢ univ := by ext; simp
  rw [this, ν, Measure.prod_prod, measure_univ, mul_one]

lemma ν_ae_fst {P : ℝ → Prop} (h : ∀ᵐ t ∂τ, P t) : ∀ᵐ y ∂(ν ρ), P y.1 :=
  (show MeasurePreserving Prod.fst (ν ρ) τ from by
    unfold ν; exact measurePreserving_fst).quasiMeasurePreserving.ae h

lemma π_ae_coord {P : ℝ × R → Prop} (i : Fin (k+1)) (h : ∀ᵐ y ∂(ν ρ), P y) :
    ∀ᵐ x ∂(π ρ k), P (x i) :=
  (measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) i).quasiMeasurePreserving.ae h

lemma π_types : ∀ᵐ x ∂(π ρ k), ∀ i, (x i).1 ∈ Ioo (0:ℝ) 1 :=
  ae_all_iff.2 fun i => π_ae_coord ρ i (ν_ae_fst ρ (ae_restrict_mem measurableSet_Ioo))

/-- All others have their type in `A`. -/
lemma π_others (i : Fin (k+1)) {A : Set ℝ} (hA : MeasurableSet A) :
    π ρ k {x | ∀ j, j ≠ i → (x j).1 ∈ A} = τ A ^ k := by
  have : {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → (x j).1 ∈ A}
      = univ.pi (Function.update (fun _ => {y : ℝ × R | y.1 ∈ A}) i univ) := by
    ext x
    simp only [mem_setOf_eq, mem_univ_pi]
    refine ⟨fun h j => ?_, fun h j hj => ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact h j hj
    · have := h j; rwa [Function.update_of_ne hj] at this
  rw [this, π, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self, measure_univ, one_mul]
  rw [Finset.prod_congr rfl (g := fun _ => τ A) fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), ν_fst ρ hA]]
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  congr 1

/-- Bidder `i` gets type `t`, keeping the own randomness. -/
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

/-- The pair (signal, draw of bidder `i`) has law `σ ⊗ ν`. -/
lemma marg (i : Fin (k+1)) :
    MeasurePreserving (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.1, ω.2 i)) (μ σ ρ k)
      (σ.prod (ν ρ)) :=
  (MeasurePreserving.id σ).prod (measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) i)

lemma lint_marg (i : Fin (k+1)) (f : S × (ℝ × R) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (ω.1, ω.2 i) ∂(μ σ ρ k) = ∫⁻ s, ∫⁻ x, f (s, x) ∂(ν ρ) ∂σ := by
  rw [(marg σ ρ i).lintegral_comp hf, lintegral_prod f hf.aemeasurable]

open Classical in
noncomputable def evenTie (B : Fin (k+1) → S × (ℝ × R) → ℝ) (i : Fin (k+1))
    (ω : S × (Fin (k+1) → ℝ × R)) : ℝ :=
  let top := Finset.univ.filter (fun i => ∀ j, B j (ω.1, ω.2 j) ≤ B i (ω.1, ω.2 i))
  if i ∈ top then (top.card : ℝ)⁻¹ else 0

lemma evenTie_sum (B : Fin (k+1) → S × (ℝ × R) → ℝ) (ω : S × (Fin (k+1) → ℝ × R)) :
    ∑ i, evenTie B i ω = 1 := by
  classical
  unfold evenTie; dsimp only
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  refine mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ?_))
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => B i (ω.1, ω.2 i))
    Finset.univ_nonempty
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => hi j (Finset.mem_univ _)⟩⟩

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
  hq1 ω := (evenTie_sum B ω).le
  hqw i ω h j := by
    unfold evenTie at h; dsimp only at h
    split at h
    · rename_i hm
      exact (Finset.mem_filter.1 hm).2 j
    · exact absurd rfl h

namespace Play
variable (G : Play k S R)

def b (i : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)) : ℝ := G.B i (ω.1, ω.2 i)
lemma bm (i) : Measurable (G.b i) :=
  (G.hBm i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- Probability that `i` wins, given type `t`. -/
noncomputable def W (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω)) ∂(μ σ ρ k)
/-- Expected payment (own bid), given type `t`. -/
noncomputable def Pay (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.b i (upd i t ω)) ∂(μ σ ρ k)
/-- Probability that all other bids are below `d`. -/
noncomputable def H (i : Fin (k+1)) (d : ℝ) : ℝ≥0∞ :=
  μ σ ρ k {ω | ∀ j, j ≠ i → G.b j ω < d}

end Play

/-! ## Uniqueness when `v(t)/t` is nondecreasing -/

/-- A value function (quantile function of the values). -/
structure Values (v : ℝ → ℝ) : Prop where
  meas : Measurable v
  pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < v t
  mono : MonotoneOn v (Ioo 0 1)
  int : IntegrableOn v (Ioo 0 1)

/-- Admissible value functions for uniqueness. -/
structure Admissible (v : ℝ → ℝ) : Prop where
  meas : Measurable v
  pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < v t
  ratio : MonotoneOn (fun t => v t / t) (Ioo 0 1)
  int : IntegrableOn v (Ioo 0 1)

lemma Admissible.toValues {v : ℝ → ℝ} (hv : Admissible v) : Values v where
  meas := hv.meas
  pos := hv.pos
  int := hv.int
  mono a ha b hb hab := by
    have h := hv.ratio ha hb hab
    simp only at h
    rw [div_le_div_iff₀ ha.1 hb.1] at h
    have : v a * a ≤ v a * b := mul_le_mul_of_nonneg_left hab (hv.pos a ha).le
    exact le_of_mul_le_mul_right (this.trans h) ha.1

/-- The usual all-pay bid with `k+1` bidders: `β(t) = k ∫₀ᵗ r^(k-1) v(r) dr`. -/
noncomputable def beta (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := ∫ r in (0:ℝ)..t, (k:ℝ) * r^(k-1) * v r

/-- `β` of the type clamped to [0,1]. -/
noncomputable def cbeta (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := beta v k (max 0 (min t 1))

/-- No regret, weak form: only the deviation to the usual bid `β(t)` of the own type. -/
def Play.NoRegretWeak (G : Play k S R) (σ : Measure S) (ρ : Measure R) (v : ℝ → ℝ) : Prop :=
  ∀ i, ∀ᵐ t ∂τ,
    ENNReal.ofReal (v t) * G.H σ ρ i (beta v k t) + G.Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal (beta v k t)

/-- `G'` is `G` except that bidder `i` always bids `d`; its tie rule is its own. -/
def Play.Deviates (G' G : Play k S R) (i : Fin (k+1)) (d : ℝ) : Prop :=
  (∀ y, G'.B i y = d) ∧ ∀ j, j ≠ i → G'.B j = G.B j

/-- The usual no-regret condition: no constant bid `d ≥ 0` gains, for a.e. type. -/
def Play.Usual (G : Play k S R) (σ : Measure S) (ρ : Measure R) (v : ℝ → ℝ) : Prop :=
  ∀ (i : Fin (k+1)) (d : ℝ), 0 ≤ d → ∀ G' : Play k S R, G'.Deviates G i d → ∀ᵐ t ∂τ,
    ENNReal.ofReal (v t) * G'.W σ ρ i t + G.Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal d

section Beta
variable {v : ℝ → ℝ} (hv : Values v) (hk : 1 ≤ k)
include hv

lemma dens_int {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun r => (k:ℝ) * r^(k-1) * v r) volume a b := by
  have h1 : IntervalIntegrable v volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hv.int
  have h2 : IntervalIntegrable (fun r => (k:ℝ) * r^(k-1) * v r) volume 0 1 :=
    h1.continuousOn_mul (by fun_prop)
  refine h2.mono_set ?_
  rw [uIcc_of_le zero_le_one]
  exact uIcc_subset_Icc ha hb

lemma beta_sub {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    beta v k b - beta v k a = ∫ r in a..b, (k:ℝ) * r^(k-1) * v r :=
  intervalIntegral.integral_interval_sub_left (dens_int hv ⟨le_rfl, zero_le_one⟩ hb)
    (dens_int hv ⟨le_rfl, zero_le_one⟩ ha)

lemma beta_cont : ContinuousOn (beta v k) (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval
    (μ := volume) (f := fun r => (k:ℝ) * r^(k-1) * v r) (a := 0) (b := 1)
    (by
      rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioo]
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
        (dens_int hv ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)))
  rwa [uIcc_of_le zero_le_one] at h

include hk
lemma beta_strict : StrictMonoOn (beta v k) (Icc 0 1) := by
  intro a ha b hb hab
  rw [← sub_pos, beta_sub hv ha hb]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (dens_int hv ha hb) (fun r hr => ?_) hab
  have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans_lt hr.1, hr.2.trans_le hb.2⟩
  have h1 : (0:ℝ) < k := by exact_mod_cast hk
  exact mul_pos (mul_pos h1 (pow_pos hr'.1 _)) (hv.pos r hr')

omit hk in
lemma beta_zero : beta v k 0 = 0 := by simp [beta]

lemma beta_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ beta v k t := by
  have := (beta_strict hv hk).monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1
  rwa [beta_zero hv] at this

omit hv hk in
lemma clamp_mem (t : ℝ) : max 0 (min t 1) ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
omit hv hk in
lemma clamp_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : max 0 (min t 1) = t := by
  rw [min_eq_left ht.2, max_eq_right ht.1]

omit hk in
lemma cbeta_eq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : cbeta v k t = beta v k t := by
  rw [cbeta, clamp_eq (Ioo_subset_Icc_self ht)]

omit hk in
lemma cbeta_cont : Continuous (cbeta v k) :=
  (beta_cont hv).comp_continuous (by fun_prop) (fun t => clamp_mem t)

lemma cbeta_mono : Monotone (cbeta v k) := fun a b hab =>
  (beta_strict hv hk).monotoneOn (clamp_mem a) (clamp_mem b)
    (max_le_max le_rfl (min_le_min hab le_rfl))

lemma cbeta_nonneg (t : ℝ) : 0 ≤ cbeta v k t := beta_nonneg hv hk (clamp_mem t)

/-- `∫ β'` over an initial segment. -/
lemma lint_dens {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∫⁻ y, (Iic t).indicator (fun y => ENNReal.ofReal ((k:ℝ) * y^(k-1) * v y)) y ∂τ
      = ENNReal.ofReal (beta v k t) := by
  have hset : Iic t ∩ Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 t := by
    have h1 : ∀ᵐ y : ℝ ∂volume, y ≠ 1 := by simp [ae_iff]
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (t := ∅) (fun y hy => ?_) measure_empty
      exact hy.2 ⟨hy.1.2.1, hy.1.1⟩
    · refine measure_mono_null (t := {(1:ℝ)}) (fun y hy => ?_) (by simp)
      by_contra h
      exact hy.2 ⟨hy.1.2, hy.1.1, lt_of_le_of_ne (hy.1.2.trans ht.2) h⟩
  rw [lintegral_indicator measurableSet_Iic, τ, Measure.restrict_restrict measurableSet_Iic,
    setLIntegral_congr hset, beta, intervalIntegral.integral_of_le ht.1]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
  · exact (dens_int hv (k := k) ⟨le_rfl, zero_le_one⟩ ht).1
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    have h1 : ∀ᵐ y : ℝ ∂volume, y ≠ 1 := by
      simp [ae_iff]
    filter_upwards [h1] with y hy1 hy
    have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1, lt_of_le_of_ne (hy.2.trans ht.2) hy1⟩
    have := (hv.pos y hy').le
    have := hy'.1.le
    simp only [Pi.zero_apply]; positivity

/-- A bid `b` is at least `∫ β'(y) 1{β(y) ≤ b} dy`. -/
lemma layer_le {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ y, {y | cbeta v k y ≤ b}.indicator
      (fun y => ENNReal.ofReal ((k:ℝ) * y^(k-1) * v y)) y ∂τ ≤ ENNReal.ofReal b := by
  set A : Set ℝ := Icc 0 1 ∩ cbeta v k ⁻¹' Iic b with hA
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_Iic.preimage (cbeta_cont hv))
  have h0 : (0:ℝ) ∈ A := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    change cbeta v k 0 ≤ b
    rw [cbeta, clamp_eq ⟨le_rfl, zero_le_one⟩, beta_zero hv]; exact hb
  have hm := hAc.sSup_mem ⟨0, h0⟩
  have hle : beta v k (sSup A) ≤ b := by
    have h2 : cbeta v k (sSup A) ≤ b := hm.2
    rwa [cbeta, clamp_eq hm.1] at h2
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
  rw [← lint_dens hv hk hm.1]
  refine lintegral_mono_ae ?_
  filter_upwards [τ_ae_mem] with y hy
  by_cases h : cbeta v k y ≤ b
  · have hyA : y ∈ A := ⟨Ioo_subset_Icc_self hy, h⟩
    have : y ∈ Iic (sSup A) := le_csSup hAc.bddAbove hyA
    rw [indicator_of_mem (show y ∈ {y | cbeta v k y ≤ b} from h), indicator_of_mem this]
  · rw [indicator_of_notMem (show y ∉ {y | cbeta v k y ≤ b} from h)]
    exact zero_le

end Beta

lemma v_mono {v : ℝ → ℝ} (hv : Admissible v) : MonotoneOn v (Ioo 0 1) := hv.toValues.mono

/-! ### The two bathtub facts for the weight `1/t` -/

/-- `E[1{c ≤ t}/t] = -log c`. -/
lemma lint_inv {c : ℝ} (h0 : 0 < c) (h1 : c ≤ 1) :
    ∫⁻ t, (Ici c).indicator (fun t => ENNReal.ofReal t⁻¹) t ∂τ = ENNReal.ofReal (-Real.log c) := by
  have hset : Ici c ∩ Ioo (0:ℝ) 1 =ᵐ[volume] Ioc c 1 := by
    have e : Ici c ∩ Ioo (0:ℝ) 1 = Ico c 1 := by
      ext a
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h0.trans_le h.1, h.2⟩⟩
    rw [e]; exact Ico_ae_eq_Ioc
  rw [lintegral_indicator measurableSet_Ici, τ, Measure.restrict_restrict measurableSet_Ici,
    setLIntegral_congr hset]
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume c 1 := by
    refine intervalIntegral.intervalIntegrable_inv (fun x hx => ?_) continuousOn_id
    rw [uIcc_of_le h1] at hx
    exact (h0.trans_le hx.1).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1, ← intervalIntegral.integral_of_le h1,
    integral_inv_of_pos h0 one_pos, one_div, Real.log_inv]
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall (fun x hx => ?_)
  have := h0.trans hx.1
  simp only [Pi.zero_apply]; positivity

lemma lint_inv_top : ∫⁻ t, ENNReal.ofReal t⁻¹ ∂τ = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le (fun r => ?_)
  set c := Real.exp (-(r:ℝ)) with hc
  have h0 : 0 < c := Real.exp_pos _
  have h1 : c ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 r.2)
  have h := lint_inv h0 h1
  rw [hc, Real.log_exp, neg_neg, ENNReal.ofReal_coe_nnreal] at h
  rw [← h]
  exact lintegral_mono (indicator_le_self _ _)

/-- The exchange inequality: `1_A/t + 1{c≤t}/c ≥ 1{c≤t}/t + 1_A/c`. -/
lemma exch {A : Set (ℝ × R)} {c : ℝ} (hc : 0 < c) (x : ℝ × R) (hx : 0 < x.1) :
    (Ici c).indicator (fun t => ENNReal.ofReal t⁻¹) x.1
        + A.indicator (fun _ => ENNReal.ofReal c⁻¹) x
      ≤ A.indicator (fun x => ENNReal.ofReal x.1⁻¹) x
        + (Ici c).indicator (fun _ => ENNReal.ofReal c⁻¹) x.1 := by
  by_cases hA : x ∈ A <;> by_cases ht : x.1 ∈ Ici c
  · simp only [indicator_of_mem hA, indicator_of_mem ht, le_rfl]
  · simp only [indicator_of_mem hA, indicator_of_notMem ht, zero_add, add_zero]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hx (le_of_lt (not_le.1 ht)))
  · simp only [indicator_of_notMem hA, indicator_of_mem ht, zero_add, add_zero]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hc ht)
  · simp only [indicator_of_notMem hA, indicator_of_notMem ht, le_rfl]

/-- A set of draws of probability `1-c` has `E[1_A/t] ≥ -log c`; if equality holds, `A` is the
set of the types above `c`. -/
lemma bathtub {A : Set (ℝ × R)} (hA : MeasurableSet A) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hmass : ν ρ A = ENNReal.ofReal (1-c)) :
    ENNReal.ofReal (-Real.log c) ≤ ∫⁻ x, A.indicator (fun x => ENNReal.ofReal x.1⁻¹) x ∂(ν ρ) ∧
    (∫⁻ x, A.indicator (fun x => ENNReal.ofReal x.1⁻¹) x ∂(ν ρ) = ENNReal.ofReal (-Real.log c) →
      ∀ᵐ x ∂(ν ρ), x ∈ A ↔ c ≤ x.1) := by
  set f := fun x : ℝ × R => (Ici c).indicator (fun t => ENNReal.ofReal t⁻¹) x.1
    + A.indicator (fun _ => ENNReal.ofReal c⁻¹) x with hf
  set g := fun x : ℝ × R => A.indicator (fun x => ENNReal.ofReal x.1⁻¹) x
    + (Ici c).indicator (fun _ => ENNReal.ofReal c⁻¹) x.1 with hg
  have hinv : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := measurable_inv.ennreal_ofReal
  have m1 : Measurable (fun x : ℝ × R => (Ici c).indicator (fun t => ENNReal.ofReal t⁻¹) x.1) :=
    (hinv.indicator measurableSet_Ici).comp measurable_fst
  have m2 : Measurable (A.indicator (fun x : ℝ × R => ENNReal.ofReal x.1⁻¹)) :=
    (hinv.comp measurable_fst).indicator hA
  have hfle : f ≤ᵐ[ν ρ] g :=
    (ν_ae_fst ρ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem).mono (fun x hx => exch hc x hx.1)
  have hfm : Measurable f := m1.add (measurable_const.indicator hA)
  have hIci : τ (Ici c) = ENNReal.ofReal (1-c) := by
    have e : Ici c ∩ Ioo (0:ℝ) 1 = Ico c 1 := by
      ext a
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hc.trans_le h.1, h.2⟩⟩
    rw [τ, Measure.restrict_apply measurableSet_Ici, e, Real.volume_Ico]
  have hK : ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1-c) ≠ ⊤ := by finiteness
  have hIf : ∫⁻ x, f x ∂(ν ρ)
      = ENNReal.ofReal (-Real.log c) + ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1-c) := by
    rw [hf, lintegral_add_left m1, lintegral_indicator_const hA, hmass]
    congr 1
    rw [← lint_inv hc hc1]
    exact (show MeasurePreserving Prod.fst (ν ρ) τ from by
      unfold ν; exact measurePreserving_fst).lintegral_comp (hinv.indicator measurableSet_Ici)
  have hIg : ∫⁻ x, g x ∂(ν ρ)
      = (∫⁻ x, A.indicator (fun x => ENNReal.ofReal x.1⁻¹) x ∂(ν ρ))
        + ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1-c) := by
    rw [hg, lintegral_add_left m2]
    congr 1
    have : (fun x : ℝ × R => (Ici c).indicator (fun _ => ENNReal.ofReal c⁻¹) x.1)
        = {x : ℝ × R | x.1 ∈ Ici c}.indicator (fun _ => ENNReal.ofReal c⁻¹) := rfl
    have hm : MeasurableSet {x : ℝ × R | x.1 ∈ Ici c} := measurableSet_Ici.preimage measurable_fst
    rw [this, lintegral_indicator_const hm, ν_fst ρ measurableSet_Ici, hIci]
  have hle := lintegral_mono_ae hfle
  rw [hIf, hIg] at hle
  refine ⟨(ENNReal.add_le_add_iff_right hK).1 hle, fun heq => ?_⟩
  have hfg : f =ᵐ[ν ρ] g := by
    refine ae_eq_of_ae_le_of_lintegral_le hfle ?_ (m2.add ?_).aemeasurable ?_
    · rw [hIf]; finiteness
    · exact (measurable_const.indicator measurableSet_Ici).comp measurable_fst
    · rw [hIf, hIg, heq]
  have hne : ∀ᵐ x ∂(ν ρ), x.1 ≠ c := ν_ae_fst ρ (P := fun t => t ≠ c) (by simp [ae_iff])
  filter_upwards [hfg, hne, ν_ae_fst ρ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem] with x h hx hx0
  have hx0 := hx0.1
  by_cases h1 : x ∈ A <;> by_cases h2 : c ≤ x.1
  · exact iff_of_true h1 h2
  · have h2' : x.1 ∉ Ici c := h2
    simp only [hf, hg, indicator_of_mem h1, indicator_of_notMem h2', zero_add, add_zero] at h
    have := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h
    exact absurd (inv_inj.1 this).symm hx
  · have h2' : x.1 ∈ Ici c := h2
    simp only [hf, hg, indicator_of_notMem h1, indicator_of_mem h2', zero_add, add_zero] at h
    have := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h
    exact absurd (inv_inj.1 this) hx
  · exact iff_of_false h1 h2

/-! ### The level inequality -/

/-- `Σ_i Π_{j≠i} x_j ≥ N + (N-1) Σ log x_i`, with equality only at `x = 1`. -/
lemma level (hk : 1 ≤ k) (x : Fin (k+1) → ℝ) (hx : ∀ i, 0 < x i) :
    (k+1:ℝ) + k * ∑ i, Real.log (x i) ≤ ∑ i, ∏ j ∈ Finset.univ.erase i, x j ∧
    (∑ i, ∏ j ∈ Finset.univ.erase i, x j ≤ (k+1:ℝ) + k * ∑ i, Real.log (x i) → ∀ i, x i = 1) := by
  have hP : ∀ i, ∏ j ∈ Finset.univ.erase i, x j
      = Real.exp (∑ j ∈ Finset.univ.erase i, Real.log (x j)) := fun i => by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl (fun j _ => (Real.exp_log (hx j)).symm)
  have hsum : ∑ i, (1 + ∑ j ∈ Finset.univ.erase i, Real.log (x j))
      = (k+1:ℝ) + k * ∑ i, Real.log (x i) := by
    have e : ∀ i : Fin (k+1), ∑ j ∈ Finset.univ.erase i, Real.log (x j)
        = (∑ j, Real.log (x j)) - Real.log (x i) := fun i =>
      Finset.sum_erase_eq_sub (Finset.mem_univ i)
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hle : ∀ i ∈ Finset.univ, 1 + ∑ j ∈ Finset.univ.erase i, Real.log (x j)
      ≤ ∏ j ∈ Finset.univ.erase i, x j := fun i _ => by
    rw [hP i, add_comm]; exact Real.add_one_le_exp _
  refine ⟨hsum ▸ Finset.sum_le_sum hle, fun h i => ?_⟩
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1
    (le_antisymm (Finset.sum_le_sum hle) (h.trans_eq hsum.symm))
  have h0 : ∀ i, ∑ j ∈ Finset.univ.erase i, Real.log (x j) = 0 := by
    intro i
    have h1 := heq i (Finset.mem_univ i)
    rw [hP i] at h1
    by_contra hne
    have := Real.add_one_lt_exp hne
    linarith
  have h1 : ∀ i, Real.log (x i) = ∑ j, Real.log (x j) := by
    intro i
    have := h0 i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at this
    linarith
  have h2 : ∑ j, Real.log (x j) = 0 := by
    have e : ∑ i : Fin (k+1), Real.log (x i) = (k+1:ℝ) * ∑ j, Real.log (x j) := by
      conv_lhs => rw [Finset.sum_congr rfl (fun i _ => h1 i)]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; rfl
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have : (k:ℝ) * ∑ j, Real.log (x j) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have h3 : Real.log (x i) = 0 := (h1 i).trans h2
  rw [← Real.exp_log (hx i), h3, Real.exp_zero]

/-! ### Uniqueness -/

section Main
variable {v : ℝ → ℝ} (hv : Admissible v) (hk : 1 ≤ k) (G : Play k S R)

/-- `1/v`. -/
noncomputable def gv (v : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (v t)⁻¹
/-- `β'`. -/
noncomputable def wv (v : ℝ → ℝ) (k : ℕ) (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((k:ℝ) * y^(k-1) * v y)
/-- `Λ(y) = E[1{y ≤ t}/v(t)]`. -/
noncomputable def Lam (v : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ := ∫⁻ t, (Ici y).indicator (gv v) t ∂τ

/-- Probability that `j` bids below `β(y)`, given the signal. -/
noncomputable def cj (j : Fin (k+1)) (z : S × ℝ) : ℝ≥0∞ :=
  ν ρ {x | G.B j (z.1, x) < cbeta v k z.2}
/-- `E[1{i bids at least β(y)}/v(t_i)]`, given the signal. -/
noncomputable def Ej (i : Fin (k+1)) (z : S × ℝ) : ℝ≥0∞ :=
  ∫⁻ x, {x | cbeta v k z.2 ≤ G.B i (z.1, x)}.indicator (fun x => gv v x.1) x ∂(ν ρ)
noncomputable def Fs (z : S × ℝ) : ℝ≥0∞ :=
  ∑ i, ∏ j ∈ Finset.univ.erase i, cj ρ (v := v) G j z + wv v k z.2 * ∑ i, Ej ρ (v := v) G i z
noncomputable def Dy (v : ℝ → ℝ) (k : ℕ) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((k+1:ℝ) * y^k) + (k+1 : ℕ) * (wv v k y * Lam v y)

include hv
lemma gvm : Measurable (gv v) := hv.meas.inv.ennreal_ofReal
lemma wvm : Measurable (wv v k) := by
  unfold wv; have := hv.meas; fun_prop
lemma Lam_anti : Antitone (Lam v) := fun a b h =>
  lintegral_mono (fun t => indicator_le_indicator_of_subset (Ici_subset_Ici.2 h)
    (fun _ => zero_le) t)
lemma Dym : Measurable (Dy v k) :=
  (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal.add
    (measurable_const.mul ((wvm hv).mul (Lam_anti hv).measurable))

include hk
lemma bsetm (i : Fin (k+1)) :
    MeasurableSet {p : (S × ℝ) × (ℝ × R) | cbeta v k p.1.2 ≤ G.B i (p.1.1, p.2)} :=
  measurableSet_le ((cbeta_cont hv.toValues).measurable.comp (measurable_snd.comp measurable_fst))
    ((G.hBm i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

lemma cjm (j : Fin (k+1)) : Measurable (cj ρ (v := v) G j) := by
  have h : MeasurableSet {p : (S × ℝ) × (ℝ × R) | G.B j (p.1.1, p.2) < cbeta v k p.1.2} :=
    measurableSet_lt ((G.hBm j).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      ((cbeta_cont hv.toValues).measurable.comp (measurable_snd.comp measurable_fst))
  exact measurable_measure_prodMk_left h

lemma Ejm (i : Fin (k+1)) : Measurable (Ej ρ (v := v) G i) := by
  have h : Measurable (fun p : (S × ℝ) × (ℝ × R) =>
      {p : (S × ℝ) × (ℝ × R) | cbeta v k p.1.2 ≤ G.B i (p.1.1, p.2)}.indicator
        (fun p => gv v p.2.1) p) :=
    ((gvm hv).comp (measurable_fst.comp measurable_snd)).indicator (bsetm hv hk G i)
  exact h.lintegral_prod_right'

lemma Fsm : Measurable (Fs ρ (v := v) G) := by
  refine Measurable.add (Finset.measurable_fun_sum _ (fun i _ =>
    Finset.measurable_fun_prod _ (fun j _ => cjm ρ hv hk G j)))
    (((wvm hv).comp measurable_snd).mul (Finset.measurable_fun_sum _
      (fun i _ => Ejm ρ hv hk G i)))

omit hv hk in
/-- `∫ (k+1) y^k = 1`. -/
lemma lint_pow : ∫⁻ y, ENNReal.ofReal ((k+1:ℝ) * y^k) ∂τ = 1 := by
  rw [τ, setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_pow]
  · rw [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, mul_one_div_cancel (by positivity),
      ENNReal.ofReal_one]
  · exact (Continuous.integrableOn_Ioc (by fun_prop))
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall (fun y hy => ?_)
    have := hy.1
    simp only [Pi.zero_apply]; positivity

/-- `C = ∫ β/v`. -/
noncomputable def Cv (v : ℝ → ℝ) (k : ℕ) : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (beta v k t) * gv v t ∂τ

lemma Cv_le : Cv v k ≤ 1 := by
  have : ∀ᵐ t ∂τ, ENNReal.ofReal (beta v k t) * gv v t ≤ 1 := by
    filter_upwards [τ_ae_mem] with t ht
    have hvt := hv.pos t ht
    have h1 : beta v k t ≤ v t * t^k := by
      have htI := Ioo_subset_Icc_self ht
      have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have e : v t * t^k = ∫ r in (0:ℝ)..t, v t * ((k:ℝ) * r^(k-1)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_pow]
        have : k - 1 + 1 = k := Nat.sub_add_cancel hk
        rw [this, zero_pow (by omega), sub_zero]
        have hk0 : (k:ℝ) ≠ 0 := by positivity
        have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
        rw [this]; field_simp
      rw [e, beta]
      refine intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le (dens_int hv.toValues h0 htI)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r hr => ?_)
      have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1, hr.2.trans ht.2⟩
      have := v_mono hv hr' ht hr.2.le
      have : 0 ≤ (k:ℝ) * r^(k-1) := by have := hr.1; positivity
      nlinarith
    have h2 : beta v k t ≤ v t :=
      h1.trans (mul_le_of_le_one_right hvt.le (pow_le_one₀ ht.1.le ht.2.le))
    rw [gv, ← ENNReal.ofReal_mul (beta_nonneg hv.toValues hk (Ioo_subset_Icc_self ht))]
    refine ENNReal.ofReal_le_one.2 ?_
    rw [mul_inv_le_iff₀ hvt, one_mul]; exact h2
  refine (lintegral_mono_ae this).trans ?_
  simp

/-- `∫ β' Λ = C`. -/
lemma lint_wLam : ∫⁻ y, wv v k y * Lam v y ∂τ = Cv v k := by
  have hm : Measurable (fun p : ℝ × ℝ => wv v k p.1 *
      (Ici p.1).indicator (gv v) p.2) := by
    refine ((wvm hv).comp measurable_fst).mul ?_
    have : (fun p : ℝ × ℝ => (Ici p.1).indicator (gv v) p.2)
        = {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => gv v p.2) := by
      funext p; simp [indicator, Set.mem_Ici]
    rw [this]
    exact ((gvm hv).comp measurable_snd).indicator (measurableSet_le measurable_fst measurable_snd)
  calc ∫⁻ y, wv v k y * Lam v y ∂τ
      = ∫⁻ y, ∫⁻ t, wv v k y * (Ici y).indicator (gv v) t ∂τ ∂τ := by
        refine lintegral_congr (fun y => ?_)
        rw [lintegral_const_mul _ ((gvm hv).indicator measurableSet_Ici), Lam]
    _ = ∫⁻ t, ∫⁻ y, wv v k y * (Ici y).indicator (gv v) t ∂τ ∂τ :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = Cv v k := by
        refine lintegral_congr_ae ?_
        filter_upwards [τ_ae_mem] with t ht
        have e : ∀ y, wv v k y * (Ici y).indicator (gv v) t
            = (Iic t).indicator (wv v k) y * gv v t := by
          intro y
          by_cases h : y ≤ t
          · rw [indicator_of_mem (show t ∈ Ici y from h), indicator_of_mem (show y ∈ Iic t from h)]
          · rw [indicator_of_notMem (show t ∉ Ici y from h),
              indicator_of_notMem (show y ∉ Iic t from h), mul_zero, zero_mul]
        simp only [e]
        rw [lintegral_mul_const _ ((wvm hv).indicator measurableSet_Iic)]
        congr 1
        exact lint_dens hv.toValues hk (Ioo_subset_Icc_self ht)

lemma lint_Dy : ∫⁻ y, Dy v k y ∂τ = 1 + (k+1 : ℕ) * Cv v k := by
  have hm : Measurable (fun y : ℝ => ENNReal.ofReal ((k+1:ℝ) * y^k)) := by fun_prop
  unfold Dy
  rw [lintegral_add_left hm, lint_pow, lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    lint_wLam hv hk]

/-- The level inequality at one signal and one `y`, with its equality case. -/
lemma level_bound (s : S) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    Dy v k y ≤ Fs ρ (v := v) G (s, y) ∧
    (Fs ρ (v := v) G (s, y) ≤ Dy v k y →
      ∀ i, ∀ᵐ x ∂(ν ρ), cbeta v k y ≤ G.B i (s, x) ↔ y ≤ x.1) := by
  have hvy := hv.pos y hy
  have hy0 := hy.1
  set κ : ℝ := y / v y with hκ
  have hκ0 : 0 < κ := div_pos hy0 hvy
  set w : ℝ := (k:ℝ) * y^(k-1) * v y with hw
  have hw0 : 0 < w := by
    have : (0:ℝ) < k := by exact_mod_cast hk
    positivity
  have hwκ : w * κ = k * y^k := by
    have : y^k = y^(k-1) * y := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [this, hw, hκ]; field_simp
  by_cases htop : Fs ρ (v := v) G (s, y) = ⊤
  · refine ⟨htop ▸ le_top, fun h => absurd (top_le_iff.1 (htop ▸ h)) ?_⟩
    have : Lam v y ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (v y)⁻¹)) ?_
      refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (v y)⁻¹) ?_) (by simp)
      filter_upwards [τ_ae_mem] with t ht
      by_cases h : t ∈ Ici y
      · rw [indicator_of_mem h]
        refine ENNReal.ofReal_le_ofReal (inv_anti₀ hvy ?_)
        exact v_mono hv hy ht h
      · rw [indicator_of_notMem h]; exact zero_le
    unfold Dy wv
    finiteness
  -- the facts for one bidder
  set A : Fin (k+1) → Set (ℝ × R) := fun i => {x | G.B i (s, x) < cbeta v k y} with hA
  have hAm : ∀ i, MeasurableSet (A i) := fun i =>
    measurableSet_lt ((G.hBm i).comp measurable_prodMk_left) measurable_const
  have hAc : ∀ i, (A i)ᶜ = {x | cbeta v k y ≤ G.B i (s, x)} := fun i => by
    ext x; simp [hA, not_lt]
  set J : Fin (k+1) → ℝ≥0∞ := fun i =>
    ∫⁻ x, (A i)ᶜ.indicator (fun x => ENNReal.ofReal x.1⁻¹) x ∂(ν ρ) with hJ
  have hE : ∀ i, Ej ρ (v := v) G i (s, y)
      = ∫⁻ x, (A i)ᶜ.indicator (fun x => gv v x.1) x ∂(ν ρ) := fun i => by
    rw [hAc]; rfl
  have hfst : MeasurePreserving Prod.fst (ν ρ) τ := by unfold ν; exact measurePreserving_fst
  -- E[1_A/v] + κ (-log y) ≥ Λ(y) + κ E[1_A/t]
  have hstar : ∀ i, Lam v y + ENNReal.ofReal κ * J i
      ≤ Ej ρ (v := v) G i (s, y) + ENNReal.ofReal κ * ENNReal.ofReal (-Real.log y) := by
    intro i
    have hinv : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := measurable_inv.ennreal_ofReal
    have m1 : Measurable (fun x : ℝ × R => (Ici y).indicator (gv v) x.1) :=
      ((gvm hv).indicator measurableSet_Ici).comp measurable_fst
    have m2 : Measurable (fun x : ℝ × R => (A i)ᶜ.indicator (fun x => gv v x.1) x) :=
      ((gvm hv).comp measurable_fst).indicator (hAm i).compl
    have m3 : Measurable (fun x : ℝ × R => (A i)ᶜ.indicator (fun x => ENNReal.ofReal x.1⁻¹) x) :=
      (hinv.comp measurable_fst).indicator (hAm i).compl
    have m4 : Measurable (fun x : ℝ × R =>
        (Ici y).indicator (fun t => ENNReal.ofReal t⁻¹) x.1) :=
      (hinv.indicator measurableSet_Ici).comp measurable_fst
    have hpt : ∀ᵐ x ∂(ν ρ), (Ici y).indicator (gv v) x.1
          + ENNReal.ofReal κ * (A i)ᶜ.indicator (fun x => ENNReal.ofReal x.1⁻¹) x
        ≤ (A i)ᶜ.indicator (fun x => gv v x.1) x
          + ENNReal.ofReal κ * (Ici y).indicator (fun t => ENNReal.ofReal t⁻¹) x.1 := by
      filter_upwards [ν_ae_fst ρ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem] with x hx
      have hx0 := hx.1
      have hvx := hv.pos _ hx
      have hr := hv.ratio
      have key : ∀ {a b : ℝ}, a ∈ Ioo (0:ℝ) 1 → b ∈ Ioo (0:ℝ) 1 → a ≤ b →
          (v b)⁻¹ ≤ (a / v a) * b⁻¹ := by
        intro a b ha hb hab
        have h := hr ha hb hab
        simp only at h
        rw [div_le_div_iff₀ ha.1 hb.1] at h
        have hva := hv.pos a ha
        have hvb := hv.pos b hb
        have hb0 := hb.1
        have ha0 := ha.1
        rw [show a / v a * b⁻¹ = a / (v a * b) by field_simp, inv_eq_one_div,
          div_le_div_iff₀ hvb (mul_pos hva hb0)]
        nlinarith
      have e : ∀ t : ℝ, ENNReal.ofReal κ * ENNReal.ofReal t⁻¹ = ENNReal.ofReal (κ * t⁻¹) :=
        fun t => (ENNReal.ofReal_mul hκ0.le).symm
      by_cases h1 : x ∈ (A i)ᶜ <;> by_cases h2 : y ≤ x.1
      · have h2' : x.1 ∈ Ici y := h2
        simp only [indicator_of_mem h1, indicator_of_mem h2', le_rfl]
      · have h2' : x.1 ∉ Ici y := h2
        simp only [indicator_of_mem h1, indicator_of_notMem h2', mul_zero, zero_add, add_zero, e, gv]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := hr hx hy (le_of_lt (not_le.1 h2))
        simp only at h
        rw [div_le_div_iff₀ hx0 hy0] at h
        rw [hκ, ← div_eq_mul_inv, div_div, inv_eq_one_div,
          div_le_div_iff₀ (mul_pos hvy hx0) hvx]
        nlinarith
      · have h2' : x.1 ∈ Ici y := h2
        simp only [indicator_of_notMem h1, indicator_of_mem h2', mul_zero, zero_add, add_zero, e, gv]
        exact ENNReal.ofReal_le_ofReal (key hy hx h2)
      · have h2' : x.1 ∉ Ici y := h2
        simp only [indicator_of_notMem h1, indicator_of_notMem h2', mul_zero, le_rfl]
    have h := lintegral_mono_ae hpt
    rw [lintegral_add_left m1, lintegral_add_left m2,
      lintegral_const_mul _ m3, lintegral_const_mul _ m4, ← hE] at h
    have e1 : ∫⁻ x, (Ici y).indicator (gv v) x.1 ∂(ν ρ) = Lam v y :=
      hfst.lintegral_comp ((gvm hv).indicator measurableSet_Ici)
    have e2 : ∫⁻ x, (Ici y).indicator (fun t => ENNReal.ofReal t⁻¹) x.1 ∂(ν ρ)
        = ENNReal.ofReal (-Real.log y) := by
      rw [← lint_inv hy0 hy.2.le]
      exact hfst.lintegral_comp (hinv.indicator measurableSet_Ici)
    rwa [e1, e2] at h
  have hEfin : ∀ i, Ej ρ (v := v) G i (s, y) ≠ ⊤ := by
    intro i h
    refine htop ?_
    have hs : ∑ i, Ej ρ (v := v) G i (s, y) = ⊤ :=
      ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ _, h⟩
    have hwv : wv v k y ≠ 0 := by
      rw [wv, ← hw]; exact (ENNReal.ofReal_pos.2 hw0).ne'
    unfold Fs; dsimp only
    rw [hs, ENNReal.mul_top hwv, add_top]
  have hL : Lam v y ≠ ⊤ := by
    intro h
    have := hstar 0
    rw [h, top_add, top_le_iff] at this
    exact (ENNReal.add_ne_top.2 ⟨hEfin 0, by finiteness⟩) this
  have hJfin : ∀ i, J i ≠ ⊤ := by
    intro i h
    have := hstar i
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ0).ne', add_top, top_le_iff] at this
    exact (ENNReal.add_ne_top.2 ⟨hEfin i, by finiteness⟩) this
  -- the probability of bidding below β(y)
  set c : Fin (k+1) → ℝ := fun i => (ν ρ).real (A i) with hc
  have hcj : ∀ i, cj ρ (v := v) G i (s, y) = ENNReal.ofReal (c i) := fun i =>
    (ofReal_measureReal).symm
  have hc1 : ∀ i, c i ≤ 1 := fun i => measureReal_le_one
  have hmass : ∀ i, ν ρ (A i)ᶜ = ENNReal.ofReal (1 - c i) := fun i => by
    rw [← ofReal_measureReal, probReal_compl_eq_one_sub (hAm i)]
  have hc0 : ∀ i, 0 < c i := by
    intro i
    refine lt_of_le_of_ne measureReal_nonneg (fun h => hJfin i ?_)
    have h0 : ν ρ (A i) = 0 := by
      rw [← ofReal_measureReal, ← show c i = (ν ρ).real (A i) from rfl, ← h, ENNReal.ofReal_zero]
    have : J i = ∫⁻ x, ENNReal.ofReal x.1⁻¹ ∂(ν ρ) := by
      refine lintegral_congr_ae ?_
      have : ∀ᵐ x ∂(ν ρ), x ∈ (A i)ᶜ := compl_mem_ae_iff.2 h0
      filter_upwards [this] with x hx
      rw [indicator_of_mem hx]
    rw [this, ← lint_inv_top]
    exact hfst.lintegral_comp measurable_inv.ennreal_ofReal
  have hbt := fun i => bathtub ρ (hAm i).compl (hc0 i) (hc1 i) (hmass i)
  set e : Fin (k+1) → ℝ := fun i => (Ej ρ (v := v) G i (s, y)).toReal with he
  set l : ℝ := (Lam v y).toReal with hl
  set j : Fin (k+1) → ℝ := fun i => (J i).toReal with hj
  have hlogy : 0 ≤ -Real.log y := neg_nonneg.2 (Real.log_nonpos hy0.le hy.2.le)
  have hstar' : ∀ i, l + κ * j i ≤ e i + κ * (-Real.log y) := by
    intro i
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hEfin i, by finiteness⟩) (hstar i)
    rw [ENNReal.toReal_add hL (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hJfin i)),
      ENNReal.toReal_add (hEfin i) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hκ0.le, ENNReal.toReal_ofReal hlogy] at h
    exact h
  have hjc : ∀ i, -Real.log (c i) ≤ j i := fun i => by
    have h := ENNReal.toReal_mono (hJfin i) (hbt i).1
    rwa [ENNReal.toReal_ofReal (neg_nonneg.2 (Real.log_nonpos (hc0 i).le (hc1 i)))] at h
  have hei : ∀ i, l + κ * (Real.log y - Real.log (c i)) ≤ e i := fun i => by
    have h1 := hstar' i
    have h2 := mul_le_mul_of_nonneg_left (hjc i) hκ0.le
    linear_combination h1 + h2
  have hlev := level hk (fun i => c i / y) (fun i => div_pos (hc0 i) hy0)
  have hlog : ∀ i, Real.log (c i / y) = Real.log (c i) - Real.log y := fun i =>
    Real.log_div (hc0 i).ne' hy0.ne'
  have hprod : ∀ i, ∏ j ∈ Finset.univ.erase i, c j
      = y^k * ∏ j ∈ Finset.univ.erase i, c j / y := by
    intro i
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin, Nat.add_sub_cancel]
    field_simp
  set P : ℝ := ∑ i, ∏ j ∈ Finset.univ.erase i, c j / y with hP
  set L : ℝ := ∑ i, Real.log (c i / y) with hLL
  have hsP : ∑ i, ∏ j ∈ Finset.univ.erase i, c j = y^k * P := by
    rw [hP, Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hprod i)
  have hse : (k+1:ℝ) * l - κ * L ≤ ∑ i, e i := by
    have : ∑ i : Fin (k+1), (l - κ * Real.log (c i / y)) ≤ ∑ i, e i :=
      Finset.sum_le_sum (fun i _ => by
        rw [hlog]; linear_combination hei i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul] at this
    push_cast at this; exact this
  have hF : Fs ρ (v := v) G (s, y) = ENNReal.ofReal (y^k * P + w * ∑ i, e i) := by
    have hc00 : ∀ i, 0 ≤ ∏ j ∈ Finset.univ.erase i, c j := fun i =>
      Finset.prod_nonneg (fun j _ => (hc0 j).le)
    have he0 : ∀ i, 0 ≤ e i := fun i => ENNReal.toReal_nonneg
    rw [← hsP, ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => hc00 i))
      (mul_nonneg hw0.le (Finset.sum_nonneg (fun i _ => he0 i))),
      ENNReal.ofReal_mul hw0.le, ENNReal.ofReal_sum_of_nonneg (fun i _ => hc00 i),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => he0 i)]
    unfold Fs; dsimp only
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => (hc0 j).le)]
      exact Finset.prod_congr rfl (fun j _ => hcj j)
    · congr 1
      exact Finset.sum_congr rfl (fun i _ => (ENNReal.ofReal_toReal (hEfin i)).symm)
  have hl0 : 0 ≤ l := ENNReal.toReal_nonneg
  have hD : Dy v k y = ENNReal.ofReal ((k+1:ℝ) * y^k + (k+1:ℝ) * (w * l)) := by
    have h1 : (0:ℝ) ≤ (k+1:ℝ) * y^k := by positivity
    have h2 : (0:ℝ) ≤ (k+1:ℝ) * (w * l) := by have := hw0.le; positivity
    rw [ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (k+1:ℝ)),
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (k+1:ℝ)), ENNReal.ofReal_mul hw0.le, hl,
      ENNReal.ofReal_toReal hL]
    unfold Dy wv
    rw [← hw, ← ENNReal.ofReal_natCast (k+1)]
    push_cast
    rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (k+1:ℝ))]
  have hyk : 0 < y^k := pow_pos hy0 _
  have hmain : y^k * ((k+1:ℝ) + k * L) + w * ((k+1:ℝ) * l - κ * L)
      = (k+1:ℝ) * y^k + (k+1:ℝ) * (w * l) := by
    have : w * (κ * L) = k * y^k * L := by rw [← mul_assoc, hwκ]
    linear_combination -this
  have h1 := mul_le_mul_of_nonneg_left hlev.1 hyk.le
  have h2 := mul_le_mul_of_nonneg_left hse hw0.le
  have hFr : (k+1:ℝ) * y^k + (k+1:ℝ) * (w * l) ≤ y^k * P + w * ∑ i, e i := by
    rw [← hmain]; exact add_le_add h1 h2
  refine ⟨by rw [hF, hD]; exact ENNReal.ofReal_le_ofReal hFr, fun hle => ?_⟩
  rw [hF, hD, ENNReal.ofReal_le_ofReal_iff (by have := hw0.le; positivity), ← hmain] at hle
  have hP1 : P ≤ (k+1:ℝ) + k * L :=
    le_of_mul_le_mul_left (by linarith) hyk
  have hx1 := hlev.2 hP1
  have hcy : ∀ i, c i = y := fun i => by
    have := hx1 i
    rwa [div_eq_one_iff_eq hy0.ne'] at this
  have hL0 : L = 0 := by
    rw [hLL]; exact Finset.sum_eq_zero (fun i _ => by rw [hx1 i, Real.log_one])
  have hsum : ∑ i, e i ≤ ∑ i : Fin (k+1), l := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    refine le_of_mul_le_mul_left ?_ hw0
    have : y^k * P + w * ∑ i, e i ≤ y^k * ((k+1:ℝ) + k * L) + w * ((k+1:ℝ) * l - κ * L) := hle
    have h3 : (k+1:ℝ) ≤ P := by
      have := hlev.1; rw [hL0] at this; simpa using this
    have h4 := mul_le_mul_of_nonneg_left h3 hyk.le
    rw [hL0] at this
    push_cast
    nlinarith
  have hel : ∀ i ∈ Finset.univ, l ≤ e i := fun i _ => by
    have := hei i; rwa [hcy i, sub_self, mul_zero, add_zero] at this
  have heq := (Finset.sum_eq_sum_iff_of_le hel).1 (le_antisymm (Finset.sum_le_sum hel) hsum)
  intro i
  have hjy : J i = ENNReal.ofReal (-Real.log (c i)) := by
    have h1 := hstar' i
    rw [← heq i (Finset.mem_univ _)] at h1
    have h2 : j i ≤ -Real.log y := le_of_mul_le_mul_left (by linarith) hκ0
    have h3 := hjc i
    rw [hcy i] at h3 ⊢
    rw [← le_antisymm h2 h3]
    exact (ENNReal.ofReal_toReal (hJfin i)).symm
  filter_upwards [(hbt i).2 hjy] with x hx
  rw [hcy i, hAc] at hx
  exact hx

/-- The sum of the no-regret conditions. -/
lemma upper (hR : G.NoRegretWeak σ ρ v) :
    ∑ i, ((∫⁻ t, G.H σ ρ i (cbeta v k t) ∂τ)
        + ∫⁻ ω, ENNReal.ofReal (G.b i ω) * gv v (ω.2 i).1 ∂(μ σ ρ k))
      ≤ 1 + (k+1 : ℕ) * Cv v k := by
  have hqm : ∀ i, Measurable (fun ω => ENNReal.ofReal (G.q i ω)) := fun i =>
    (G.hqm i).ennreal_ofReal
  have hbm : ∀ i, Measurable (fun ω => ENNReal.ofReal (G.b i ω)) := fun i =>
    (G.bm i).ennreal_ofReal
  have hWm : ∀ i, Measurable (G.W σ ρ i) := fun i =>
    ((hqm i).comp (upd_meas i)).lintegral_prod_right'
  have hPm : ∀ i, Measurable (G.Pay σ ρ i) := fun i =>
    ((hbm i).comp (upd_meas i)).lintegral_prod_right'
  have hone : ∀ i, ∫⁻ t, G.W σ ρ i t ∂τ = ∫⁻ ω, ENNReal.ofReal (G.q i ω) ∂(μ σ ρ k) := by
    intro i
    have h := fubini_type σ ρ i _ (hqm i) (fun _ => 1) measurable_const
    simp only [mul_one, one_mul] at h
    exact h.symm
  have hi : ∀ i, (∫⁻ t, G.H σ ρ i (cbeta v k t) ∂τ)
        + ∫⁻ ω, ENNReal.ofReal (G.b i ω) * gv v (ω.2 i).1 ∂(μ σ ρ k)
      ≤ (∫⁻ ω, ENNReal.ofReal (G.q i ω) ∂(μ σ ρ k)) + Cv v k := by
    intro i
    have h := fubini_type σ ρ i _ (hbm i) (gv v) (gvm hv)
    have hg : Measurable (fun t => gv v t * G.Pay σ ρ i t) := (gvm hv).mul (hPm i)
    rw [h, ← hone, show (∫⁻ t, gv v t * ∫⁻ ω, ENNReal.ofReal (G.b i (upd i t ω)) ∂(μ σ ρ k) ∂τ)
      = ∫⁻ t, gv v t * G.Pay σ ρ i t ∂τ from rfl, ← lintegral_add_right _ hg, Cv,
      ← lintegral_add_left (hWm i)]
    refine lintegral_mono_ae ?_
    filter_upwards [hR i, τ_ae_mem] with t ht htI
    have hvt := hv.pos t htI
    have e1 : gv v t * ENNReal.ofReal (v t) = 1 := by
      rw [gv, ← ENNReal.ofReal_mul (inv_nonneg.2 hvt.le), inv_mul_cancel₀ hvt.ne',
        ENNReal.ofReal_one]
    have h := mul_le_mul_right ht (gv v t)
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, e1, one_mul, one_mul,
      mul_comm (gv v t) (ENNReal.ofReal (beta v k t))] at h
    rwa [cbeta_eq hv.toValues htI]
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  refine add_le_add_left ?_ _
  rw [← lintegral_finsetSum _ (fun i _ => hqm i)]
  refine (lintegral_mono (g := fun _ => 1) (fun ω => ?_)).trans (by simp)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => G.hq0 i ω)]
  exact ENNReal.ofReal_le_one.2 (G.hq1 ω)

lemma H_eq (i : Fin (k+1)) (y : ℝ) :
    G.H σ ρ i (cbeta v k y)
      = ∫⁻ s, ∏ j ∈ Finset.univ.erase i, cj ρ (v := v) G j (s, y) ∂σ := by
  have hm : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) |
      ∀ j, j ≠ i → G.b j ω < cbeta v k y} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
      measurableSet_lt (G.bm j) measurable_const))
  rw [Play.H, μ, Measure.prod_apply hm]
  refine lintegral_congr (fun s => ?_)
  have : Prod.mk s ⁻¹' {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → G.b j ω < cbeta v k y}
      = univ.pi (Function.update (fun j => {x | G.B j (s, x) < cbeta v k y}) i univ) := by
    ext x
    simp only [mem_preimage, mem_setOf_eq, mem_univ_pi, Play.b]
    refine ⟨fun h j => ?_, fun h j hj => ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact h j hj
    · have := h j; rwa [Function.update_of_ne hj] at this
  rw [this, π, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self, measure_univ, one_mul]
  exact Finset.prod_congr rfl (fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; rfl)

lemma lower (i : Fin (k+1)) :
    ∫⁻ s, ∫⁻ y, wv v k y * Ej ρ (v := v) G i (s, y) ∂τ ∂σ
      ≤ ∫⁻ ω, ENNReal.ofReal (G.b i ω) * gv v (ω.2 i).1 ∂(μ σ ρ k) := by
  have hm : Measurable (fun p : S × (ℝ × R) =>
      ENNReal.ofReal (G.B i p) * gv v p.2.1) :=
    (G.hBm i).ennreal_ofReal.mul ((gvm hv).comp (measurable_fst.comp measurable_snd))
  refine le_trans (lintegral_mono (fun s => ?_)) (lint_marg σ ρ i _ hm).ge
  have hm2 : Measurable (fun p : ℝ × (ℝ × R) => wv v k p.1 *
      {x | cbeta v k p.1 ≤ G.B i (s, x)}.indicator (fun x => gv v x.1) p.2) := by
    refine ((wvm hv).comp measurable_fst).mul ?_
    have : (fun p : ℝ × (ℝ × R) =>
          {x | cbeta v k p.1 ≤ G.B i (s, x)}.indicator (fun x => gv v x.1) p.2)
        = {p : ℝ × (ℝ × R) | cbeta v k p.1 ≤ G.B i (s, p.2)}.indicator
          (fun p => gv v p.2.1) := by
      funext p; simp [indicator]
    rw [this]
    exact ((gvm hv).comp (measurable_fst.comp measurable_snd)).indicator
      (measurableSet_le ((cbeta_cont hv.toValues).measurable.comp measurable_fst)
        ((G.hBm i).comp (measurable_const.prodMk measurable_snd)))
  have hsec : ∀ y, wv v k y * Ej ρ (v := v) G i (s, y)
      = ∫⁻ x, wv v k y *
        {x | cbeta v k y ≤ G.B i (s, x)}.indicator (fun x => gv v x.1) x ∂(ν ρ) := fun y => by
    rw [lintegral_const_mul' _ _ (by unfold wv; exact ENNReal.ofReal_ne_top)]; rfl
  simp only [hsec]
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_mono (fun x => ?_)
  have e : ∀ y, wv v k y *
        {x | cbeta v k y ≤ G.B i (s, x)}.indicator (fun x => gv v x.1) x
      = {y | cbeta v k y ≤ G.B i (s, x)}.indicator (wv v k) y * gv v x.1 := by
    intro y
    simp only [indicator, mem_setOf_eq]
    split <;> simp
  simp only [e]
  rw [lintegral_mul_const' _ _ (by unfold gv; exact ENNReal.ofReal_ne_top)]
  exact mul_le_mul_left (layer_le hv.toValues hk (G.hB0 i _)) _

/-- Every play without regret (weak form) bids `β(type)`. -/
theorem allpay_unique (hR : G.NoRegretWeak σ ρ v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1 := by
  have hFm := Fsm ρ hv hk G
  have hmain : ∫⁻ p, Fs ρ (v := v) G p ∂(σ.prod τ) ≤ ∫⁻ p, Dy v k p.2 ∂(σ.prod τ) := by
    have hD : ∫⁻ p, Dy v k p.2 ∂(σ.prod τ) = 1 + (k+1 : ℕ) * Cv v k := by
      rw [lintegral_prod (fun p => Dy v k p.2) ((Dym hv).comp measurable_snd).aemeasurable]
      simp only [lint_Dy hv hk, lintegral_const, measure_univ, mul_one]
    rw [hD]
    refine le_trans ?_ (upper σ ρ hv hk G hR)
    have hpm : ∀ i : Fin (k+1), Measurable (fun p : S × ℝ =>
        ∏ j ∈ Finset.univ.erase i, cj ρ (v := v) G j p) := fun i =>
      Finset.measurable_fun_prod _ (fun j _ => cjm ρ hv hk G j)
    have hem : ∀ i, Measurable (fun p : S × ℝ => wv v k p.2 * Ej ρ (v := v) G i p) := fun i =>
      ((wvm hv).comp measurable_snd).mul (Ejm ρ hv hk G i)
    have e : Fs ρ (v := v) G = fun p => ∑ i, ((∏ j ∈ Finset.univ.erase i, cj ρ (v := v) G j p)
        + wv v k p.2 * Ej ρ (v := v) G i p) := by
      funext p; unfold Fs; rw [Finset.mul_sum, Finset.sum_add_distrib]
    simp only [e]
    rw [lintegral_finsetSum Finset.univ (fun i _ => show Measurable (fun p : S × ℝ =>
      (∏ j ∈ Finset.univ.erase i, cj ρ (v := v) G j p) + wv v k p.2 * Ej ρ (v := v) G i p)
      from (hpm i).add (hem i))]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [lintegral_add_left (hpm i)]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [lintegral_prod_symm _ (hpm i).aemeasurable]
      exact lintegral_congr (fun y => (H_eq σ ρ hv hk G i y).symm)
    · rw [lintegral_prod _ (hem i).aemeasurable]
      exact lower σ ρ hv hk G i
  have hle : (fun p : S × ℝ => Dy v k p.2) ≤ᵐ[σ.prod τ] Fs ρ (v := v) G := by
    have : ∀ᵐ p ∂(σ.prod τ), p.2 ∈ Ioo (0:ℝ) 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := τ)).ae τ_ae_mem
    filter_upwards [this] with p hp
    exact (level_bound ρ hv hk G p.1 hp).1
  have hfin : ∫⁻ p, Dy v k p.2 ∂(σ.prod τ) ≠ ⊤ := by
    rw [lintegral_prod (fun p => Dy v k p.2) ((Dym hv).comp measurable_snd).aemeasurable]
    simp only [lint_Dy hv hk, lintegral_const, measure_univ, mul_one]
    have : Cv v k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Cv_le hv hk)
    finiteness
  have heq := ae_eq_of_ae_le_of_lintegral_le hle hfin hFm.aemeasurable hmain
  intro i
  -- for almost every (signal, y): bidding at least β(y) means type at least y
  have h1 : ∀ᵐ p ∂(σ.prod τ), ∀ᵐ x ∂(ν ρ),
      cbeta v k p.2 ≤ G.B i (p.1, x) ↔ p.2 ≤ x.1 := by
    have : ∀ᵐ p ∂(σ.prod τ), p.2 ∈ Ioo (0:ℝ) 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := τ)).ae τ_ae_mem
    filter_upwards [heq, this] with p hp hpI
    exact (level_bound ρ hv hk G p.1 hpI).2 hp.ge i
  have h2 : ∀ᵐ z ∂(σ.prod (ν ρ)), ∀ᵐ y ∂τ, cbeta v k y ≤ G.B i z ↔ y ≤ z.2.1 := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun z => ∀ᵐ y ∂τ,
      cbeta v k y ≤ G.B i z ↔ y ≤ z.2.1) ?_).2 ?_
    · have hs : MeasurableSet {q : (S × (ℝ × R)) × ℝ |
          cbeta v k q.2 ≤ G.B i q.1 ↔ q.2 ≤ q.1.2.1} := by
        have a : MeasurableSet {q : (S × (ℝ × R)) × ℝ | cbeta v k q.2 ≤ G.B i q.1} :=
          measurableSet_le ((cbeta_cont hv.toValues).measurable.comp measurable_snd)
            ((G.hBm i).comp measurable_fst)
        have b : MeasurableSet {q : (S × (ℝ × R)) × ℝ | q.2 ≤ q.1.2.1} :=
          measurableSet_le measurable_snd
            (measurable_fst.comp (measurable_snd.comp measurable_fst))
        exact (a.mem.iff b.mem).setOf
      have hz : MeasurableSet {z : S × (ℝ × R) | ∀ᵐ y ∂τ,
          cbeta v k y ≤ G.B i z ↔ y ≤ z.2.1} :=
        (measurable_measure_prodMk_left hs.compl) (measurableSet_singleton 0)
      exact hz
    · have h3 := Measure.ae_ae_of_ae_prod h1
      filter_upwards [h3] with s hs
      refine (Measure.ae_ae_comm ?_).1 hs
      have a : MeasurableSet {q : ℝ × (ℝ × R) | cbeta v k q.1 ≤ G.B i (s, q.2)} :=
        measurableSet_le ((cbeta_cont hv.toValues).measurable.comp measurable_fst)
          ((G.hBm i).comp (measurable_const.prodMk measurable_snd))
      have b : MeasurableSet {q : ℝ × (ℝ × R) | q.1 ≤ q.2.1} :=
        measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)
      exact (a.mem.iff b.mem).setOf
  have h3 : ∀ᵐ z ∂(σ.prod (ν ρ)), G.B i z = beta v k z.2.1 := by
    have : ∀ᵐ z ∂(σ.prod (ν ρ)), z.2.1 ∈ Ioo (0:ℝ) 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := ν ρ)).ae (ν_ae_fst ρ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem)
    filter_upwards [h2, this] with z hz ht
    rw [← cbeta_eq hv.toValues ht]
    set b := G.B i z
    set t := z.2.1
    have hc := cbeta_cont hv.toValues (k := k)
    have hpos : ∀ a b : ℝ, a < b → 0 ≤ a → b ≤ 1 → (∀ y ∈ Ioo a b,
        ¬ (cbeta v k y ≤ G.B i z ↔ y ≤ z.2.1)) → False := by
      intro a c hac ha hc1 h
      have h0 : τ (Ioo a c) = 0 :=
        measure_mono_null (fun y hy => h y hy) (ae_iff.1 hz)
      rw [τ, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (Ioo_subset_Ioo ha hc1), Real.volume_Ioo,
        ENNReal.ofReal_eq_zero] at h0
      linarith
    refine le_antisymm (le_of_not_gt (fun hlt => ?_)) (le_of_not_gt (fun hlt => ?_))
    · -- the bid is above β(t)
      have ho : IsOpen (cbeta v k ⁻¹' Iio b) := isOpen_Iio.preimage hc
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 ho t hlt
      refine hpos t (min (t+ε) 1) (lt_min (by linarith) ht.2) ht.1.le (min_le_right _ _)
        (fun y hy h => ?_)
      have hyb : y ∈ Metric.ball t ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have := hy.2.trans_le (min_le_left _ _)
        constructor <;> linarith [hy.1]
      have : cbeta v k y < b := hsub hyb
      exact absurd (h.1 this.le) (not_le.2 hy.1)
    · -- the bid is below β(t)
      have ho : IsOpen (cbeta v k ⁻¹' Ioi b) := isOpen_Ioi.preimage hc
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 ho t hlt
      refine hpos (max (t-ε) 0) t (max_lt (by linarith) ht.1) (le_max_right _ _) ht.2.le
        (fun y hy h => ?_)
      have hyb : y ∈ Metric.ball t ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have := (le_max_left _ _).trans_lt hy.1
        constructor <;> linarith [hy.2]
      have : b < cbeta v k y := hsub hyb
      exact absurd (h.2 hy.2.le) (not_le.2 this)
  exact (marg σ ρ i).quasiMeasurePreserving.ae h3

end Main

/-! ### The usual condition implies the weak one -/

section Usual
variable {v : ℝ → ℝ} (hv : Values v) (hk : 1 ≤ k)
include hv hk

variable (G : Play k S R)

/-- The play `G` with bidder `i` always bidding `d`, ties split evenly. -/
noncomputable def devPlay (i : Fin (k+1)) {d : ℝ} (hd : 0 ≤ d) : Play k S R :=
  mkPlay (Function.update G.B i (fun _ => d))
    (fun j => by
      by_cases h : j = i
      · subst h; simp only [Function.update_self]; exact measurable_const
      · rw [Function.update_of_ne h]; exact G.hBm j)
    (fun j y => by
      by_cases h : j = i
      · subst h; simpa only [Function.update_self] using hd
      · rw [Function.update_of_ne h]; exact G.hB0 j y)

omit hv hk in
lemma devPlay_dev (i : Fin (k+1)) {d : ℝ} (hd : 0 ≤ d) : (devPlay G i hd).Deviates G i d :=
  ⟨fun y => by simp [devPlay, mkPlay], fun j hj => by
    simp [devPlay, mkPlay, Function.update_of_ne hj]⟩

omit hv hk in
/-- Under any tie rule the deviator wins when all others bid below `d`. -/
lemma dev_wins {G' : Play k S R} {i : Fin (k+1)} {d : ℝ} (hd : 0 ≤ d) (h' : G'.Deviates G i d)
    (hfull : ∀ ω, ∑ j, G'.q j ω = 1) (t : ℝ) : G.H σ ρ i d ≤ G'.W σ ρ i t := by
  have hs : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → G.b j ω < d} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
      measurableSet_lt (G.bm j) measurable_const))
  rw [Play.H, Play.W, ← lintegral_indicator_one hs]
  refine lintegral_mono (fun ω => ?_)
  by_cases h : ω ∈ {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → G.b j ω < d}
  swap
  · rw [indicator_of_notMem h]; exact zero_le
  rw [indicator_of_mem h, Pi.one_apply]
  have hz : ∀ j, j ≠ i → G'.q j (upd i t ω) = 0 := by
    intro j hj
    by_contra hne
    have h1 := G'.hqw j _ hne i
    have e1 : (upd i t ω).2 j = ω.2 j := by simp [upd, Function.update_of_ne hj]
    rw [h'.1, h'.2 j hj, e1] at h1
    exact absurd h1 (not_le.2 (h j hj))
  have hq : G'.q i (upd i t ω) = 1 := by
    rw [← hfull (upd i t ω)]
    exact (Finset.sum_eq_single i (fun j _ hj => hz j hj)
      (fun h => absurd (Finset.mem_univ i) h)).symm
  rw [hq, ENNReal.ofReal_one]

/-- **The usual no-regret condition implies the weak one.** -/
theorem weak_of_usual (hR : G.Usual σ ρ v) : G.NoRegretWeak σ ρ v := by
  intro i
  have hq : ∀ q : ℚ, ∀ᵐ t ∂τ, (0:ℝ) ≤ q →
      ENNReal.ofReal (v t) * G.H σ ρ i q + G.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal q := by
    intro q
    by_cases hq0 : (0:ℝ) ≤ q
    swap
    · exact Eventually.of_forall (fun _ h => absurd h hq0)
    have hfull : ∀ ω, ∑ j, (devPlay G i hq0).q j ω = 1 := by
      intro ω
      exact by simpa [devPlay, mkPlay] using evenTie_sum (Function.update G.B i (fun _ => (q:ℝ))) ω
    filter_upwards [hR i q hq0 _ (devPlay_dev G i hq0)] with t ht _
    refine le_trans (add_le_add_left (mul_le_mul_right ?_ _) _) ht
    exact dev_wins σ ρ G hq0 (devPlay_dev G i hq0) hfull t
  rw [← ae_all_iff] at hq
  filter_upwards [hq, τ_ae_mem] with t ht htI
  set d := beta v k t with hd
  have htI' := Ioo_subset_Icc_self htI
  have hd0 : 0 < d := by
    have := beta_strict hv hk ⟨le_rfl, zero_le_one⟩ htI' htI.1
    rwa [beta_zero hv] at this
  obtain ⟨r, hrm, hr0, hrlim⟩ := exists_seq_strictMono_tendsto' hd0
  have hex : ∀ n, ∃ q : ℚ, r n < q ∧ (q:ℝ) < d := fun n => exists_rat_btwn (hr0 n).2
  choose s hs1 hs2 using hex
  have hmono : ∀ a b : ℝ, a ≤ b → G.H σ ρ i a ≤ G.H σ ρ i b := fun a b hab =>
    measure_mono (fun ω h j hj => lt_of_lt_of_le (h j hj) hab)
  have hH : Tendsto (fun n => G.H σ ρ i (r n)) atTop (𝓝 (G.H σ ρ i d)) := by
    have hU : (⋃ n, {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → G.b j ω < r n})
        = {ω | ∀ j, j ≠ i → G.b j ω < d} := by
      ext ω; simp only [mem_iUnion, mem_setOf_eq]
      constructor
      · rintro ⟨n, hn⟩ j hj; exact (hn j hj).trans (hr0 n).2
      · intro hω
        have : ∀ᶠ n in atTop, ∀ j, j ≠ i → G.b j ω < r n := by
          rw [eventually_all]; intro j
          by_cases hj : j = i
          · exact Eventually.of_forall (fun _ h => absurd hj h)
          · exact ((tendsto_order.1 hrlim).1 _ (hω j hj)).mono (fun n h _ => h)
        exact this.exists
    have := tendsto_measure_iUnion_atTop (μ := μ σ ρ k)
      (s := fun n => {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → G.b j ω < r n})
      (fun a b hab ω h j hj => lt_of_lt_of_le (h j hj) (hrm.monotone hab))
    rwa [hU] at this
  have hL : Tendsto (fun n => ENNReal.ofReal (v t) * G.H σ ρ i (r n) + G.Pay σ ρ i t) atTop
      (𝓝 (ENNReal.ofReal (v t) * G.H σ ρ i d + G.Pay σ ρ i t)) :=
    (ENNReal.Tendsto.const_mul hH (Or.inr ENNReal.ofReal_ne_top)).add tendsto_const_nhds
  refine le_of_tendsto' hL (fun n => ?_)
  refine le_trans (add_le_add_left (mul_le_mul_right (hmono _ _ (hs1 n).le) _) _) ?_
  refine (ht (s n) ((hr0 n).1.le.trans (hs1 n).le)).trans ?_
  exact add_le_add_right (ENNReal.ofReal_le_ofReal (hs2 n).le) _

end Usual

/-! ### Non-vacuity: the usual equilibrium satisfies the hypothesis -/

section Equilibrium
variable {v : ℝ → ℝ} (hv : Values v) (hk : 1 ≤ k)
include hv hk

variable (v k S R) in
/-- Everybody bids `β(type)`, ties split evenly. -/
noncomputable def usualPlay : Play k S R :=
  mkPlay (fun _ y => cbeta v k y.2.1)
    (fun _ => (cbeta_cont hv).measurable.comp (measurable_fst.comp measurable_snd))
    (fun _ _ => cbeta_nonneg hv hk _)

omit hv hk in
/-- Probability that all others have type at most `x`. -/
lemma others_le (i : Fin (k+1)) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    μ σ ρ k {ω | ∀ j, j ≠ i → (ω.2 j).1 ∈ Iic x} = ENNReal.ofReal (x^k) := by
  have : {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → (ω.2 j).1 ∈ Iic x}
      = univ ×ˢ {y : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → (y j).1 ∈ Iic x} := by ext ω; simp
  rw [this, μ, Measure.prod_prod, measure_univ, one_mul, π_others ρ i measurableSet_Iic,
    τ_Iic2 h0 h1, ENNReal.ofReal_pow h0]

/-- The payoff under `β` is at least that of every constant deviation. -/
lemma usual_ineq {t x : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    v t * x^k + beta v k t ≤ v t * t^k + beta v k x := by
  have htI := Ioo_subset_Icc_self ht
  have hpow : ∀ a b : ℝ, ∫ r in a..b, v t * ((k:ℝ) * r^(k-1)) = v t * b^k - v t * a^k := by
    intro a b
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow]
    have : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have h2 : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
    have hk0 : (k:ℝ) ≠ 0 := by positivity
    rw [this, h2]; field_simp
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun r => v t * ((k:ℝ) * r^(k-1))) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  rcases le_total x t with h | h
  · have h1 : beta v k t - beta v k x ≤ v t * t^k - v t * x^k := by
      rw [beta_sub hv hx htI, ← hpow x t]
      refine intervalIntegral.integral_mono_on_of_le_Ioo h (dens_int hv hx htI) (hint _ _)
        (fun r hr => ?_)
      have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans_lt hr.1, hr.2.trans ht.2⟩
      have := (hv.mono hr' ht hr.2.le)
      have : 0 ≤ (k:ℝ) * r^(k-1) := by have := hr'.1; positivity
      nlinarith
    linarith
  · have h1 : v t * x^k - v t * t^k ≤ beta v k x - beta v k t := by
      rw [beta_sub hv htI hx, ← hpow t x]
      refine intervalIntegral.integral_mono_on_of_le_Ioo h (hint _ _) (dens_int hv htI hx)
        (fun r hr => ?_)
      have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hr.1, hr.2.trans_le hx.2⟩
      have := (hv.mono ht hr' hr.1.le)
      have : 0 ≤ (k:ℝ) * r^(k-1) := by have := hr'.1; positivity
      nlinarith
    linarith

/-- **Non-vacuity.**  The usual equilibrium has no regret (usual condition, any tie rule for the
deviator). -/
theorem usualPlay_usual : (usualPlay k S R v hv hk).Usual σ ρ v := by
  intro i d hd G' hG'
  obtain ⟨G, hG⟩ : ∃ G : Play k S R, G = usualPlay k S R v hv hk := ⟨_, rfl⟩
  rw [← hG] at hG' ⊢
  filter_upwards [τ_ae_mem] with t ht
  have htI := Ioo_subset_Icc_self ht
  have hbm := (beta_strict hv hk)
  have hBu : ∀ j y, G.B j y = cbeta v k y.2.1 := fun _ _ => by rw [hG]; rfl
  have hfull : ∀ ω, ∑ j, G.q j ω = 1 := fun ω => by
    rw [hG]
    exact evenTie_sum (k := k) (S := S) (R := R) (fun _ y => cbeta v k y.2.1) ω
  -- distinct types give distinct bids
  have hPay : G.Pay σ ρ i t = ENNReal.ofReal (beta v k t) := by
    have : ∀ ω, G.b i (upd i t ω) = beta v k t := fun ω => by
      rw [Play.b, hBu]; simp [upd, cbeta_eq hv ht]
    simp only [Play.Pay, this, lintegral_const, measure_univ, mul_one]
  have hW : ENNReal.ofReal (t^k) ≤ G.W σ ρ i t := by
    have h := others_le σ ρ i ht.1.le ht.2.le
    have hsm : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → (ω.2 j).1 ∈ Iio t} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
        measurableSet_Iio.preimage (measurable_fst.comp
          ((measurable_pi_apply j).comp measurable_snd))))
    have hne : ∀ᵐ ω ∂(μ σ ρ k), ∀ j, (ω.2 j).1 ≠ t := by
      rw [ae_all_iff]; intro j
      exact (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := π ρ k)).ae
        (π_ae_coord ρ j (ν_ae_fst ρ (P := fun a => a ≠ t) (by simp [ae_iff])))
    have hty : ∀ᵐ ω ∂(μ σ ρ k), ∀ j, (ω.2 j).1 ∈ Ioo (0:ℝ) 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := π ρ k)).ae (π_types ρ)
    rw [← h, Play.W, ← lintegral_indicator_one (by
      simp only [setOf_forall]
      exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
        measurableSet_Iic.preimage (measurable_fst.comp
          ((measurable_pi_apply j).comp measurable_snd)))))]
    refine lintegral_mono_ae ?_
    filter_upwards [hne, hty] with ω hω hω'
    by_cases hm : ω ∈ {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → (ω.2 j).1 ∈ Iic t}
    swap
    · rw [indicator_of_notMem hm]; exact zero_le
    rw [indicator_of_mem hm, Pi.one_apply]
    have hlt : ∀ j, j ≠ i → cbeta v k (ω.2 j).1 < beta v k t := fun j hj => by
      rw [cbeta_eq hv (hω' j)]
      exact hbm (Ioo_subset_Icc_self (hω' j)) htI (lt_of_le_of_ne (hm j hj) (hω j))
    have hz : ∀ j, j ≠ i → G.q j (upd i t ω) = 0 := by
      intro j hj
      by_contra hcon
      have h1 := G.hqw j _ hcon i
      have e1 : (upd i t ω).2 j = ω.2 j := by simp [upd, Function.update_of_ne hj]
      have e2 : ((upd i t ω).2 i).1 = t := by simp [upd]
      rw [hBu, hBu, e1, e2, cbeta_eq hv ht] at h1
      exact absurd h1 (not_le.2 (hlt j hj))
    have hq : G.q i (upd i t ω) = 1 := by
      rw [← hfull (upd i t ω)]
      exact (Finset.sum_eq_single i (fun j _ hj => hz j hj)
        (fun h => absurd (Finset.mem_univ i) h)).symm
    rw [hq, ENNReal.ofReal_one]
  -- the deviator wins at most when all other types are at most `x`
  have hW' : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (∀ y ∈ Ioo (0:ℝ) 1, beta v k y ≤ d → y ≤ x) →
      G'.W σ ρ i t ≤ ENNReal.ofReal (x^k) := by
    intro x h0 h1 hx
    rw [← others_le σ ρ i h0 h1, Play.W]
    have hsm : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → (ω.2 j).1 ∈ Iic x} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
        measurableSet_Iic.preimage (measurable_fst.comp
          ((measurable_pi_apply j).comp measurable_snd))))
    rw [← lintegral_indicator_one hsm]
    have hty : ∀ᵐ ω ∂(μ σ ρ k), ∀ j, (ω.2 j).1 ∈ Ioo (0:ℝ) 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := π ρ k)).ae (π_types ρ)
    refine lintegral_mono_ae ?_
    filter_upwards [hty] with ω hω
    by_cases hm : ω ∈ {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → (ω.2 j).1 ∈ Iic x}
    · rw [indicator_of_mem hm, Pi.one_apply]
      refine ENNReal.ofReal_le_one.2 ?_
      exact (Finset.single_le_sum (fun j _ => G'.hq0 j _) (Finset.mem_univ i)).trans (G'.hq1 _)
    · rw [indicator_of_notMem hm]
      have hz : G'.q i (upd i t ω) = 0 := by
        by_contra hcon
        refine hm (fun j hj => ?_)
        have h2 := G'.hqw i _ hcon j
        have e1 : (upd i t ω).2 j = ω.2 j := by simp [upd, Function.update_of_ne hj]
        rw [hG'.1, hG'.2 j hj, hBu, e1, cbeta_eq hv (hω j)] at h2
        exact hx _ (hω j) h2
      rw [hz, ENNReal.ofReal_zero]
  -- choose `x`
  have key : ∃ x ∈ Icc (0:ℝ) 1, G'.W σ ρ i t ≤ ENNReal.ofReal (x^k) ∧ beta v k x ≤ d := by
    have h0I : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    by_cases h1 : beta v k 1 ≤ d
    · exact ⟨1, h1I, hW' 1 zero_le_one le_rfl (fun y hy _ => hy.2.le), h1⟩
    · have hmem : d ∈ Icc (beta v k 0) (beta v k 1) := by
        rw [beta_zero hv]; exact ⟨hd, (not_le.1 h1).le⟩
      obtain ⟨x, hxI, hxd⟩ := intermediate_value_Icc zero_le_one (beta_cont hv) hmem
      refine ⟨x, hxI, hW' x hxI.1 hxI.2 (fun y hy h => ?_), hxd.le⟩
      exact (hbm.le_iff_le (Ioo_subset_Icc_self hy) hxI).1 (h.trans_eq hxd.symm)
  obtain ⟨x, hxI, hWx, hxd⟩ := key
  have hvt := (hv.pos t ht).le
  have h := usual_ineq hv hk ht hxI
  have h1 : v t * x^k + beta v k t ≤ v t * t^k + d := by linarith
  have h2 := ENNReal.ofReal_le_ofReal h1
  have hb0 := beta_nonneg hv hk htI
  have hx0 := hxI.1
  have ht0 := ht.1.le
  rw [ENNReal.ofReal_add (by positivity) hb0, ENNReal.ofReal_add (by positivity) hd,
    ENNReal.ofReal_mul hvt, ENNReal.ofReal_mul hvt] at h2
  rw [hPay]
  refine le_trans (add_le_add_left (mul_le_mul_right hWx _) _) (h2.trans ?_)
  exact add_le_add_left (mul_le_mul_right hW _) _

theorem usualPlay_weak : (usualPlay k S R v hv hk).NoRegretWeak σ ρ v :=
  weak_of_usual σ ρ hv hk _ (usualPlay_usual σ ρ hv hk)

end Equilibrium

/-- Uniqueness under the usual condition. -/
theorem allpay_unique_usual {v : ℝ → ℝ} (hv : Admissible v) (hk : 1 ≤ k) (G : Play k S R)
    (hR : G.Usual σ ρ v) : ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1 :=
  allpay_unique σ ρ hv hk G (weak_of_usual σ ρ hv.toValues hk G hR)

/-! ### Uniform values as an instance -/

lemma admissible_id : Admissible (fun t => t) where
  meas := measurable_id
  pos t ht := ht.1
  ratio a ha b hb _ := by simp only; rw [div_self ha.1.ne', div_self hb.1.ne']
  int := (continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self

lemma beta_id (t : ℝ) (hk : 1 ≤ k) : beta (fun t => t) k t = k / (k+1) * t^(k+1) := by
  have : ∀ r : ℝ, (k:ℝ) * r^(k-1) * r = k * r^k := fun r => by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  unfold beta
  simp only [this]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k)]
  ring


/-! ## A second play without regret when values are bounded away from 0 -/

section Bounds
variable {v : ℝ → ℝ} (hv : Values v) (hk : 1 ≤ k)
include hv hk

omit hv in
lemma integral_dpow (w a b : ℝ) :
    ∫ r in a..b, w * ((k:ℝ) * r^(k-1)) = w * b^k - w * a^k := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow]
  have h1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have h2 : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  rw [h1, h2]; field_simp

lemma pow_le_beta {w a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b)
    (h : ∀ r ∈ Ioo a b, w ≤ v r) : w * b^k - w * a^k ≤ beta v k b - beta v k a := by
  rw [beta_sub hv ha hb, ← integral_dpow hk w a b]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab
    (Continuous.intervalIntegrable (by fun_prop) _ _) (dens_int hv ha hb) (fun r hr => ?_)
  have hr0 : 0 ≤ r := ha.1.trans hr.1.le
  have : 0 ≤ (k:ℝ) * r^(k-1) := by positivity
  have := h r hr
  nlinarith

lemma beta_le_pow {w a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b)
    (h : ∀ r ∈ Ioo a b, v r ≤ w) : beta v k b - beta v k a ≤ w * b^k - w * a^k := by
  rw [beta_sub hv ha hb, ← integral_dpow hk w a b]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab (dens_int hv ha hb)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r hr => ?_)
  have hr0 : 0 ≤ r := ha.1.trans hr.1.le
  have : 0 ≤ (k:ℝ) * r^(k-1) := by positivity
  have := h r hr
  nlinarith

end Bounds

/-! ### Independence of the other bidders from one bidder's draw -/

lemma pi_split (ρ : Measure R) [IsProbabilityMeasure ρ] (i : Fin (k+1))
    (A : Fin (k+1) → ℝ × R → Set (ℝ × R))
    (hA : ∀ j, MeasurableSet {p : (ℝ × R) × (ℝ × R) | p.2 ∈ A j p.1}) :
    π ρ k {x | ∀ j, j ≠ i → x j ∈ A j (x i)}
      = ∫⁻ y, ∏ l : Fin k, ν ρ (A (i.succAbove l) y) ∂(ν ρ) := by
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν ρ) i
  set T : Set ((ℝ × R) × (Fin k → ℝ × R)) := {p | ∀ l, p.2 l ∈ A (i.succAbove l) p.1} with hT
  have hTm : MeasurableSet T := by
    rw [hT, setOf_forall]
    exact MeasurableSet.iInter (fun l => (hA (i.succAbove l)).preimage
      (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd)))
  have hpre : {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → x j ∈ A j (x i)}
      = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ × R) i) ⁻¹' T := by
    ext x
    change (∀ j, j ≠ i → x j ∈ A j (x i)) ↔ ∀ l, x (i.succAbove l) ∈ A (i.succAbove l) (x i)
    refine ⟨fun h l => h _ (i.succAbove_ne l), fun h j hj => ?_⟩
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    exact h l
  rw [hpre, π, he.measure_preimage hTm.nullMeasurableSet, Measure.prod_apply hTm]
  refine lintegral_congr (fun y => ?_)
  have : Prod.mk y ⁻¹' T = univ.pi (fun l => A (i.succAbove l) y) := by
    ext z; simp [hT]
  rw [this, Measure.pi_pi]

/-! ### Constants, signal -/

variable (k) in
/-- Number of bidders. -/
noncomputable def nn : ℝ := (k:ℝ)+1
variable (k) in
noncomputable def δc : ℝ := 1 / (8 * nn k ^2)
variable (k) in
noncomputable def ηc : ℝ := 1 / (8 * nn k)
variable (k) in
noncomputable def cc : ℝ := 1 - δc k
variable (k) in
noncomputable def ρc : ℝ := 1 / nn k
variable (k) in
noncomputable def κc : ℝ := 1 / (100 * nn k ^3)
variable (k) in
noncomputable def sc : ℝ := 1 / (200 * nn k ^3)

/-- The signal is a pair of bidders `(j,l)`: a pair round if `j ≠ l`, a lone round if `j = l`. -/
abbrev Sg (k : ℕ) := Fin (k+1) × Fin (k+1)

/-- Upper end of the (scaled) bid of a low type. -/
noncomputable def bnd (s : Sg k) (j : Fin (k+1)) : ℝ :=
  if j = s.1 ∨ j = s.2 then (if s.1 = s.2 then ρc k else cc k) else sc k

variable (k) in
noncomputable def wt (s : Sg k) : ℝ :=
  if s.1 = s.2 then ηc k / nn k else (1 - ηc k) / (nn k * k)

/-- A quantity that depends on the round and on the part bidder `i` has in it. -/
def tab (i : Fin (k+1)) (a b c d : ℝ) (s : Sg k) : ℝ :=
  if s.1 = s.2 then (if s.1 = i then c else d) else (if s.1 = i ∨ s.2 = i then a else b)

variable (k) in
noncomputable def σF : Measure (Sg k) :=
  ∑ s, ENNReal.ofReal (wt k s) • Measure.dirac s

lemma nn_ge (hk : 2 ≤ k) : 3 ≤ nn k := by
  have : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold nn; linarith

lemma consts (hk : 2 ≤ k) :
    0 < δc k ∧ δc k ≤ 1/72 ∧ 0 < ηc k ∧ ηc k ≤ 1/24 ∧ 71/72 ≤ cc k ∧ cc k < 1 ∧
    0 < ρc k ∧ ρc k ≤ 1/3 ∧ 0 < κc k ∧ κc k ≤ 1/100 ∧ 0 < sc k ∧ sc k ≤ ρc k ∧
    sc k ≤ 1/1000 := by
  have hn := nn_ge hk
  have hn2 : 9 ≤ nn k ^2 := by nlinarith
  have hn3 : 27 ≤ nn k ^3 := by nlinarith
  have hn0 : 0 < nn k := by linarith
  have h1 : δc k ≤ 1/72 := by
    unfold δc; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 0 < δc k := by unfold δc; positivity
  refine ⟨h2, h1, by unfold ηc; positivity, ?_, by unfold cc; linarith, by unfold cc; linarith,
    by unfold ρc; positivity, ?_, by unfold κc; positivity, ?_, by unfold sc; positivity, ?_, ?_⟩
  · unfold ηc; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · unfold ρc; exact one_div_le_one_div_of_le (by norm_num) hn
  · unfold κc; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · unfold sc ρc
    refine one_div_le_one_div_of_le hn0 ?_
    nlinarith
  · unfold sc; exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma sum_wt (hk : 1 ≤ k) (i : Fin (k+1)) (a b c d : ℝ) :
    ∑ s, wt k s * tab i a b c d s
      = (1 - ηc k) * (2*a + (nn k - 2)*b) / nn k + ηc k * (c + (nn k - 1)*d) / nn k := by
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  have hn0 : nn k ≠ 0 := by unfold nn; positivity
  set P : ℝ := (1 - ηc k) / (nn k * k) with hP
  set L : ℝ := ηc k / nn k with hL
  have hin : ∀ j : Fin (k+1), ∑ l, wt k (j,l) * tab i a b c d (j,l)
      = L * (d + (c - d) * (if j = i then 1 else 0))
        + P * (k * b + (a - b) * (((k:ℝ) - 1) * (if j = i then 1 else 0) + 1)) := by
    intro j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    · have : wt k (j,j) = L := by simp [wt, hL]
      rw [this]
      by_cases h : j = i <;> simp [tab, h]
    · have : ∀ l ∈ Finset.univ.erase j, wt k (j,l) * tab i a b c d (j,l)
          = P * (b + (a - b) * ((if j = i then 1 else 0) + (if l = i then 1 else 0))) := by
        intro l hl
        have hjl : j ≠ l := (Finset.ne_of_mem_erase hl).symm
        have : wt k (j,l) = P := by simp [wt, hjl, hP]
        rw [this]
        by_cases h1 : j = i
        · have h2 : l ≠ i := fun h => hjl (h1.trans h.symm)
          simp [tab, hjl, h1, h2, Ne.symm h2]
        · by_cases h2 : l = i <;> simp [tab, hjl, h1, h2]
      have hsum : ∑ l ∈ Finset.univ.erase j, (if l = i then (1:ℝ) else 0)
          = 1 - (if j = i then 1 else 0) := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), Finset.sum_ite_eq' Finset.univ i,
          if_pos (Finset.mem_univ i)]
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.add_sub_cancel,
        nsmul_eq_mul, nsmul_eq_mul]
      ring
  rw [Fintype.sum_prod_type]
  simp only [hin]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hP, hL]
  unfold nn at hn0 ⊢
  push_cast
  field_simp
  ring

lemma wt_nonneg (hk : 2 ≤ k) (s : Sg k) : 0 ≤ wt k s := by
  obtain ⟨_, _, h3, h4, _⟩ := consts hk
  have hn := nn_ge hk
  unfold wt; split
  · exact div_nonneg h3.le (by linarith)
  · exact div_nonneg (by linarith) (mul_nonneg (by linarith) (Nat.cast_nonneg _))

lemma lint_σF (hk : 2 ≤ k) (f : Sg k → ℝ) (hf : ∀ s, 0 ≤ f s) :
    ∫⁻ s, ENNReal.ofReal (f s) ∂(σF k) = ENNReal.ofReal (∑ s, wt k s * f s) := by
  rw [σF, lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg
    (fun s _ => mul_nonneg (wt_nonneg hk s) (hf s))]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [lintegral_smul_measure, lintegral_dirac, ENNReal.ofReal_mul (wt_nonneg hk s), smul_eq_mul]

lemma σF_prob (hk : 2 ≤ k) : IsProbabilityMeasure (σF k) := by
  refine ⟨?_⟩
  have h := lint_σF hk (fun _ => 1) (fun _ => zero_le_one)
  simp only [ENNReal.ofReal_one, lintegral_one, mul_one] at h
  rw [h, ← ENNReal.ofReal_one]
  congr 1
  have h2 := sum_wt (k := k) (by omega) 0 1 1 1 1
  have e : ∀ s : Sg k, tab 0 1 1 1 1 s = 1 := fun s => by simp [tab]
  simp only [e, mul_one] at h2
  have hn0 : nn k ≠ 0 := by have := nn_ge hk; positivity
  rw [h2]; field_simp; ring

/-! ### The one inequality behind the construction -/

/-- `H₀(x) - x - u₀(1)`. -/
noncomputable def Dc (n η c x h l : ℝ) : ℝ :=
  (1-η) * ((2*h + (n-2)*h^2)/n - x - (1-c)/n) + η * ((1-1/n)*l - x + (1/n)/(2*n))

set_option maxHeartbeats 2000000 in
/-- `D(x) ≤ D(0)` on `[0,c]`: convex on `[0,1/n]` and on `[1/n,c]`, and `D(c) = D(0)`. -/
lemma D_le (hk : 2 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ cc k) :
    Dc (nn k) (ηc k) (cc k) x (x / cc k) (min (x / ρc k) 1)
      ≤ Dc (nn k) (ηc k) (cc k) 0 0 0 ∧
    Dc (nn k) (ηc k) (cc k) 0 0 0 + κc k + 2 * sc k ≤ 0 := by
  obtain ⟨hδ0, hδ, hη0, hη, hc, hc1, hρ0, hρ, hκ0, hκ, hs0, hsρ, hs⟩ := consts hk
  have hn := nn_ge hk
  set n := nn k with hnn
  have hn0 : 0 < n := by linarith
  set η := ηc k with hηd
  set c := cc k with hcd
  have hc0 : 0 < c := by linarith
  have hηn : η = 1 / (8*n) := rfl
  have hcn : c = 1 - 1/(8*n^2) := rfl
  have hD0 : Dc n η c 0 0 0 = -(1/(8*n^3)) * (1/2 - η) := by
    unfold Dc; rw [hcn, hηn]; field_simp; ring
  have h2 : Dc n η c 0 0 0 + κc k + 2 * sc k ≤ 0 := by
    have e : κc k + 2 * sc k = (1/n^3) * (1/50) := by
      unfold κc sc; rw [← hnn]; field_simp; ring
    rw [add_assoc, e, hD0]
    have e2 : -(1/(8*n^3)) * (1/2 - η) = -((1/n^3) * ((1/2 - η)/8)) := by field_simp
    rw [e2]
    have : 0 ≤ 1/n^3 := by positivity
    nlinarith
  refine ⟨?_, h2⟩
  have hDc : Dc n η c c 1 1 = Dc n η c 0 0 0 := by
    unfold Dc; rw [hcn, hηn]; field_simp; ring
  -- the value at 1/n
  set y : ℝ := 1/(n*c) with hy
  have hDρ : Dc n η c (1/n) y 1 ≤ Dc n η c 0 0 0 := by
    have hy0 : 0 < y := by positivity
    have hyc : y * c = 1/n := by rw [hy]; field_simp
    have hy1 : y ≤ 72/213 := by
      rw [hy, div_le_div_iff₀ (mul_pos hn0 hc0) (by norm_num)]; nlinarith
    have hy2 : n * y ≤ 72/71 := by
      have : n * y = 1/c := by rw [hy]; field_simp
      rw [this, div_le_div_iff₀ hc0 (by norm_num)]; linarith
    have hq : 2*y + (n-2)*y^2 ≤ 4/5 := by
      have : (n-2)*y^2 = (n*y)*y - 2*y^2 := by ring
      rw [this]
      nlinarith
    have hA : (2*y + (n-2)*y^2)/n - 1/n - (1-c)/n ≤ -(1/5) * (1/n) := by
      have e : (2*y + (n-2)*y^2)/n - 1/n - (1-c)/n
          = (1/n) * ((2*y + (n-2)*y^2) - 1 - (1-c)) := by ring
      rw [e]
      have : 0 ≤ 1/n := by positivity
      nlinarith
    have hB : (1-1/n)*1 - 1/n + (1/n)/(2*n) ≤ 1 := by
      have : (1/n)/(2*n) ≤ 1/n := by
        rw [div_le_iff₀ (by positivity)]
        have : 0 ≤ 1/n := by positivity
        nlinarith
      have : 0 ≤ 1/n := by positivity
      linarith
    have h1 : Dc n η c (1/n) y 1 ≤ -(1/16) * (1/n) := by
      unfold Dc
      have h3 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 1-η by linarith)
      have h4 := mul_le_mul_of_nonneg_left hB hη0.le
      have h5 : η = (1/8) * (1/n) := by rw [hηn]; field_simp
      have h8 : -(1/5) * (1-η) + 1/8 ≤ -(1/16) := by linarith
      have h9 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ 1/n by positivity)
      have h10 : η * (1/n) = (1/8) * (1/n) * (1/n) := by rw [← h5]
      have h11 : η * 1 = (1/8) * (1/n) := by rw [mul_one]; exact h5
      linarith
    have h6 : -(1/16) * (1/n) ≤ Dc n η c 0 0 0 := by
      rw [hD0]
      have h7 : 1/(8*n^3) ≤ (1/8) * (1/n) := by
        rw [show (1/8) * (1/n) = 1/(8*n) by field_simp]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : n ≤ n^3 := le_self_pow₀ (by linarith) (by norm_num)
        linarith
      have h12 := mul_le_mul h7 (show 1/2 - η ≤ 1/2 by linarith) (show 0 ≤ 1/2 - η by linarith)
        (show 0 ≤ (1/8) * (1/n) by positivity)
      have : 0 ≤ 1/n := by positivity
      linarith
    exact h1.trans h6
  have hρn : ρc k = 1/n := rfl
  set α : ℝ := (1-η) * ((n-2)/(n*c^2)) with hα
  have hα0 : 0 ≤ α :=
    mul_nonneg (by linarith) (div_nonneg (by linarith) (by positivity))
  rcases le_total x (1/n) with h | h
  · have hl : min (x / ρc k) 1 = n * x := by
      have : x / ρc k = n * x := by rw [hρn]; field_simp
      rw [this, min_eq_left]
      rw [le_div_iff₀ hn0] at h; linarith
    rw [hl]
    set β : ℝ := (Dc n η c (1/n) y 1 - Dc n η c 0 0 0) * n - α * (1/n) with hβ
    have e : Dc n η c x (x/c) (n*x) = Dc n η c 0 0 0 + x * (α * x + β) := by
      unfold Dc at hβ ⊢; rw [hβ, hα, hy]; field_simp; ring
    rw [e]
    have h1 : α * x + β ≤ 0 := by
      have h2 := mul_le_mul_of_nonneg_left h hα0
      have h3 : (Dc n η c (1/n) y 1 - Dc n η c 0 0 0) * n ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hn0.le
      linarith
    have := mul_nonpos_of_nonneg_of_nonpos hx0 h1
    linarith
  · have hl : min (x / ρc k) 1 = 1 := by
      have : x / ρc k = n * x := by rw [hρn]; field_simp
      rw [this, min_eq_right]
      rw [div_le_iff₀ hn0] at h; linarith
    rw [hl]
    have hρc : 1/n < c := by
      have : 1/n ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hn
      linarith
    set p : ℝ := (x - 1/n) / (c - 1/n) with hp
    have hd : 0 < c - 1/n := by linarith
    have hp0 : 0 ≤ p := div_nonneg (by linarith) hd.le
    have hp1 : p ≤ 1 := by rw [hp, div_le_one hd]; linarith
    have hxp : x = 1/n + p * (c - 1/n) := by
      have : p * (c - 1/n) = x - 1/n := div_mul_cancel₀ _ hd.ne'
      linarith
    have e : Dc n η c x (x/c) 1 = (1-p) * Dc n η c (1/n) y 1 + p * Dc n η c c 1 1
        + α * ((x - 1/n) * (x - c)) := by
      have hxc' : x/c = y + p * (1 - y) := by
        rw [hy, hxp]; field_simp
      rw [hxc', hα]
      have hyc : y = 1/(n*c) := hy
      unfold Dc
      rw [hxp, hyc]; field_simp; ring
    rw [e, hDc]
    have h1 : α * ((x - 1/n) * (x - c)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα0
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    have h2 := mul_le_mul_of_nonneg_left hDρ (show 0 ≤ 1-p by linarith)
    linarith

/-! ### The play -/

section Second
variable (v : ℝ → ℝ) (k) in
/-- Low types (below `t1`) bid `a m · bnd · U`; higher types bid `β(t) - D0`. -/
noncomputable def Bf (a t1 : ℝ) (j : Fin (k+1)) (z : Sg k × (ℝ × ℝ)) : ℝ :=
  if z.2.1 < t1 then a * t1^k * bnd z.1 j * max 0 (min z.2.2 1)
  else max 0 (cbeta v k z.2.1 - (beta v k t1 - a * t1^k * cc k))

variable {v : ℝ → ℝ} (hv : Values v) (hk : 2 ≤ k) {a t1 : ℝ} (ha : 0 < a)
  (hlo : ∀ t ∈ Ioo (0:ℝ) 1, a ≤ v t) (ht1 : t1 ∈ Ioo (0:ℝ) 1) (hvt1 : v t1 ≤ a * (1 + κc k))

include hk in
lemma bnd_bounds (s : Sg k) (j : Fin (k+1)) : 0 < bnd s j ∧ bnd s j ≤ cc k := by
  obtain ⟨hδ0, hδ, hη0, hη, hc, hc1, hρ0, hρ, hκ0, hκ, hs0, hsρ, hs⟩ := consts hk
  unfold bnd
  split
  · split
    · exact ⟨hρ0, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
  · exact ⟨hs0, by linarith⟩

include hv hk ha ht1 in
lemma Bfm (j : Fin (k+1)) : Measurable (Bf k v a t1 j) := by
  have h1 : Measurable (fun z : Sg k × (ℝ × ℝ) => bnd z.1 j) :=
    (measurable_of_finite (fun s : Sg k => bnd s j)).comp measurable_fst
  have h2 : Measurable (fun z : Sg k × (ℝ × ℝ) => z.2.1) := measurable_fst.comp measurable_snd
  unfold Bf
  refine Measurable.ite (measurableSet_lt h2 measurable_const) ?_ ?_
  · exact (measurable_const.mul h1).mul
      (measurable_const.max ((measurable_snd.comp measurable_snd).min measurable_const))
  · exact measurable_const.max
      (((cbeta_cont hv).measurable.comp h2).sub measurable_const)

include hk ha ht1 in
lemma Bf0 (j : Fin (k+1)) (z : Sg k × (ℝ × ℝ)) : 0 ≤ Bf k v a t1 j z := by
  unfold Bf; split
  · have := (bnd_bounds hk z.1 j).1
    have := ht1.1
    have : (0:ℝ) ≤ max 0 (min z.2.2 1) := le_max_left _ _
    positivity
  · exact le_max_left _ _

/-- The second play, ties split evenly. -/
noncomputable def second : Play k (Sg k) ℝ :=
  mkPlay (Bf k v a t1) (Bfm hv hk ha ht1) (Bf0 hk ha ht1)

omit ha in
include hv hk ht1 in
/-- The bid of a type above `t1`. -/
lemma Bf_high (ha : 0 < a) (j : Fin (k+1)) (s : Sg k) {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (h : t1 ≤ t) :
    Bf k v a t1 j (s, (t, u)) = beta v k t - (beta v k t1 - a * t1^k * cc k) ∧
    a * t1^k * cc k ≤ beta v k t - (beta v k t1 - a * t1^k * cc k) := by
  obtain ⟨hδ0, hδ, hη0, hη, hc, hc1, _⟩ := consts hk
  have hmono := (beta_strict hv (by omega : 1 ≤ k)).monotoneOn (Ioo_subset_Icc_self ht1)
    (Ioo_subset_Icc_self ht) h
  have h2 : a * t1^k * cc k ≤ beta v k t - (beta v k t1 - a * t1^k * cc k) := by linarith
  refine ⟨?_, h2⟩
  have h0 : 0 ≤ a * t1^k * cc k := by
    have := ht1.1
    have : 0 ≤ cc k := by linarith
    positivity
  unfold Bf
  rw [if_neg (not_lt.2 h)]
  dsimp only
  rw [cbeta_eq hv ht, max_eq_right (h0.trans h2)]

/-- Uniform draws below `t` and `r`. -/
lemma ν_box {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr0 : 0 ≤ r) :
    ν τ (Iio t ×ˢ Iio r) = ENNReal.ofReal (t * min r 1) := by
  have h : τ (Iio r) = ENNReal.ofReal (min r 1) := by
    rcases le_total r 1 with h | h
    · rw [τ_Iio hr0 h, min_eq_left h]
    · rw [min_eq_right h, ENNReal.ofReal_one]
      refine le_antisymm prob_le_one ?_
      have := τ_Iio zero_le_one (le_refl (1:ℝ))
      rw [ENNReal.ofReal_one] at this
      rw [← this]; exact measure_mono (Iio_subset_Iio h)
  rw [ν, Measure.prod_prod, τ_Iio ht0 ht1, h, ← ENNReal.ofReal_mul ht0]

lemma ν_ae_box : ∀ᵐ y ∂(ν τ), y.1 ∈ Ioo (0:ℝ) 1 ∧ y.2 ∈ Ioo (0:ℝ) 1 :=
  (ν_ae_fst τ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem).and
    ((Measure.quasiMeasurePreserving_snd (μ := τ) (ν := τ)).ae τ_ae_mem)

include hk ha ht1 in
/-- A low type who bids `a m x` is above each rival with at least this probability. -/
lemma low_below (s : Sg k) (j : Fin (k+1)) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (t1 * min (x / bnd s j) 1)
      ≤ ν τ {y | Bf k v a t1 j (s, y) < a * t1^k * x} := by
  have hb := (bnd_bounds hk s j).1
  rw [← ν_box ht1.1.le ht1.2.le (div_nonneg hx hb.le)]
  refine measure_mono_ae ?_
  filter_upwards [ν_ae_box] with y hy h
  have h1 : y.1 < t1 := h.1
  have h2 : y.2 < x / bnd s j := h.2
  change Bf k v a t1 j (s, y) < a * t1^k * x
  have e : max 0 (min y.2 1) = y.2 := by rw [min_eq_left hy.2.2.le, max_eq_right hy.2.1.le]
  unfold Bf
  rw [if_pos h1]
  dsimp only
  rw [e, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos ha (pow_pos ht1.1 _))
  rw [lt_div_iff₀ hb] at h2; linarith

include hv hk ha ht1 in
/-- A type `t ≥ t1` is above each rival with probability at least `t`. -/
lemma high_below (s : Sg k) (j : Fin (k+1)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h : t1 ≤ t) :
    ENNReal.ofReal t ≤ ν τ {y | Bf k v a t1 j (s, y)
      < beta v k t - (beta v k t1 - a * t1^k * cc k)} := by
  have e := ν_box ht.1.le ht.2.le (zero_le_one (α := ℝ))
  rw [min_self, mul_one] at e
  rw [← e]
  refine measure_mono_ae ?_
  filter_upwards [ν_ae_box] with y hy hbox
  have h1 : y.1 < t := hbox.1
  change Bf k v a t1 j (s, y) < beta v k t - (beta v k t1 - a * t1^k * cc k)
  have hge := (Bf_high hv hk ht1 ha j s (u := y.2) ht h).2
  by_cases hlow : y.1 < t1
  · refine lt_of_lt_of_le ?_ hge
    have e : max 0 (min y.2 1) = y.2 := by rw [min_eq_left hy.2.2.le, max_eq_right hy.2.1.le]
    have hb := bnd_bounds hk s j
    unfold Bf
    rw [if_pos hlow]
    dsimp only
    rw [e, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ (mul_pos ha (pow_pos ht1.1 _))
    exact lt_of_lt_of_le (mul_lt_of_lt_one_right hb.1 hy.2.2) hb.2
  · have h2 := (Bf_high hv hk ht1 ha j s (u := y.2) hy.1 (not_lt.1 hlow)).1
    rw [show (s, y) = (s, (y.1, y.2)) from rfl, h2]
    have := beta_strict hv (by omega : 1 ≤ k) (Ioo_subset_Icc_self hy.1)
      (Ioo_subset_Icc_self ht) h1
    linarith

include hv hk ha ht1 in
/-- Below `a m c` only the low rivals count. -/
lemma dev_low (s : Sg k) (j : Fin (k+1)) {x : ℝ} (hx : 0 ≤ x) (hxc : x ≤ cc k) :
    ν τ {y | Bf k v a t1 j (s, y) ≤ a * t1^k * x}
      ≤ ENNReal.ofReal (t1 * min (x / bnd s j) 1) := by
  have hb := (bnd_bounds hk s j).1
  set r := x / bnd s j with hr
  have hr0 : 0 ≤ r := div_nonneg hx hb.le
  have e : ν τ (Iio t1 ×ˢ Iic r) = ENNReal.ofReal (t1 * min r 1) := by
    have h : τ (Iic r) = ENNReal.ofReal (min r 1) := by
      rcases le_total r 1 with h | h
      · rw [τ_Iic2 hr0 h, min_eq_left h]
      · rw [min_eq_right h, ENNReal.ofReal_one]
        refine le_antisymm prob_le_one ?_
        have := τ_Iic2 zero_le_one (le_refl (1:ℝ))
        rw [ENNReal.ofReal_one] at this
        rw [← this]; exact measure_mono (Iic_subset_Iic.2 h)
    rw [ν, Measure.prod_prod, τ_Iio ht1.1.le ht1.2.le, h, ← ENNReal.ofReal_mul ht1.1.le]
  rw [← e]
  refine measure_mono_ae ?_
  have hne : ∀ᵐ y ∂(ν τ), y.1 ≠ t1 := ν_ae_fst τ (P := fun t => t ≠ t1) (by simp [ae_iff])
  filter_upwards [ν_ae_box, hne] with y hy hyne h
  change Bf k v a t1 j (s, y) ≤ a * t1^k * x at h
  have ham : 0 < a * t1^k := mul_pos ha (pow_pos ht1.1 _)
  by_cases hlow : y.1 < t1
  · have e : max 0 (min y.2 1) = y.2 := by rw [min_eq_left hy.2.2.le, max_eq_right hy.2.1.le]
    unfold Bf at h
    rw [if_pos hlow] at h
    dsimp only at h
    rw [e, mul_assoc] at h
    have := le_of_mul_le_mul_left h ham
    refine ⟨hlow, show y.2 ≤ r from ?_⟩
    rw [hr, le_div_iff₀ hb]; linarith
  · exfalso
    have hlt : t1 < y.1 := lt_of_le_of_ne (not_lt.1 hlow) (Ne.symm hyne)
    have h2 := (Bf_high hv hk ht1 ha j s (u := y.2) hy.1 hlt.le).1
    rw [show (s, y) = (s, (y.1, y.2)) from rfl, h2] at h
    have := beta_strict hv (by omega : 1 ≤ k) (Ioo_subset_Icc_self ht1)
      (Ioo_subset_Icc_self hy.1) hlt
    have := mul_le_mul_of_nonneg_left hxc ham.le
    linarith

include hv hk ha ht1 in
/-- Above `a m c` a deviation beats at most the types up to `X`, where `β(X) ≤ d + D0`. -/
lemma dev_high (s : Sg k) (j : Fin (k+1)) {d X : ℝ} (hX0 : t1 ≤ X) (hX1 : X ≤ 1)
    (hX : ∀ y ∈ Ioo (0:ℝ) 1, beta v k y ≤ d + (beta v k t1 - a * t1^k * cc k) → y ≤ X) :
    ν τ {y | Bf k v a t1 j (s, y) ≤ d} ≤ ENNReal.ofReal X := by
  have hX00 : 0 ≤ X := ht1.1.le.trans hX0
  have e : ν τ {y | y.1 ∈ Iic X} = ENNReal.ofReal X := by
    rw [ν_fst τ measurableSet_Iic, τ_Iic2 hX00 hX1]
  rw [← e]
  refine measure_mono_ae ?_
  filter_upwards [ν_ae_box] with y hy h
  change Bf k v a t1 j (s, y) ≤ d at h
  change y.1 ≤ X
  by_cases hlow : y.1 < t1
  · exact hlow.le.trans hX0
  · have h2 := (Bf_high hv hk ht1 ha j s (u := y.2) hy.1 (not_lt.1 hlow)).1
    rw [show (s, y) = (s, (y.1, y.2)) from rfl, h2] at h
    exact hX _ hy.1 (by linarith)

end Second

/-! ### Two products -/

lemma prod_le_one_factor {ι : Type*} [DecidableEq ι] (J : Finset ι) (f : ι → ℝ)
    (h0 : ∀ j ∈ J, 0 ≤ f j) (h1 : ∀ j ∈ J, f j ≤ 1) {p : ι} (hp : p ∈ J) :
    ∏ j ∈ J, f j ≤ f p := by
  rw [← Finset.mul_prod_erase J f hp]
  exact mul_le_of_le_one_right (h0 p hp)
    (Finset.prod_le_one₀ (fun j hj => h0 j (Finset.mem_of_mem_erase hj))
      (fun j hj => h1 j (Finset.mem_of_mem_erase hj)))

lemma prod_le_two_factors {ι : Type*} [DecidableEq ι] (J : Finset ι) (f : ι → ℝ)
    (h0 : ∀ j ∈ J, 0 ≤ f j) (h1 : ∀ j ∈ J, f j ≤ 1) {p q : ι} (hp : p ∈ J) (hq : q ∈ J)
    (hpq : p ≠ q) : ∏ j ∈ J, f j ≤ f p * f q := by
  rw [← Finset.mul_prod_erase J f hp]
  refine mul_le_mul_of_nonneg_left ?_ (h0 p hp)
  exact prod_le_one_factor _ f (fun j hj => h0 j (Finset.mem_of_mem_erase hj))
    (fun j hj => h1 j (Finset.mem_of_mem_erase hj)) (Finset.mem_erase.2 ⟨hpq.symm, hq⟩)

/-- Bound for a deviation below `a m c`: `Π_{j≠i} min(x/bnd_j,1)` round by round. -/
lemma prod_dev (hk : 2 ≤ k) (i : Fin (k+1)) (s : Sg k) {x : ℝ} (hx : 0 ≤ x) (hxc : x ≤ cc k) :
    ∏ j ∈ Finset.univ.erase i, min (x / bnd s j) 1
      ≤ tab i (x / cc k) ((x / cc k)^2) 1 (min (x / ρc k) 1) s := by
  obtain ⟨hδ0, hδ, hη0, hη, hc, hc1, hρ0, _⟩ := consts hk
  have hc0 : 0 < cc k := by linarith
  have h0 : ∀ j ∈ Finset.univ.erase i, 0 ≤ min (x / bnd s j) 1 := fun j _ =>
    le_min (div_nonneg hx (bnd_bounds hk s j).1.le) zero_le_one
  have h1 : ∀ j ∈ Finset.univ.erase i, min (x / bnd s j) 1 ≤ 1 := fun j _ => min_le_right _ _
  have hmem : ∀ j, j ≠ i → j ∈ Finset.univ.erase i := fun j hj =>
    Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
  unfold tab
  split
  · rename_i hs
    split
    · exact Finset.prod_le_one₀ h0 h1
    · rename_i hi
      refine (prod_le_one_factor _ _ h0 h1 (hmem s.1 hi)).trans (le_of_eq ?_)
      have : bnd s s.1 = ρc k := by rw [bnd, if_pos (Or.inl rfl), if_pos hs]
      rw [this]
  · rename_i hs
    have hb : ∀ j, (j = s.1 ∨ j = s.2) → min (x / bnd s j) 1 ≤ x / cc k := by
      intro j hj
      have : bnd s j = cc k := by rw [bnd, if_pos hj, if_neg hs]
      rw [this]; exact min_le_left _ _
    split
    · rename_i hi
      rcases hi with hi | hi
      · have : s.2 ≠ i := fun h => hs (hi.trans h.symm)
        exact (prod_le_one_factor _ _ h0 h1 (hmem _ this)).trans (hb _ (Or.inr rfl))
      · have : s.1 ≠ i := fun h => hs (h.trans hi.symm)
        exact (prod_le_one_factor _ _ h0 h1 (hmem _ this)).trans (hb _ (Or.inl rfl))
    · rename_i hi
      rw [not_or] at hi
      refine (prod_le_two_factors _ _ h0 h1 (hmem _ hi.1) (hmem _ hi.2) hs).trans ?_
      rw [sq]
      exact mul_le_mul (hb _ (Or.inl rfl)) (hb _ (Or.inr rfl)) (h0 _ (hmem _ hi.2))
        (div_nonneg hx hc0.le)

/-- What a low type wins in each round, as a function of the own draw `u`. -/
lemma prod_win (hk : 2 ≤ k) (i : Fin (k+1)) (s : Sg k) :
    ENNReal.ofReal (tab i (1/2 - 2 * sc k) 0 (1 - nn k * sc k) 0 s)
      ≤ ∫⁻ u, ENNReal.ofReal (∏ j ∈ Finset.univ.erase i, min (bnd s i * u / bnd s j) 1) ∂τ := by
  obtain ⟨hδ0, hδ, hη0, hη, hc, hc1, hρ0, hρ, hκ0, hκ, hs0, hsρ, hs⟩ := consts hk
  have hc0 : 0 < cc k := by linarith
  have hn := nn_ge hk
  unfold tab
  split
  · rename_i heq
    split
    swap
    · rw [ENNReal.ofReal_zero]; exact zero_le
    rename_i hi
    have hbi : bnd s i = ρc k := by rw [bnd, if_pos (Or.inl hi.symm), if_pos heq]
    have hbj : ∀ j ∈ Finset.univ.erase i, bnd s j = sc k := by
      intro j hj
      have h1 : j ≠ i := Finset.ne_of_mem_erase hj
      rw [bnd, if_neg]
      rintro (h | h)
      · exact h1 (h.trans hi)
      · exact h1 (h.trans (heq.symm.trans hi))
    have hr : nn k * sc k = sc k / ρc k := by unfold ρc; field_simp
    have hr0 : 0 ≤ sc k / ρc k := div_nonneg hs0.le hρ0.le
    have hr1 : sc k / ρc k ≤ 1 := by rw [div_le_one hρ0]; exact hsρ
    have e : ENNReal.ofReal (1 - nn k * sc k)
        = ∫⁻ u, (Ici (sc k / ρc k)).indicator (fun _ => (1:ℝ≥0∞)) u ∂τ := by
      rw [lintegral_indicator_const measurableSet_Ici, one_mul, hr,
        ← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, τ_Iio hr0 hr1,
        ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_one]
    rw [e]
    refine lintegral_mono (fun u => ?_)
    by_cases hu : u ∈ Ici (sc k / ρc k)
    swap
    · rw [indicator_of_notMem hu]; exact zero_le
    rw [indicator_of_mem hu, ← ENNReal.ofReal_one]
    refine le_of_eq (congrArg _ ?_)
    refine (Finset.prod_eq_one (fun j hj => ?_)).symm
    rw [hbi, hbj j hj]
    refine min_eq_right ?_
    rw [le_div_iff₀ hs0, one_mul]
    have : sc k / ρc k ≤ u := hu
    rw [div_le_iff₀ hρ0] at this
    linarith
  · rename_i hne
    split
    swap
    · rw [ENNReal.ofReal_zero]; exact zero_le
    rename_i hi
    -- the partner
    obtain ⟨p, hpi, hps, hrest⟩ : ∃ p, p ≠ i ∧ (p = s.1 ∨ p = s.2) ∧
        ∀ j, j ≠ i → j ≠ p → ¬ (j = s.1 ∨ j = s.2) := by
      rcases hi with hi | hi
      · refine ⟨s.2, fun h => hne (hi.trans h.symm), Or.inr rfl, fun j h1 h2 h => ?_⟩
        rcases h with h | h
        · exact h1 (h.trans hi)
        · exact h2 h
      · refine ⟨s.1, fun h => hne (h.trans hi.symm), Or.inl rfl, fun j h1 h2 h => ?_⟩
        rcases h with h | h
        · exact h2 h
        · exact h1 (h.trans hi)
    have hbi : bnd s i = cc k := by
      have h : i = s.1 ∨ i = s.2 := hi.imp Eq.symm Eq.symm
      rw [bnd, if_pos h, if_neg hne]
    have hbp : bnd s p = cc k := by rw [bnd, if_pos hps, if_neg hne]
    have hpm : p ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hpi, Finset.mem_univ _⟩
    have hpt : ∀ u ∈ Ioo (0:ℝ) 1, u - 2 * sc k
        ≤ ∏ j ∈ Finset.univ.erase i, min (bnd s i * u / bnd s j) 1 := by
      intro u hu
      have hnn : 0 ≤ ∏ j ∈ Finset.univ.erase i, min (bnd s i * u / bnd s j) 1 := by
        refine Finset.prod_nonneg (fun j _ => le_min ?_ zero_le_one)
        have := (bnd_bounds hk s i).1
        have := (bnd_bounds hk s j).1
        have := hu.1
        positivity
      rcases lt_or_ge (cc k * u) (sc k) with h | h
      · refine le_trans ?_ hnn
        have h1 : (71/72) * u ≤ cc k * u := mul_le_mul_of_nonneg_right hc hu.1.le
        linarith
      · rw [← Finset.mul_prod_erase _ _ hpm]
        have h1 : min (bnd s i * u / bnd s p) 1 = u := by
          rw [hbi, hbp, mul_div_cancel_left₀ _ hc0.ne', min_eq_left hu.2.le]
        have h2 : ∏ j ∈ (Finset.univ.erase i).erase p, min (bnd s i * u / bnd s j) 1 = 1 := by
          refine Finset.prod_eq_one (fun j hj => ?_)
          have hjp := Finset.ne_of_mem_erase hj
          have hji := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have : bnd s j = sc k := by rw [bnd, if_neg (hrest j hji hjp)]
          rw [hbi, this]
          refine min_eq_right ?_
          rw [le_div_iff₀ hs0, one_mul]; exact h
        rw [h1, h2, mul_one]; linarith
    have hi1 : Integrable (fun u : ℝ => u) τ := by
      unfold τ
      exact (continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
    have hint : ∫ u, (u - 2 * sc k) ∂τ = 1/2 - 2 * sc k := by
      rw [integral_sub hi1 (integrable_const _), integral_const, probReal_univ, one_smul]
      congr 1
      rw [τ, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_id]
      norm_num
    set f : ℝ → ℝ := fun u => max (u - 2 * sc k) 0 with hf
    have hfi : Integrable f τ := (hi1.sub (integrable_const _)).pos_part
    have h1 : 1/2 - 2 * sc k ≤ ∫ u, f u ∂τ := by
      rw [← hint]
      exact integral_mono (hi1.sub (integrable_const _)) hfi (fun u => le_max_left _ _)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall (fun u => le_max_right _ _))]
    refine lintegral_mono_ae ?_
    filter_upwards [τ_ae_mem] with u hu
    refine ENNReal.ofReal_le_ofReal (max_le (hpt u hu) (Finset.prod_nonneg (fun j _ => ?_)))
    refine le_min ?_ zero_le_one
    have := (bnd_bounds hk s i).1
    have := (bnd_bounds hk s j).1
    have := hu.1
    positivity

/-! ### No regret of the second play -/

section Regret
variable {v : ℝ → ℝ} (hv : Values v) (hk : 2 ≤ k) {a t1 : ℝ} (ha : 0 < a)
  (hlo : ∀ t ∈ Ioo (0:ℝ) 1, a ≤ v t) (ht1 : t1 ∈ Ioo (0:ℝ) 1) (hvt1 : v t1 ≤ a * (1 + κc k))

/-- Expected (scaled) winning probability and payment of a low type. -/
noncomputable def Lw (k : ℕ) : ℝ :=
  (1 - ηc k) * (2 * (1/2 - 2 * sc k)) / nn k + ηc k * (1 - nn k * sc k) / nn k
noncomputable def Ep (k : ℕ) : ℝ :=
  (1 - ηc k) * (cc k + (nn k - 2) * (sc k / 2)) / nn k
    + ηc k * (ρc k / 2 + (nn k - 1) * (sc k / 2)) / nn k

/-- The payoff of a low type against every deviation below `a m c`. -/
lemma low_ineq (hk : 2 ≤ k) {w x : ℝ} (hw : 1 ≤ w) (hwk : w ≤ 1 + κc k) (hx : 0 ≤ x)
    (hxc : x ≤ cc k) {H : ℝ}
    (hH : H ≤ (1 - ηc k) * (2 * (x / cc k) + (nn k - 2) * (x / cc k)^2) / nn k
      + ηc k * (1 + (nn k - 1) * min (x / ρc k) 1) / nn k) (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    w * H - x ≤ w * Lw k - Ep k ∧ H - x - δc k ≤ 0 := by
  obtain ⟨hδ0, hδ, hη0, hη, hc, hc1, hρ0, hρ, hκ0, hκ, hs0, hsρ, hs⟩ := consts hk
  have hn := nn_ge hk
  have hn0 : 0 < nn k := by linarith
  obtain ⟨hD, hD0⟩ := D_le hk hx hxc
  set n := nn k with hnn
  set η := ηc k with hηd
  set c := cc k with hcd
  set l := min (x / ρc k) 1 with hl
  have hc0 : 0 < c := by linarith
  have hρn : ρc k = 1/n := rfl
  have hδn : δc k = 1 - c := by rw [hcd, cc]; ring
  set u0 : ℝ → ℝ := fun w => (1-η) * (w - c) / n + η * (w - (1/n)/2) / n with hu0
  have hDe : H - x - u0 1 ≤ Dc n η c x (x/c) l := by
    have e : Dc n η c x (x/c) l = ((1-η) * (2 * (x/c) + (n-2) * (x/c)^2) / n
        + η * (1 + (n-1) * l) / n) - x - u0 1 := by
      simp only [Dc, hu0]; field_simp; ring
    linarith
  have hD00 : Dc n η c 0 0 0 = δc k - u0 1 := by
    have e : δc k = 1/(8*n^2) := rfl
    have e2 : η = 1/(8*n) := rfl
    have e3 : c = 1 - 1/(8*n^2) := rfl
    simp only [Dc, hu0]; rw [e, e2, e3]; field_simp; ring
  refine ⟨?_, by linarith⟩
  set err : ℝ := (1-η) * (4 * w * sc k + (n-2) * (sc k/2)) / n
    + η * (w * n * sc k + (n-1) * (sc k/2)) / n with herr
  have hU : w * Lw k - Ep k = u0 w - err := by
    unfold Lw Ep
    rw [← hnn, ← hηd, ← hcd, hρn, herr]; simp only [hu0]; field_simp; ring
  have herr2 : err ≤ 2 * sc k := by
    have hw2 : w ≤ 101/100 := by linarith
    have h1 : 4 * w * sc k + (n-2) * (sc k/2) ≤ n * (2 * sc k - sc k / 10) := by
      have h3 : w * sc k ≤ (101/100) * sc k := mul_le_mul_of_nonneg_right hw2 hs0.le
      have h4 : 3 * sc k ≤ n * sc k := mul_le_mul_of_nonneg_right hn hs0.le
      nlinarith
    have h2 : w * n * sc k + (n-1) * (sc k/2) ≤ n * (2 * sc k) := by
      have h3 : w * (n * sc k) ≤ (101/100) * (n * sc k) :=
        mul_le_mul_of_nonneg_right hw2 (mul_nonneg hn0.le hs0.le)
      have h4 : 3 * sc k ≤ n * sc k := mul_le_mul_of_nonneg_right hn hs0.le
      nlinarith
    have e1 : (1-η) * (4 * w * sc k + (n-2) * (sc k/2)) / n ≤ (1-η) * (2 * sc k - sc k / 10) := by
      rw [div_le_iff₀ hn0]
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-η by linarith)
      linarith
    have e2 : η * (w * n * sc k + (n-1) * (sc k/2)) / n ≤ η * (2 * sc k) := by
      rw [div_le_iff₀ hn0]
      have := mul_le_mul_of_nonneg_left h2 hη0.le
      linarith
    have : 0 ≤ η * (sc k / 10) := by positivity
    nlinarith
  have hwe : w * H - x - u0 w = (H - x - u0 1) + (w - 1) * (H - 1/n) := by
    simp only [hu0]; field_simp; ring
  have h3 : (w - 1) * (H - 1/n) ≤ κc k := by
    have h4 : H - 1/n ≤ 1 := by
      have : 0 ≤ 1/n := by positivity
      linarith
    calc (w - 1) * (H - 1/n) ≤ (w - 1) * 1 := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ ≤ κc k := by linarith
  rw [hU]
  linarith

set_option maxHeartbeats 2000000 in
include hv hk ha hlo ht1 hvt1 in
/-- **The second play has no regret** (usual condition, any tie rule for the deviator). -/
theorem second_usual : (second hv hk ha ht1).Usual (σF k) τ v := by
  haveI := σF_prob hk
  intro i d hd G' hG'
  obtain ⟨G, hG⟩ : ∃ G : Play k (Sg k) ℝ, G = second hv hk ha ht1 := ⟨_, rfl⟩
  rw [← hG] at hG' ⊢
  have hBu : ∀ j y, G.B j y = Bf k v a t1 j y := fun _ _ => by rw [hG]; rfl
  have hfull : ∀ ω, ∑ j, G.q j ω = 1 := fun ω => by
    rw [hG]; exact evenTie_sum (k := k) (S := Sg k) (R := ℝ) (Bf k v a t1) ω
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hδ0, hδ, hη0, hη, hc, hc1, hρ0, hρ, hκ0, hκ, hs0, hsρ, hs⟩ := consts hk
  have hc0 : 0 < cc k := by linarith
  set m : ℝ := t1^k with hm
  have hm0 : 0 < m := pow_pos ht1.1 _
  have ham : 0 < a * m := mul_pos ha hm0
  set D0 : ℝ := beta v k t1 - a * m * cc k with hD0
  have ht1I := Ioo_subset_Icc_self ht1
  have hBm : ∀ j s, Measurable (fun y : ℝ × ℝ => Bf k v a t1 j (s, y)) := fun j s =>
    (Bfm hv hk ha ht1 j).comp measurable_prodMk_left
  -- the winning probability of the deviator
  have hdev : ∀ t, G'.W (σF k) τ i t
      ≤ ∫⁻ s, ∏ j ∈ Finset.univ.erase i, ν τ {y | Bf k v a t1 j (s, y) ≤ d} ∂(σF k) := by
    intro t
    set E : Set (Sg k × (Fin (k+1) → ℝ × ℝ)) := {ω | ∀ j, j ≠ i → Bf k v a t1 j (ω.1, ω.2 j) ≤ d}
      with hE
    have hEm : MeasurableSet E := by
      rw [hE]; simp only [setOf_forall]
      exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
        measurableSet_le ((Bfm hv hk ha ht1 j).comp
          (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
          measurable_const))
    have h1 : G'.W (σF k) τ i t ≤ μ (σF k) τ k E := by
      rw [Play.W, ← lintegral_indicator_one hEm]
      refine lintegral_mono (fun ω => ?_)
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω, Pi.one_apply]
        refine ENNReal.ofReal_le_one.2 ?_
        exact (Finset.single_le_sum (fun j _ => G'.hq0 j _) (Finset.mem_univ i)).trans (G'.hq1 _)
      · rw [indicator_of_notMem hω]
        have hz : G'.q i (upd i t ω) = 0 := by
          by_contra hcon
          refine hω (fun j hj => ?_)
          have h2 := G'.hqw i _ hcon j
          have e1 : (upd i t ω).2 j = ω.2 j := by simp [upd, Function.update_of_ne hj]
          rw [hG'.1, hG'.2 j hj, hBu, e1] at h2
          exact h2
        rw [hz, ENNReal.ofReal_zero]
    refine h1.trans (le_of_eq ?_)
    rw [μ, Measure.prod_apply hEm]
    refine lintegral_congr (fun s => ?_)
    have e : Prod.mk s ⁻¹' E = {x | ∀ j, j ≠ i → x j ∈ {y | Bf k v a t1 j (s, y) ≤ d}} := rfl
    rw [e, pi_split τ i (fun j _ => {y | Bf k v a t1 j (s, y) ≤ d})
      (fun j => measurableSet_le ((hBm j s).comp measurable_snd) measurable_const)]
    simp only [lintegral_const, measure_univ, mul_one]
    have := Fin.prod_univ_succAbove
      (fun j => if j = i then (1:ℝ≥0∞) else ν τ {y | Bf k v a t1 j (s, y) ≤ d}) i
    rw [if_pos rfl, one_mul] at this
    rw [show (∏ l : Fin k, ν τ {y | Bf k v a t1 (i.succAbove l) (s, y) ≤ d})
      = ∏ l : Fin k, (if i.succAbove l = i then (1:ℝ≥0∞)
        else ν τ {y | Bf k v a t1 (i.succAbove l) (s, y) ≤ d}) from
      Finset.prod_congr rfl (fun l _ => (if_neg (i.succAbove_ne l)).symm), ← this,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, one_mul]
    exact Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))
  -- the winning probability in the play
  have hwin : ∀ t, ∫⁻ s, ∫⁻ y, ∏ j ∈ Finset.univ.erase i,
        ν τ {z | Bf k v a t1 j (s, z) < Bf k v a t1 i (s, (t, y.2))} ∂(ν τ) ∂(σF k)
      ≤ G.W (σF k) τ i t := by
    intro t
    set E : Set (Sg k × (Fin (k+1) → ℝ × ℝ)) := {ω | ∀ j, j ≠ i →
      Bf k v a t1 j (ω.1, ω.2 j) < Bf k v a t1 i (ω.1, (t, (ω.2 i).2))} with hE
    have hown : Measurable (fun ω : Sg k × (Fin (k+1) → ℝ × ℝ) =>
        Bf k v a t1 i (ω.1, (t, (ω.2 i).2))) :=
      (Bfm hv hk ha ht1 i).comp (measurable_fst.prodMk (measurable_const.prodMk
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))))
    have hEm : MeasurableSet E := by
      rw [hE]; simp only [setOf_forall]
      exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
        measurableSet_lt ((Bfm hv hk ha ht1 j).comp
          (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))) hown))
    have h1 : μ (σF k) τ k E ≤ G.W (σF k) τ i t := by
      rw [Play.W, ← lintegral_indicator_one hEm]
      refine lintegral_mono (fun ω => ?_)
      by_cases hω : ω ∈ E
      swap
      · rw [indicator_of_notMem hω]; exact zero_le
      rw [indicator_of_mem hω, Pi.one_apply]
      have hz : ∀ j, j ≠ i → G.q j (upd i t ω) = 0 := by
        intro j hj
        by_contra hcon
        have h2 := G.hqw j _ hcon i
        have e1 : (upd i t ω).2 j = ω.2 j := by simp [upd, Function.update_of_ne hj]
        have e2 : (upd i t ω).2 i = (t, (ω.2 i).2) := by simp [upd]
        rw [hBu, hBu, e1, e2] at h2
        exact absurd h2 (not_le.2 (hω j hj))
      have hq : G.q i (upd i t ω) = 1 := by
        rw [← hfull (upd i t ω)]
        exact (Finset.sum_eq_single i (fun j _ hj => hz j hj)
          (fun h => absurd (Finset.mem_univ i) h)).symm
      rw [hq, ENNReal.ofReal_one]
    refine le_trans (le_of_eq ?_) h1
    rw [μ, Measure.prod_apply hEm]
    refine lintegral_congr (fun s => ?_)
    have e : Prod.mk s ⁻¹' E = {x | ∀ j, j ≠ i →
        x j ∈ {z | Bf k v a t1 j (s, z) < Bf k v a t1 i (s, (t, (x i).2))}} := rfl
    rw [e, pi_split τ i (fun j y => {z | Bf k v a t1 j (s, z) < Bf k v a t1 i (s, (t, y.2))})
      (fun j => measurableSet_lt ((hBm j s).comp measurable_snd)
        ((Bfm hv hk ha ht1 i).comp (measurable_const.prodMk (measurable_const.prodMk
          (measurable_snd.comp measurable_fst)))))]
    refine lintegral_congr (fun y => ?_)
    have := Fin.prod_univ_succAbove (fun j => if j = i then (1:ℝ≥0∞)
      else ν τ {z | Bf k v a t1 j (s, z) < Bf k v a t1 i (s, (t, y.2))}) i
    rw [if_pos rfl, one_mul] at this
    rw [show (∏ l : Fin k,
        ν τ {z | Bf k v a t1 (i.succAbove l) (s, z) < Bf k v a t1 i (s, (t, y.2))})
      = ∏ l : Fin k, (if i.succAbove l = i then (1:ℝ≥0∞)
        else ν τ {z | Bf k v a t1 (i.succAbove l) (s, z) < Bf k v a t1 i (s, (t, y.2))}) from
      Finset.prod_congr rfl (fun l _ => (if_neg (i.succAbove_ne l)).symm), ← this,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, one_mul]
    exact Finset.prod_congr rfl (fun j hj => (if_neg (Finset.ne_of_mem_erase hj)).symm)
  -- it is enough to compare real numbers
  have finish : ∀ t ∈ Ioo (0:ℝ) 1, ∀ P' P E : ℝ, 0 ≤ P' → 0 ≤ P → 0 ≤ E →
      G'.W (σF k) τ i t ≤ ENNReal.ofReal P' → ENNReal.ofReal P ≤ G.W (σF k) τ i t →
      G.Pay (σF k) τ i t = ENNReal.ofReal E → v t * P' + E ≤ v t * P + d →
      ENNReal.ofReal (v t) * G'.W (σF k) τ i t + G.Pay (σF k) τ i t
        ≤ ENNReal.ofReal (v t) * G.W (σF k) τ i t + ENNReal.ofReal d := by
    intro t ht P' P E h1 h2 h3 h4 h5 h6 h7
    have hvt := (hv.pos t ht).le
    have h := ENNReal.ofReal_le_ofReal h7
    rw [ENNReal.ofReal_add (mul_nonneg hvt h1) h3, ENNReal.ofReal_add (mul_nonneg hvt h2) hd,
      ENNReal.ofReal_mul hvt, ENNReal.ofReal_mul hvt] at h
    rw [h6]
    exact le_trans (add_le_add_left (mul_le_mul_right h4 _) _)
      (h.trans (add_le_add_left (mul_le_mul_right h5 _) _))
  -- deviations below `a m c`
  have hlowdev : d ≤ a * m * cc k → ∀ t, ∃ x H : ℝ, d = a * m * x ∧ 0 ≤ x ∧ x ≤ cc k ∧ 0 ≤ H ∧
      H ≤ 1 ∧ H ≤ (1 - ηc k) * (2 * (x / cc k) + (nn k - 2) * (x / cc k)^2) / nn k
        + ηc k * (1 + (nn k - 1) * min (x / ρc k) 1) / nn k ∧
      G'.W (σF k) τ i t ≤ ENNReal.ofReal (m * H) := by
    intro hdm t
    set x := d / (a * m) with hx
    have hdx : d = a * m * x := by rw [hx]; field_simp
    have hx0 : 0 ≤ x := div_nonneg hd ham.le
    have hxc : x ≤ cc k := by rw [hx, div_le_iff₀ ham]; linarith
    set f : Sg k → ℝ := fun s => ∏ j ∈ Finset.univ.erase i, min (x / bnd s j) 1 with hf
    have hf0 : ∀ s, 0 ≤ f s := fun s => Finset.prod_nonneg (fun j _ =>
      le_min (div_nonneg hx0 (bnd_bounds hk s j).1.le) zero_le_one)
    have hf1 : ∀ s, f s ≤ 1 := fun s => Finset.prod_le_one₀ (fun j _ =>
      le_min (div_nonneg hx0 (bnd_bounds hk s j).1.le) zero_le_one) (fun j _ => min_le_right _ _)
    have hsum1 : ∑ s : Sg k, wt k s = 1 := by
      have h := lint_σF hk (fun _ => 1) (fun _ => zero_le_one)
      simp only [ENNReal.ofReal_one, lintegral_one, mul_one, measure_univ] at h
      exact (ENNReal.ofReal_eq_one.1 h.symm)
    refine ⟨x, ∑ s, wt k s * f s, hdx, hx0, hxc,
      Finset.sum_nonneg (fun s _ => mul_nonneg (wt_nonneg hk s) (hf0 s)), ?_, ?_, ?_⟩
    · rw [← hsum1]
      exact Finset.sum_le_sum (fun s _ => mul_le_of_le_one_right (wt_nonneg hk s) (hf1 s))
    · rw [← sum_wt hk1 i]
      exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (prod_dev hk i s hx0 hxc)
        (wt_nonneg hk s))
    · refine (hdev t).trans ?_
      rw [ENNReal.ofReal_mul hm0.le, ← lint_σF hk f hf0, ← lintegral_const_mul' _ _
        ENNReal.ofReal_ne_top]
      refine lintegral_mono (fun s => ?_)
      have h1 : ∏ j ∈ Finset.univ.erase i, ν τ {y | Bf k v a t1 j (s, y) ≤ d}
          ≤ ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (t1 * min (x / bnd s j) 1) := by
        refine Finset.prod_le_prod' (fun j _ => ?_)
        rw [hdx]; exact dev_low hv hk ha ht1 s j hx0 hxc
      refine h1.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => mul_nonneg ht1.1.le
        (le_min (div_nonneg hx0 (bnd_bounds hk s j).1.le) zero_le_one)),
        ← ENNReal.ofReal_mul hm0.le, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.add_sub_cancel]
  -- deviations above `a m c`
  have hhighdev : a * m * cc k < d → ∀ t, ∃ X : ℝ, t1 ≤ X ∧ X ≤ 1 ∧ beta v k X ≤ d + D0 ∧
      G'.W (σF k) τ i t ≤ ENNReal.ofReal (X^k) := by
    intro hdm t
    have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hb := beta_strict hv hk1
    have hge : beta v k t1 ≤ d + D0 := by rw [hD0]; linarith
    obtain ⟨X, hX0, hX1, hXd, hX⟩ : ∃ X, t1 ≤ X ∧ X ≤ 1 ∧ beta v k X ≤ d + D0 ∧
        ∀ y ∈ Ioo (0:ℝ) 1, beta v k y ≤ d + D0 → y ≤ X := by
      by_cases h1 : beta v k 1 ≤ d + D0
      · exact ⟨1, ht1.2.le, le_rfl, h1, fun y hy _ => hy.2.le⟩
      · have hmem : d + D0 ∈ Icc (beta v k t1) (beta v k 1) := ⟨hge, (not_le.1 h1).le⟩
        have hsub : Icc t1 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ht1.1.le le_rfl
        obtain ⟨X, hXI, hXd⟩ := intermediate_value_Icc ht1.2.le ((beta_cont hv).mono hsub) hmem
        refine ⟨X, hXI.1, hXI.2, hXd.le, fun y hy h => ?_⟩
        exact (hb.le_iff_le (Ioo_subset_Icc_self hy) (hsub hXI)).1 (h.trans_eq hXd.symm)
    refine ⟨X, hX0, hX1, hXd, (hdev t).trans ?_⟩
    have hX00 : 0 ≤ X := ht1.1.le.trans hX0
    have h2 : ∀ s, ∏ j ∈ Finset.univ.erase i, ν τ {y | Bf k v a t1 j (s, y) ≤ d}
        ≤ ENNReal.ofReal (X^k) := by
      intro s
      refine le_trans (Finset.prod_le_prod' (g := fun _ => ENNReal.ofReal X)
        (fun j _ => dev_high hv hk ha ht1 s j hX0 hX1 hX)) ?_
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        Nat.add_sub_cancel, ENNReal.ofReal_pow hX00]
    exact (lintegral_mono h2).trans (by rw [lintegral_const, measure_univ, mul_one])
  filter_upwards [τ_ae_mem] with t ht
  have htI := Ioo_subset_Icc_self ht
  have hvt : a ≤ v t := hlo t ht
  have hXI : ∀ X, t1 ≤ X → X ≤ 1 → X ∈ Icc (0:ℝ) 1 := fun X h0 h1 => ⟨ht1.1.le.trans h0, h1⟩
  rcases lt_or_ge t t1 with htlow | hthigh
  · -- a low type
    have hwv : v t ≤ a * (1 + κc k) := (hv.mono ht ht1 htlow.le).trans hvt1
    set w := v t / a with hw
    have hw1 : 1 ≤ w := by rw [hw, le_div_iff₀ ha]; linarith
    have hwk : w ≤ 1 + κc k := by rw [hw, div_le_iff₀ ha]; linarith
    have hva : v t = a * w := by rw [hw]; field_simp
    have hn := nn_ge hk
    have hLw0 : 0 ≤ Lw k := by
      unfold Lw
      have h1 : 0 ≤ 1/2 - 2 * sc k := by linarith
      have h2 : 0 ≤ 1 - nn k * sc k := by
        have : nn k * sc k ≤ nn k * ρc k := mul_le_mul_of_nonneg_left hsρ (by linarith)
        have e : nn k * ρc k = 1 := by unfold ρc; have : nn k ≠ 0 := by positivity
                                       field_simp
        linarith
      have h3 : 0 ≤ 1 - ηc k := by linarith
      have h4 : 0 ≤ nn k := by linarith
      have := hη0.le
      positivity
    have hEp0 : 0 ≤ Ep k := by
      unfold Ep
      have h3 : 0 ≤ 1 - ηc k := by linarith
      have h4 : 0 ≤ nn k - 2 := by linarith
      have h5 : 0 ≤ nn k - 1 := by linarith
      have h6 : 0 ≤ nn k := by linarith
      have := hη0.le
      have := hρ0.le
      have := hs0.le
      have := hc0.le
      positivity
    have hbid : ∀ s, ∀ u ∈ Ioo (0:ℝ) 1, Bf k v a t1 i (s, (t, u)) = a * m * (bnd s i * u) := by
      intro s u hu
      unfold Bf
      rw [if_pos htlow]
      dsimp only
      rw [min_eq_left hu.2.le, max_eq_right hu.1.le, hm]; ring
    have hPay : G.Pay (σF k) τ i t = ENNReal.ofReal (a * m * Ep k) := by
      have h1 : G.Pay (σF k) τ i t
          = ∫⁻ s, ∫⁻ y, ENNReal.ofReal (Bf k v a t1 i (s, (t, y.2))) ∂(ν τ) ∂(σF k) := by
        have hfm : Measurable (fun p : Sg k × (ℝ × ℝ) =>
            ENNReal.ofReal (Bf k v a t1 i (p.1, (t, p.2.2)))) :=
          ((Bfm hv hk ha ht1 i).comp (measurable_fst.prodMk (measurable_const.prodMk
            (measurable_snd.comp measurable_snd)))).ennreal_ofReal
        have h := lint_marg (σF k) τ i (fun p => ENNReal.ofReal (Bf k v a t1 i (p.1, (t, p.2.2)))) hfm
        dsimp only at h
        rw [← h, Play.Pay]
        refine lintegral_congr (fun ω => congrArg ENNReal.ofReal ?_)
        have e : (upd i t ω).2 i = (t, (ω.2 i).2) := by simp [upd]
        rw [Play.b, hBu, e]
        rfl
      have h2 : ∀ s, ∫⁻ y, ENNReal.ofReal (Bf k v a t1 i (s, (t, y.2))) ∂(ν τ)
          = ENNReal.ofReal (a * m * (bnd s i / 2)) := by
        intro s
        have hsnd : MeasurePreserving Prod.snd (ν τ) τ := by unfold ν; exact measurePreserving_snd
        have hgm : Measurable (fun u => ENNReal.ofReal (Bf k v a t1 i (s, (t, u)))) :=
          ((Bfm hv hk ha ht1 i).comp (measurable_const.prodMk
            (measurable_const.prodMk measurable_id))).ennreal_ofReal
        rw [hsnd.lintegral_comp hgm]
        have hi1 : Integrable (fun u : ℝ => a * m * (bnd s i * u)) τ := by
          unfold τ
          exact ((show Continuous (fun u : ℝ => a * m * (bnd s i * u)) by
            fun_prop).integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
        have h3 : ∫⁻ u, ENNReal.ofReal (Bf k v a t1 i (s, (t, u))) ∂τ
            = ∫⁻ u, ENNReal.ofReal (a * m * (bnd s i * u)) ∂τ := by
          refine lintegral_congr_ae ?_
          filter_upwards [τ_ae_mem] with u hu
          rw [hbid s u hu]
        rw [h3, ← ofReal_integral_eq_lintegral_ofReal hi1]
        · congr 1
          rw [integral_const_mul, integral_const_mul, τ, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le zero_le_one, integral_id]
          ring
        · filter_upwards [τ_ae_mem] with u hu
          have := (bnd_bounds hk s i).1
          have := hu.1
          simp only [Pi.zero_apply]; positivity
      rw [h1]
      simp only [h2]
      rw [lint_σF hk (fun s => a * m * (bnd s i / 2)) (fun s => by
        have := (bnd_bounds hk s i).1; positivity)]
      congr 1
      have e : ∀ s : Sg k, wt k s * (a * m * (bnd s i / 2))
          = a * m * (wt k s * tab i (cc k / 2) (sc k / 2) (ρc k / 2) (sc k / 2) s) := by
        intro s
        have : bnd s i / 2 = tab i (cc k / 2) (sc k / 2) (ρc k / 2) (sc k / 2) s := by
          unfold bnd tab
          have h1 : (i = s.1 ∨ i = s.2) ↔ (s.1 = i ∨ s.2 = i) := by
            constructor <;> exact fun h => h.imp Eq.symm Eq.symm
          by_cases h2 : s.1 = s.2
          · by_cases h3 : s.1 = i
            · have : i = s.1 ∨ i = s.2 := Or.inl h3.symm
              rw [if_pos this, if_pos h2, if_pos h2, if_pos h3]
            · have : ¬ (i = s.1 ∨ i = s.2) := by
                rw [h1, not_or]; exact ⟨h3, h2 ▸ h3⟩
              rw [if_neg this, if_pos h2, if_neg h3]
          · simp only [h1, if_neg h2]; split <;> rfl
        rw [this]; ring
      rw [Finset.sum_congr rfl (fun s _ => e s), ← Finset.mul_sum, sum_wt hk1 i]
      unfold Ep; ring
    have hW : ENNReal.ofReal (m * Lw k) ≤ G.W (σF k) τ i t := by
      refine le_trans ?_ (hwin t)
      have h1 : ∀ s, ENNReal.ofReal (m * tab i (1/2 - 2 * sc k) 0 (1 - nn k * sc k) 0 s)
          ≤ ∫⁻ y, ∏ j ∈ Finset.univ.erase i,
            ν τ {z | Bf k v a t1 j (s, z) < Bf k v a t1 i (s, (t, y.2))} ∂(ν τ) := by
        intro s
        have hsnd : MeasurePreserving Prod.snd (ν τ) τ := by unfold ν; exact measurePreserving_snd
        set g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal m *
          ENNReal.ofReal (∏ j ∈ Finset.univ.erase i, min (bnd s i * u / bnd s j) 1) with hg
        have hgm : Measurable g := by
          refine measurable_const.mul (Measurable.ennreal_ofReal ?_)
          exact Finset.measurable_fun_prod _ (fun j _ =>
            ((measurable_const.mul measurable_id).div_const _).min measurable_const)
        rw [ENNReal.ofReal_mul hm0.le]
        refine le_trans (mul_le_mul_right (prod_win hk i s) _) ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hg, ← hsnd.lintegral_comp hgm]
        refine lintegral_mono_ae ?_
        filter_upwards [ν_ae_box] with y hy
        have hx : 0 ≤ bnd s i * y.2 := mul_nonneg (bnd_bounds hk s i).1.le hy.2.1.le
        have h2 : ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (t1 * min (bnd s i * y.2 / bnd s j) 1)
            ≤ ∏ j ∈ Finset.univ.erase i,
              ν τ {z | Bf k v a t1 j (s, z) < Bf k v a t1 i (s, (t, y.2))} := by
          refine Finset.prod_le_prod' (fun j _ => ?_)
          rw [hbid s y.2 hy.2]
          exact low_below hk ha ht1 s j hx
        refine le_trans (le_of_eq ?_) h2
        have h0 : ∀ j, 0 ≤ min (bnd s i * y.2 / bnd s j) 1 := fun j =>
          le_min (div_nonneg hx (bnd_bounds hk s j).1.le) zero_le_one
        rw [hg]
        dsimp only
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => mul_nonneg ht1.1.le (h0 j)),
          ← ENNReal.ofReal_mul hm0.le, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.add_sub_cancel]
      refine le_trans (le_of_eq ?_) (lintegral_mono h1)
      have ht0 : ∀ s : Sg k, 0 ≤ tab i (1/2 - 2 * sc k) 0 (1 - nn k * sc k) 0 s := by
        intro s
        have h1 : 0 ≤ 1/2 - 2 * sc k := by linarith
        have h2 : 0 ≤ 1 - nn k * sc k := by
          have : nn k * sc k ≤ nn k * ρc k := mul_le_mul_of_nonneg_left hsρ (by linarith)
          have e : nn k * ρc k = 1 := by unfold ρc; have : nn k ≠ 0 := by positivity
                                         field_simp
          linarith
        unfold tab; split <;> split <;> first | assumption | exact le_rfl
      rw [lint_σF hk (fun s => m * tab i (1/2 - 2 * sc k) 0 (1 - nn k * sc k) 0 s)
        (fun s => mul_nonneg hm0.le (ht0 s))]
      congr 1
      have e : ∑ s : Sg k, wt k s * (m * tab i (1/2 - 2 * sc k) 0 (1 - nn k * sc k) 0 s)
          = m * ∑ s, wt k s * tab i (1/2 - 2 * sc k) 0 (1 - nn k * sc k) 0 s := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by ring)
      rw [e, sum_wt hk1 i]
      unfold Lw
      ring
    rcases le_or_gt d (a * m * cc k) with hdm | hdm
    · obtain ⟨x, H, hdx, hx0, hxc, hH0, hH1, hH, hW'⟩ := hlowdev hdm t
      refine finish t ht (m * H) (m * Lw k) (a * m * Ep k) (mul_nonneg hm0.le hH0)
        (mul_nonneg hm0.le hLw0) (mul_nonneg ham.le hEp0) hW' hW hPay ?_
      have h := (low_ineq hk hw1 hwk hx0 hxc hH hH0 hH1).1
      have h2 := mul_le_mul_of_nonneg_left h ham.le
      rw [hva, hdx]; nlinarith
    · obtain ⟨X, hX0, hX1, hXd, hW'⟩ := hhighdev hdm t
      have hX00 : 0 ≤ X := ht1.1.le.trans hX0
      refine finish t ht (X^k) (m * Lw k) (a * m * Ep k) (pow_nonneg hX00 _)
        (mul_nonneg hm0.le hLw0) (mul_nonneg ham.le hEp0) hW' hW hPay ?_
      have h1 := pow_le_beta hv hk1 ht1I (hXI X hX0 hX1) hX0 (w := v t)
        (fun r hr => hv.mono ht ⟨ht1.1.trans hr.1, hr.2.trans_le hX1⟩ (htlow.trans hr.1).le)
      have hn := nn_ge hk
      have hH : (1:ℝ) ≤ (1 - ηc k) * (2 * (cc k / cc k) + (nn k - 2) * (cc k / cc k)^2) / nn k
          + ηc k * (1 + (nn k - 1) * min (cc k / ρc k) 1) / nn k := by
        have h2 : min (cc k / ρc k) 1 = 1 := by
          refine min_eq_right ?_
          rw [le_div_iff₀ hρ0]; linarith
        rw [h2, div_self hc0.ne']
        refine le_of_eq ?_
        have : nn k ≠ 0 := by positivity
        field_simp; ring
      have h := (low_ineq hk hw1 hwk hc0.le le_rfl hH zero_le_one le_rfl).1
      have h2 := mul_le_mul_of_nonneg_left h ham.le
      have h3 : v t * X^k - d ≤ v t * m - a * m * cc k := by rw [hD0] at hXd; linarith
      rw [hva] at h3 ⊢
      nlinarith
  · -- a high type
    have hm' : m ≤ t^k := pow_le_pow_left₀ ht1.1.le hthigh _
    have hbid : ∀ s u, Bf k v a t1 i (s, (t, u)) = beta v k t - D0 := fun s u =>
      (Bf_high hv hk ht1 ha i s ht hthigh).1
    have hpos : a * m * cc k ≤ beta v k t - D0 :=
      (Bf_high hv hk ht1 ha i (0,0) (u := 0) ht hthigh).2
    have hE0 : 0 ≤ beta v k t - D0 := le_trans (mul_nonneg ham.le hc0.le) hpos
    have hPay : G.Pay (σF k) τ i t = ENNReal.ofReal (beta v k t - D0) := by
      have : ∀ ω, G.b i (upd i t ω) = beta v k t - D0 := by
        intro ω
        have e : (upd i t ω).2 i = (t, (ω.2 i).2) := by simp [upd]
        rw [Play.b, hBu, e, hbid]
      simp only [Play.Pay, this, lintegral_const, measure_univ, mul_one]
    have hW : ENNReal.ofReal (t^k) ≤ G.W (σF k) τ i t := by
      refine le_trans ?_ (hwin t)
      have h1 : ∀ s : Sg k, ENNReal.ofReal (t^k) ≤ ∫⁻ y, ∏ j ∈ Finset.univ.erase i,
          ν τ {z | Bf k v a t1 j (s, z) < Bf k v a t1 i (s, (t, y.2))} ∂(ν τ) := by
        intro s
        have h2 : ENNReal.ofReal (t^k) ≤ ∏ j ∈ Finset.univ.erase i,
            ν τ {z | Bf k v a t1 j (s, z) < beta v k t - D0} := by
          refine le_trans (le_of_eq ?_) (Finset.prod_le_prod' (f := fun _ => ENNReal.ofReal t)
            (fun j _ => high_below hv hk ha ht1 s j ht hthigh))
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
            Nat.add_sub_cancel, ENNReal.ofReal_pow ht.1.le]
        simp only [hbid, lintegral_const, measure_univ, mul_one]
        exact h2
      exact le_trans (by rw [lintegral_const, measure_univ, mul_one]) (lintegral_mono h1)
    have htk : 0 ≤ t^k := pow_nonneg ht.1.le _
    have h1 := beta_le_pow hv hk1 ht1I htI hthigh (w := v t)
      (fun r hr => hv.mono ⟨ht1.1.trans hr.1, hr.2.trans ht.2⟩ ht hr.2.le)
    rcases le_or_gt d (a * m * cc k) with hdm | hdm
    · obtain ⟨x, H, hdx, hx0, hxc, hH0, hH1, hH, hW'⟩ := hlowdev hdm t
      refine finish t ht (m * H) (t^k) (beta v k t - D0) (mul_nonneg hm0.le hH0) htk hE0
        hW' hW hPay ?_
      have h := (low_ineq hk (le_refl 1) (by linarith) hx0 hxc hH hH0 hH1).2
      have hδc : δc k = 1 - cc k := by unfold cc; ring
      have h2 : v t * (H - 1) ≤ a * (H - 1) :=
        mul_le_mul_of_nonpos_right hvt (by linarith)
      have h3 : v t * (H - 1) ≤ a * (x - cc k) :=
        h2.trans (mul_le_mul_of_nonneg_left (by linarith) ha.le)
      have h4 := mul_le_mul_of_nonneg_left h3 hm0.le
      rw [hdx, hD0]; rw [← hm] at h1; nlinarith
    · obtain ⟨X, hX0, hX1, hXd, hW'⟩ := hhighdev hdm t
      have hX00 : 0 ≤ X := ht1.1.le.trans hX0
      refine finish t ht (X^k) (t^k) (beta v k t - D0) (pow_nonneg hX00 _) htk hE0 hW' hW hPay ?_
      have h2 := usual_ineq hv hk1 ht (hXI X hX0 hX1)
      linarith

end Regret

/-- `N = k+1 ≥ 3` bidders, values bounded away from 0 with `v(0+) = a > 0`:
there is a play with even ties and without regret that does not bid `β(type)`. -/
theorem second_play (hk : 2 ≤ k) {v : ℝ → ℝ} (hv : Values v) {a : ℝ} (ha : 0 < a)
    (hlo : ∀ t ∈ Ioo (0:ℝ) 1, a ≤ v t) (hinf : ∀ ε > 0, ∃ t ∈ Ioo (0:ℝ) 1, v t ≤ a + ε) :
    ∃ (σ : Measure (Sg k)) (_ : IsProbabilityMeasure σ) (B : Fin (k+1) → Sg k × (ℝ × ℝ) → ℝ)
      (hBm : ∀ i, Measurable (B i)) (hB0 : ∀ i y, 0 ≤ B i y),
      (mkPlay B hBm hB0).Usual σ τ v ∧
      ∀ i, ¬ ∀ᵐ ω ∂(μ σ τ k), (mkPlay B hBm hB0).b i ω = beta v k (ω.2 i).1 := by
  obtain ⟨hδ0, hδ, hη0, hη, hc, hc1, hρ0, hρ, hκ0, hκ, _⟩ := consts hk
  obtain ⟨t1, ht1, hvt⟩ := hinf (a * κc k) (mul_pos ha hκ0)
  have hvt1 : v t1 ≤ a * (1 + κc k) := by linarith
  haveI := σF_prob hk
  refine ⟨σF k, σF_prob hk, Bf k v a t1, Bfm hv hk ha ht1, Bf0 hk ha ht1,
    second_usual hv hk ha hlo ht1 hvt1, fun i h => ?_⟩
  -- above `t1` the bid is `β(t) - D0` with `D0 > 0`
  have hk1 : 1 ≤ k := by omega
  have hD0 : 0 < beta v k t1 - a * t1^k * cc k := by
    have h1 := pow_le_beta hv hk1 (a := 0) (b := t1) ⟨le_rfl, zero_le_one⟩
      (Ioo_subset_Icc_self ht1) ht1.1.le (w := a)
      (fun r hr => hlo r ⟨hr.1, hr.2.trans ht1.2⟩)
    rw [beta_zero hv, zero_pow (by omega : k ≠ 0), mul_zero, sub_zero, sub_zero] at h1
    have : a * t1^k * cc k < a * t1^k :=
      mul_lt_of_lt_one_right (mul_pos ha (pow_pos ht1.1 _)) hc1
    linarith
  have hty : ∀ᵐ ω ∂(μ (σF k) τ k), (ω.2 i).1 ∈ Ioo (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := σF k) (ν := π τ k)).ae
      (π_ae_coord τ i (ν_ae_fst τ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem))
  have h0 : μ (σF k) τ k {ω | (ω.2 i).1 ∈ Ioi t1} = 0 := by
    refine measure_mono_null (t := {ω | ¬ (((mkPlay (Bf k v a t1) (Bfm hv hk ha ht1)
      (Bf0 hk ha ht1)).b i ω = beta v k (ω.2 i).1) ∧ (ω.2 i).1 ∈ Ioo (0:ℝ) 1)})
      (fun ω hω hcon => ?_) (ae_iff.1 (h.and hty))
    have hlt : t1 < (ω.2 i).1 := hω
    have h2 := (Bf_high hv hk ht1 ha i ω.1 (u := (ω.2 i).2) hcon.2 hlt.le).1
    have h3 : Bf k v a t1 i (ω.1, ω.2 i) = beta v k (ω.2 i).1 := hcon.1
    rw [show (ω.1, ω.2 i) = (ω.1, ((ω.2 i).1, (ω.2 i).2)) from rfl, h2] at h3
    linarith
  have h1 : μ (σF k) τ k {ω | (ω.2 i).1 ∈ Ioi t1} = ENNReal.ofReal (1 - t1) := by
    have hm : MeasurableSet {y : ℝ × ℝ | y.1 ∈ Ioi t1} := measurableSet_Ioi.preimage measurable_fst
    have hmp : MeasurePreserving (fun ω : Sg k × (Fin (k+1) → ℝ × ℝ) => ω.2 i)
        (μ (σF k) τ k) (ν τ) :=
      (measurePreserving_eval (fun _ : Fin (k+1) => ν τ) i).comp
        (measurePreserving_snd (μ := σF k) (ν := π τ k))
    rw [show {ω : Sg k × (Fin (k+1) → ℝ × ℝ) | (ω.2 i).1 ∈ Ioi t1}
      = (fun ω => ω.2 i) ⁻¹' {y : ℝ × ℝ | y.1 ∈ Ioi t1} from rfl,
      hmp.measure_preimage hm.nullMeasurableSet, ν_fst τ measurableSet_Ioi, ← compl_Iic,
      prob_compl_eq_one_sub measurableSet_Iic, τ_Iic2 ht1.1.le ht1.2.le,
      ENNReal.ofReal_sub _ ht1.1.le, ENNReal.ofReal_one]
  rw [h1, ENNReal.ofReal_eq_zero] at h0
  linarith [ht1.2]

/-! ### Uniform values on `[a,b]`: uniqueness holds exactly when `a = 0` -/

/-- Every play without regret (usual condition, any signal and own randomness) bids `β(type)`. -/
def Unique (k : ℕ) (v : ℝ → ℝ) : Prop :=
  ∀ (S R : Type) [MeasurableSpace S] [MeasurableSpace R] (σ : Measure S) (ρ : Measure R)
    [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ] (G : Play k S R), G.Usual σ ρ v →
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1

theorem uniform_unique_iff (hk : 2 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Unique k (fun t => a + (b - a) * t) ↔ a = 0 := by
  have hb : 0 < b - a := sub_pos.2 hab
  have hm : Measurable (fun t : ℝ => a + (b - a) * t) := by fun_prop
  have hpos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < a + (b - a) * t := fun t ht =>
    add_pos_of_nonneg_of_pos ha (mul_pos hb ht.1)
  have hint : IntegrableOn (fun t : ℝ => a + (b - a) * t) (Ioo 0 1) :=
    ((show Continuous (fun t : ℝ => a + (b - a) * t) by fun_prop).integrableOn_Icc
      (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
  constructor
  · intro hU
    by_contra ha0
    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hv : Values (fun t => a + (b - a) * t) :=
      ⟨hm, hpos, fun x _ y _ h => add_le_add_right (mul_le_mul_of_nonneg_left h hb.le) a, hint⟩
    obtain ⟨σ, hσ, B, hBm, hB0, hR, hne⟩ := second_play hk hv ha'
      (fun t ht => le_add_of_nonneg_right (mul_pos hb ht.1).le)
      (fun ε hε => by
        have h0 : 0 < min (ε / (b - a)) (1/2) := lt_min (div_pos hε hb) (by norm_num)
        refine ⟨min (ε / (b - a)) (1/2), ⟨h0, (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
        have h1 := mul_le_mul_of_nonneg_left (min_le_left (ε / (b - a)) (1/2)) hb.le
        rw [mul_div_cancel₀ _ hb.ne'] at h1
        linarith)
    exact hne 0 (hU (Sg k) ℝ σ τ (mkPlay B hBm hB0) hR 0)
  · intro h
    have hv : Admissible (fun t => a + (b - a) * t) := by
      refine ⟨hm, hpos, fun x hx y hy _ => le_of_eq ?_, hint⟩
      have hx0 : x ≠ 0 := hx.1.ne'
      have hy0 : y ≠ 0 := hy.1.ne'
      subst h
      field_simp
      ring
    intro S R _ _ σ ρ _ _ G hR
    exact allpay_unique_usual σ ρ hv (by omega) G hR


/-! ## Two bidders, every atomless law -/

/-- No regret against every bid `d ∈ [0, β(1)]`. -/
def Play.NoRegretUpTo (G : Play k S R) (σ : Measure S) (ρ : Measure R) (v : ℝ → ℝ) : Prop :=
  ∀ i, ∀ᵐ t ∂τ, ∀ d ∈ Icc 0 (beta v k 1),
    ENNReal.ofReal (v t) * G.H σ ρ i d + G.Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal d

/-- The usual condition implies no regret against every bid `d ≥ 0`, simultaneously in `d`. -/
theorem upTo_of_usual {v : ℝ → ℝ} (hv : Values v) (hk : 1 ≤ k) (G : Play k S R)
    (hR : G.Usual σ ρ v) : G.NoRegretUpTo σ ρ v := by
  intro i
  have hq : ∀ q : ℚ, ∀ᵐ t ∂τ, (0:ℝ) ≤ q →
      ENNReal.ofReal (v t) * G.H σ ρ i q + G.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal q := by
    intro q
    by_cases hq0 : (0:ℝ) ≤ q
    swap
    · exact Eventually.of_forall (fun _ h => absurd h hq0)
    have hfull : ∀ ω, ∑ j, (devPlay G i hq0).q j ω = 1 := by
      intro ω
      exact (by simpa [devPlay, mkPlay] using evenTie_sum (Function.update G.B i (fun _ => (q:ℝ))) ω)
    filter_upwards [hR i q hq0 _ (devPlay_dev G i hq0)] with t ht _
    refine le_trans (add_le_add_left (mul_le_mul_right ?_ _) _) ht
    exact dev_wins σ ρ G hq0 (devPlay_dev G i hq0) hfull t
  rw [← ae_all_iff] at hq
  filter_upwards [hq] with t ht d hd
  rcases eq_or_lt_of_le hd.1 with h0 | hd0
  · have := ht 0 (by norm_num)
    rw [← h0]; simpa using this
  obtain ⟨r, hrm, hr0, hrlim⟩ := exists_seq_strictMono_tendsto' hd0
  have hex : ∀ n, ∃ q : ℚ, r n < q ∧ (q:ℝ) < d := fun n => exists_rat_btwn (hr0 n).2
  choose s hs1 hs2 using hex
  have hmono : ∀ a b : ℝ, a ≤ b → G.H σ ρ i a ≤ G.H σ ρ i b := fun a b hab =>
    measure_mono (fun ω h j hj => lt_of_lt_of_le (h j hj) hab)
  have hH : Tendsto (fun n => G.H σ ρ i (r n)) atTop (𝓝 (G.H σ ρ i d)) := by
    have hU : (⋃ n, {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → G.b j ω < r n})
        = {ω | ∀ j, j ≠ i → G.b j ω < d} := by
      ext ω; simp only [mem_iUnion, mem_setOf_eq]
      constructor
      · rintro ⟨n, hn⟩ j hj; exact (hn j hj).trans (hr0 n).2
      · intro hω
        have : ∀ᶠ n in atTop, ∀ j, j ≠ i → G.b j ω < r n := by
          rw [eventually_all]; intro j
          by_cases hj : j = i
          · exact Eventually.of_forall (fun _ h => absurd hj h)
          · exact ((tendsto_order.1 hrlim).1 _ (hω j hj)).mono (fun n h _ => h)
        exact this.exists
    have := tendsto_measure_iUnion_atTop (μ := μ σ ρ k)
      (s := fun n => {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → G.b j ω < r n})
      (fun a b hab ω h j hj => lt_of_lt_of_le (h j hj) (hrm.monotone hab))
    rwa [hU] at this
  have hL : Tendsto (fun n => ENNReal.ofReal (v t) * G.H σ ρ i (r n) + G.Pay σ ρ i t) atTop
      (𝓝 (ENNReal.ofReal (v t) * G.H σ ρ i d + G.Pay σ ρ i t)) :=
    (ENNReal.Tendsto.const_mul hH (Or.inr ENNReal.ofReal_ne_top)).add tendsto_const_nhds
  refine le_of_tendsto' hL (fun n => ?_)
  refine le_trans (add_le_add_left (mul_le_mul_right (hmono _ _ (hs1 n).le) _) _) ?_
  refine (ht (s n) ((hr0 n).1.le.trans (hs1 n).le)).trans ?_
  exact add_le_add_right (ENNReal.ofReal_le_ofReal (hs2 n).le) _

lemma dense_of_ae {P : ℝ → Prop} (h : ∀ᵐ t ∂τ, P t) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : ∃ t ∈ Ioo a b, P t := by
  by_contra hcon
  push Not at hcon
  have h0 : τ (Ioo a b) = 0 := measure_mono_null (fun t ht => hcon t ht) (ae_iff.1 h)
  rw [τ, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo ha hb),
    Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- The envelope argument: if `v(s)(G t - G s) ≤ β t - β s` on a set of full measure, then
`G(t) = t` there. -/
lemma envelope {v : ℝ → ℝ} (hv : Values v) {G : ℝ → ℝ} (E : ℝ → Prop) (hE : ∀ᵐ t ∂τ, E t)
    (hI : ∀ t, E t → t ∈ Ioo (0:ℝ) 1) (hG0 : ∀ t, E t → 0 ≤ G t) (hG1 : ∀ t, E t → G t ≤ 1)
    (hIC : ∀ s t, E s → E t → v s * (G t - G s) ≤ beta v 1 t - beta v 1 s) :
    ∀ t, E t → G t = t := by
  have hkey : ∀ s t, E s → E t → s < t →
      |(G t - t) - (G s - s)| ≤ (t - s) * ((v t - v s) / v s) * 0 := by
    intro s t hs ht hst
    have hvs := hv.pos s (hI s hs)
    have hstep : ∀ a b, E a → E b → a < b →
        |(G b - b) - (G a - a)| ≤ (b - a) * (v b - v a) / v s → True := fun _ _ _ _ _ _ => trivial
    have hloc : ∀ a b, E a → E b → s ≤ a → a < b →
        |(G b - b) - (G a - a)| ≤ (b - a) * (v b - v a) / v s := by
      intro a b ha hb hsa hab
      have haI := hI a ha
      have hbI := hI b hb
      have hva := hv.pos a haI
      have hvb := hv.pos b hbI
      have hsa' : v s ≤ v a := hv.mono (hI s hs) haI hsa
      have hab' : v a ≤ v b := hv.mono haI hbI hab.le
      have haI' := Ioo_subset_Icc_self haI
      have hbI' := Ioo_subset_Icc_self hbI
      have h1 := pow_le_beta hv le_rfl haI' hbI' hab.le (w := v a)
        (fun r hr => hv.mono haI ⟨haI.1.trans hr.1, hr.2.trans hbI.2⟩ hr.1.le)
      have h2 := beta_le_pow hv le_rfl haI' hbI' hab.le (w := v b)
        (fun r hr => hv.mono ⟨haI.1.trans hr.1, hr.2.trans hbI.2⟩ hbI hr.2.le)
      simp only [pow_one] at h1 h2
      have h3 := hIC a b ha hb
      have h4 := hIC b a hb ha
      set D := G b - G a with hD
      set Δ := b - a with hΔ
      have hΔ0 : 0 ≤ Δ := by rw [hΔ]; linarith
      have e : (G b - b) - (G a - a) = D - Δ := by rw [hD, hΔ]; ring
      have u1 : v a * D ≤ v b * Δ := by rw [hΔ]; nlinarith
      have l1 : v a * Δ ≤ v b * D := by
        have : v b * (G a - G b) = -(v b * D) := by rw [hD]; ring
        rw [hΔ]; nlinarith
      have hx : 0 ≤ v b - v a := by linarith
      have hU : D - Δ ≤ Δ * (v b - v a) / v a := by
        rw [le_div_iff₀ hva]; nlinarith
      have hL : -(Δ * (v b - v a) / v a) ≤ D - Δ := by
        have h5 : Δ - D ≤ Δ * (v b - v a) / v b := by
          rw [le_div_iff₀ hvb]; nlinarith
        have h6 : Δ * (v b - v a) / v b ≤ Δ * (v b - v a) / v a :=
          div_le_div_of_nonneg_left (mul_nonneg hΔ0 hx) hva hab'
        linarith
      have h7 : Δ * (v b - v a) / v a ≤ Δ * (v b - v a) / v s :=
        div_le_div_of_nonneg_left (mul_nonneg hΔ0 hx) hvs hsa'
      rw [e, abs_le]
      exact ⟨by linarith, by linarith⟩
    -- refine the interval
    have hvst : v s ≤ v t := hv.mono (hI s hs) (hI t ht) hst.le
    have hbound : ∀ n : ℕ, 2 ≤ n → |(G t - t) - (G s - s)|
        ≤ (2 * (t - s) * (v t - v s) / v s) / n := by
      intro n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      set h : ℝ := (t - s) / n with hh
      have hh0 : 0 < h := div_pos (by linarith) hn0
      have hnh : (n:ℝ) * h = t - s := by rw [hh]; field_simp
      have hex : ∀ m : ℕ, ∃ y : ℝ, m ≤ n → E y ∧ (m = 0 → y = s) ∧ (m = n → y = t) ∧
          s + (m:ℝ) * h - h/4 ≤ y ∧ y ≤ s + (m:ℝ) * h + h/4 := by
        intro m
        by_cases hm : m ≤ n
        swap
        · exact ⟨0, fun h => absurd h hm⟩
        by_cases h0 : m = 0
        · refine ⟨s, fun _ => ⟨hs, fun _ => rfl, fun h => by omega, ?_, ?_⟩⟩ <;>
            (subst h0; push_cast; linarith)
        by_cases h1 : m = n
        · refine ⟨t, fun _ => ⟨ht, fun h => absurd h h0, fun _ => rfl, ?_, ?_⟩⟩ <;>
            (rw [h1]; linarith)
        have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        have hm2 : (m:ℝ) + 1 ≤ n := by exact_mod_cast (by omega : m + 1 ≤ n)
        have h2 : h ≤ (m:ℝ) * h := le_mul_of_one_le_left hh0.le hm1
        have h3 : ((m:ℝ) + 1) * h ≤ (n:ℝ) * h := mul_le_mul_of_nonneg_right hm2 hh0.le
        have hsI := hI s hs
        have htI := hI t ht
        obtain ⟨y, hy, hEy⟩ := dense_of_ae hE (a := s + (m:ℝ) * h - h/4)
          (b := s + (m:ℝ) * h + h/4) (by linarith [hsI.1]) (by linarith)
          (by linarith [htI.2])
        exact ⟨y, fun _ => ⟨hEy, fun h => absurd h h0, fun h => absurd h h1, hy.1.le, hy.2.le⟩⟩
      choose p hp using hex
      have hp0 : p 0 = s := (hp 0 (Nat.zero_le _)).2.1 rfl
      have hpn : p n = t := (hp n le_rfl).2.2.1 rfl
      have hgap : ∀ m, m < n → p m < p (m+1) ∧ p (m+1) - p m ≤ 2 * h ∧ s ≤ p m := by
        intro m hm
        have a := hp m hm.le
        have b := hp (m+1) hm
        have e : ((m+1 : ℕ):ℝ) * h = (m:ℝ) * h + h := by push_cast; ring
        refine ⟨by linarith [a.2.2.2.2, b.2.2.2.1], by linarith [a.2.2.2.1, b.2.2.2.2], ?_⟩
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, hp0]
        have hm1 : (1:ℝ) ≤ m := by exact_mod_cast h0
        have h2 : h ≤ (m:ℝ) * h := le_mul_of_one_le_left hh0.le hm1
        linarith [a.2.2.2.1]
      have hterm : ∀ m ∈ Finset.range n,
          |(G (p (m+1)) - p (m+1)) - (G (p m) - p m)|
            ≤ (2 * h / v s) * (v (p (m+1)) - v (p m)) := by
        intro m hm
        have hm' := Finset.mem_range.1 hm
        obtain ⟨g1, g2, g3⟩ := hgap m hm'
        have a := (hp m hm'.le).1
        have b := (hp (m+1) hm').1
        refine (hloc _ _ a b g3 g1).trans ?_
        have hx : 0 ≤ v (p (m+1)) - v (p m) := sub_nonneg.2 (hv.mono (hI _ a) (hI _ b) g1.le)
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right g2 hx) hvs.le
      have hsum := (Finset.abs_sum_le_sum_abs (fun m => (G (p (m+1)) - p (m+1)) - (G (p m) - p m))
        (Finset.range n)).trans (Finset.sum_le_sum hterm)
      rw [Finset.sum_range_sub (fun m => G (p m) - p m), ← Finset.mul_sum,
        Finset.sum_range_sub (fun m => v (p m)), hp0, hpn] at hsum
      refine hsum.trans (le_of_eq ?_)
      rw [hh]; field_simp
    rw [mul_zero]
    refine ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat
      (2 * (t - s) * (v t - v s) / v s)) ?_
    exact eventually_atTop.2 ⟨2, hbound⟩
  have hconst : ∀ s t, E s → E t → G t - t = G s - s := by
    intro s t hs ht
    rcases lt_trichotomy s t with h | h | h
    · have := hkey s t hs ht h
      rw [mul_zero] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    · rw [h]
    · have := hkey t s ht hs h
      rw [mul_zero] at this
      exact (sub_eq_zero.1 (abs_nonpos_iff.1 this)).symm
  intro t ht
  have htI := hI t ht
  have h1 : G t - t ≤ 0 := by
    by_contra h
    push Not at h
    obtain ⟨s, hs, hEs⟩ := dense_of_ae hE (a := max (1 - (G t - t)) 0) (b := 1)
      (le_max_right _ _) (max_lt (by linarith) one_pos) le_rfl
    have := hconst s t hEs ht
    have := hG1 s hEs
    have := (le_max_left _ _).trans_lt hs.1
    linarith
  have h2 : 0 ≤ G t - t := by
    by_contra h
    push Not at h
    obtain ⟨s, hs, hEs⟩ := dense_of_ae hE (a := 0) (b := min (-(G t - t)) 1)
      le_rfl (lt_min (by linarith) one_pos) (min_le_right _ _)
    have := hconst s t hEs ht
    have := hG0 s hEs
    have := hs.2.trans_le (min_le_left _ _)
    linarith
  linarith

section Two
variable {v : ℝ → ℝ} (hv : Values v) (hs : StrictMonoOn v (Ioo 0 1)) (G : Play 1 S R)
include hv

/-- The other bidder. -/
def oth (i : Fin 2) : Fin 2 := i + 1

omit hv in
lemma oth_ne (i : Fin 2) : oth i ≠ i := by revert i; decide
omit hv in
lemma eq_oth (i j : Fin 2) : j ≠ i ↔ j = oth i := by revert i j; decide

omit hv in
lemma H_two (i : Fin 2) (d : ℝ) : G.H σ ρ i d = μ σ ρ 1 {ω | G.b (oth i) ω < d} := by
  unfold Play.H
  congr 1
  ext ω
  refine ⟨fun h => h _ (oth_ne i), fun h j hj => ?_⟩
  rw [(eq_oth i j).1 hj]; exact h

lemma beta_one (t : ℝ) : beta v 1 t = ∫ r in (0:ℝ)..t, v r := by
  unfold beta; simp

lemma lint_v {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∫⁻ y, (Iic t).indicator (fun y => ENNReal.ofReal (v y)) y ∂τ
      = ENNReal.ofReal (beta v 1 t) := by
  have h := lint_dens hv (le_refl 1) ht
  simpa using h

lemma lint_v_all : ∫⁻ y, ENNReal.ofReal (v y) ∂τ = ENNReal.ofReal (beta v 1 1) := by
  rw [← lint_v hv ⟨zero_le_one, le_rfl⟩]
  refine lintegral_congr_ae ?_
  filter_upwards [τ_ae_mem] with y hy
  rw [indicator_of_mem (show y ∈ Iic (1:ℝ) from hy.2.le)]

include hs in
/-- Two bidders, atomless values: every play without regret bids `β(type)`. -/
theorem two_bidders (hR : G.NoRegretUpTo σ ρ v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ 1), G.b i ω = beta v 1 (ω.2 i).1 := by
  have h0I : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set β1 := beta v 1 1 with hβ1
  have hcm : Measurable (cbeta v 1) := (cbeta_cont hv).measurable
  have hβm : ∀ t, cbeta v 1 t ∈ Icc 0 β1 := fun t => by
    refine ⟨cbeta_nonneg hv le_rfl t, ?_⟩
    exact (beta_strict hv le_rfl).monotoneOn (clamp_mem t) h1I (clamp_mem t).2
  have hvm : Measurable (fun t => ENNReal.ofReal (v t)) := hv.meas.ennreal_ofReal
  have hqm : ∀ i, Measurable (fun ω => ENNReal.ofReal (G.q i ω)) := fun i =>
    (G.hqm i).ennreal_ofReal
  have hbm : ∀ i, Measurable (fun ω => ENNReal.ofReal (G.b i ω)) := fun i =>
    (G.bm i).ennreal_ofReal
  have hWm : ∀ i, Measurable (G.W σ ρ i) := fun i =>
    ((hqm i).comp (upd_meas i)).lintegral_prod_right'
  have hPm : ∀ i, Measurable (G.Pay σ ρ i) := fun i =>
    ((hbm i).comp (upd_meas i)).lintegral_prod_right'
  have hHm : ∀ i, Measurable (fun t => G.H σ ρ i (cbeta v 1 t)) := fun i => by
    have : Monotone (fun d => G.H σ ρ i d) := fun a b hab =>
      measure_mono (fun ω h j hj => lt_of_lt_of_le (h j hj) hab)
    exact this.measurable.comp hcm
  have htm : ∀ i : Fin 2, Measurable (fun ω : S × (Fin 2 → ℝ × R) => (ω.2 i).1) := fun i =>
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have hty : ∀ᵐ ω ∂(μ σ ρ 1), ∀ i, (ω.2 i).1 ∈ Ioo (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := π ρ 1)).ae (π_types ρ)
  -- the other type is below `t` with probability `t`
  have hlt : ∀ (i : Fin 2), ∀ t ∈ Ioo (0:ℝ) 1,
      μ σ ρ 1 {ω | (ω.2 (oth i)).1 < t} = ENNReal.ofReal t := by
    intro i t ht
    have hmp : MeasurePreserving (fun ω : S × (Fin 2 → ℝ × R) => ω.2 (oth i)) (μ σ ρ 1) (ν ρ) :=
      (measurePreserving_eval (fun _ : Fin 2 => ν ρ) (oth i)).comp
        (measurePreserving_snd (μ := σ) (ν := π ρ 1))
    have hm : MeasurableSet {y : ℝ × R | y.1 ∈ Iio t} := measurableSet_Iio.preimage measurable_fst
    rw [show {ω : S × (Fin 2 → ℝ × R) | (ω.2 (oth i)).1 < t}
      = (fun ω => ω.2 (oth i)) ⁻¹' {y : ℝ × R | y.1 ∈ Iio t} from rfl,
      hmp.measure_preimage hm.nullMeasurableSet, ν_fst ρ measurableSet_Iio, τ_Iio ht.1.le ht.2.le]
  have hdist : ∀ᵐ ω ∂(μ σ ρ 1), (ω.2 0).1 ≠ (ω.2 1).1 := by
    have hs : MeasurableSet {ω : S × (Fin 2 → ℝ × R) | (ω.2 0).1 = (ω.2 1).1} :=
      measurableSet_eq_fun (htm 0) (htm 1)
    have h := fubini_type σ ρ (0 : Fin 2)
      ({ω : S × (Fin 2 → ℝ × R) | (ω.2 0).1 = (ω.2 1).1}.indicator 1)
      (measurable_const.indicator hs) (fun _ => 1) measurable_const
    simp only [mul_one, one_mul] at h
    rw [lintegral_indicator_one hs] at h
    have h0 : μ σ ρ 1 {ω | (ω.2 0).1 = (ω.2 1).1} = 0 := by
      rw [h]
      have : ∀ᵐ t ∂τ, ∫⁻ ω, {ω : S × (Fin 2 → ℝ × R) | (ω.2 0).1 = (ω.2 1).1}.indicator 1
          (upd 0 t ω) ∂(μ σ ρ 1) = 0 := by
        refine Eventually.of_forall (fun t => ?_)
        have hmp : MeasurePreserving (fun ω : S × (Fin 2 → ℝ × R) => ω.2 1) (μ σ ρ 1) (ν ρ) :=
          (measurePreserving_eval (fun _ : Fin 2 => ν ρ) 1).comp
            (measurePreserving_snd (μ := σ) (ν := π ρ 1))
        have : ∀ᵐ ω ∂(μ σ ρ 1), (ω.2 1).1 ≠ t :=
          hmp.quasiMeasurePreserving.ae (ν_ae_fst ρ (P := fun a => a ≠ t) (by simp [ae_iff]))
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [this] with ω hω
        refine indicator_of_notMem (fun h => hω ?_) _
        have e0 : ((upd 0 t ω).2 0).1 = t := by simp [upd]
        have e1 : (upd 0 t ω).2 1 = ω.2 1 := by simp [upd]
        have h' : ((upd 0 t ω).2 0).1 = ((upd 0 t ω).2 1).1 := h
        rw [e0, e1] at h'
        exact h'.symm
      rw [lintegral_congr_ae this, lintegral_zero]
    rw [ae_iff]; simpa using h0
  -- the integrals
  set A : Fin 2 → ℝ≥0∞ := fun i => ∫⁻ t, ENNReal.ofReal (v t) * G.H σ ρ i (cbeta v 1 t) ∂τ with hA
  set B : Fin 2 → ℝ≥0∞ := fun i => ∫⁻ t, G.Pay σ ρ i t ∂τ with hB
  set Q : Fin 2 → ℝ≥0∞ := fun i => ∫⁻ t, ENNReal.ofReal (v t) * G.W σ ρ i t ∂τ with hQ
  set C : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (cbeta v 1 t) ∂τ with hC
  set T : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (v t) * ENNReal.ofReal t ∂τ with hT
  have hβt : Measurable (fun t => ENNReal.ofReal (cbeta v 1 t)) := hcm.ennreal_ofReal
  have hB' : ∀ i, B i = ∫⁻ ω, ENNReal.ofReal (G.b i ω) ∂(μ σ ρ 1) := by
    intro i
    have h := fubini_type σ ρ i _ (hbm i) (fun _ => 1) measurable_const
    simp only [mul_one, one_mul] at h
    exact h.symm
  have hQ' : ∀ i, Q i
      = ∫⁻ ω, ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (v (ω.2 i).1) ∂(μ σ ρ 1) := fun i =>
    (fubini_type σ ρ i _ (hqm i) _ hvm).symm
  -- ∫β + ∫ v t = β(1)
  have hCT : C + T = ENNReal.ofReal β1 := by
    have hm : Measurable (fun p : ℝ × ℝ => (Iic p.1).indicator
        (fun y => ENNReal.ofReal (v y)) p.2) := by
      have : (fun p : ℝ × ℝ => (Iic p.1).indicator (fun y => ENNReal.ofReal (v y)) p.2)
          = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => ENNReal.ofReal (v p.2)) := by
        funext p; simp [indicator, Set.mem_Iic]
      rw [this]
      exact (hvm.comp measurable_snd).indicator (measurableSet_le measurable_snd measurable_fst)
    have h1 : C = ∫⁻ y, ENNReal.ofReal (v y) * τ (Ici y) ∂τ := by
      have : C = ∫⁻ t, ∫⁻ y, (Iic t).indicator (fun y => ENNReal.ofReal (v y)) y ∂τ ∂τ := by
        refine lintegral_congr_ae ?_
        filter_upwards [τ_ae_mem] with t ht
        rw [cbeta_eq hv ht, lint_v hv (Ioo_subset_Icc_self ht)]
      rw [this, lintegral_lintegral_swap hm.aemeasurable]
      refine lintegral_congr (fun y => ?_)
      have : (fun t => (Iic t).indicator (fun y => ENNReal.ofReal (v y)) y)
          = (Ici y).indicator (fun _ => ENNReal.ofReal (v y)) := by
        funext t; simp [indicator, Set.mem_Iic, Set.mem_Ici]
      rw [this, lintegral_indicator_const measurableSet_Ici]
    have hm2 : Measurable (fun y => ENNReal.ofReal (v y) * τ (Ici y)) :=
      hvm.mul (show Antitone (fun y => τ (Ici y)) from
        fun a b h => measure_mono (Ici_subset_Ici.2 h)).measurable
    rw [h1, hT, hβ1, ← lint_v_all hv, ← lintegral_add_left hm2]
    refine lintegral_congr_ae ?_
    filter_upwards [τ_ae_mem] with y hy
    have h2 : τ (Ici y) = ENNReal.ofReal (1 - y) := by
      rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, τ_Iio hy.1.le hy.2.le,
        ENNReal.ofReal_sub _ hy.1.le, ENNReal.ofReal_one]
    rw [h2, ← mul_add, ← ENNReal.ofReal_add (by linarith [hy.2]) hy.1.le]
    norm_num
  -- the winner term is at most v(max type)
  set M : S × (Fin 2 → ℝ × R) → ℝ≥0∞ := fun ω =>
    ∑ i : Fin 2, {ω : S × (Fin 2 → ℝ × R) | (ω.2 (oth i)).1 < (ω.2 i).1}.indicator (fun _ => (1:ℝ≥0∞)) ω
      * ENNReal.ofReal (v (ω.2 i).1) with hM
  have hsm : ∀ i : Fin 2,
      MeasurableSet {ω : S × (Fin 2 → ℝ × R) | (ω.2 (oth i)).1 < (ω.2 i).1} := fun i =>
    measurableSet_lt (htm _) (htm i)
  have hMm : ∀ i : Fin 2, Measurable (fun ω : S × (Fin 2 → ℝ × R) =>
      {ω : S × (Fin 2 → ℝ × R) | (ω.2 (oth i)).1 < (ω.2 i).1}.indicator (fun _ => (1:ℝ≥0∞)) ω
        * ENNReal.ofReal (v (ω.2 i).1)) := fun i =>
    (measurable_const.indicator (hsm i)).mul (hvm.comp (htm i))
  have hMint : ∫⁻ ω, M ω ∂(μ σ ρ 1) = T + T := by
    rw [hM, lintegral_finsetSum _ (fun i _ => hMm i), Fin.sum_univ_two]
    have : ∀ i : Fin 2, ∫⁻ ω, {ω : S × (Fin 2 → ℝ × R) | (ω.2 (oth i)).1 < (ω.2 i).1}.indicator (fun _ => (1:ℝ≥0∞)) ω
        * ENNReal.ofReal (v (ω.2 i).1) ∂(μ σ ρ 1) = T := by
      intro i
      rw [fubini_type σ ρ i _ (measurable_const.indicator (hsm i)) _ hvm, hT]
      refine lintegral_congr_ae ?_
      filter_upwards [τ_ae_mem] with t ht
      congr 1
      rw [← hlt i t ht, ← lintegral_indicator_one (measurableSet_lt (htm _) measurable_const)]
      refine lintegral_congr (fun ω => ?_)
      have e0 : ((upd i t ω).2 i).1 = t := by simp [upd]
      have e1 : (upd i t ω).2 (oth i) = ω.2 (oth i) := by
        simp [upd, Function.update_of_ne (oth_ne i)]
      simp only [indicator, mem_setOf_eq, e0, e1]
      rfl
    rw [this 0, this 1]
  have hpt : ∀ᵐ ω ∂(μ σ ρ 1),
      ∑ i, ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (v (ω.2 i).1) ≤ M ω ∧
      (M ω ≤ ∑ i, ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (v (ω.2 i).1) →
        ∀ i, ENNReal.ofReal (G.q i ω) = if (ω.2 (oth i)).1 < (ω.2 i).1 then 1 else 0) := by
    filter_upwards [hty, hdist] with ω hω hne
    -- `a` is the bidder with the higher type
    obtain ⟨a, b, hab, hlt', hsum⟩ : ∃ a b : Fin 2, oth a = b ∧ (ω.2 b).1 < (ω.2 a).1 ∧
        (∀ f : Fin 2 → ℝ≥0∞, ∑ i, f i = f a + f b) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨1, 0, rfl, h, fun f => by rw [Fin.sum_univ_two, add_comm]⟩
      · exact ⟨0, 1, rfl, h, fun f => Fin.sum_univ_two f⟩
    have hba : oth b = a := by
      have : ∀ x : Fin 2, oth (oth x) = x := by decide
      rw [← hab]; exact this a
    have hMv : M ω = ENNReal.ofReal (v (ω.2 a).1) := by
      have h1 : ω ∈ {ω : S × (Fin 2 → ℝ × R) | (ω.2 (oth a)).1 < (ω.2 a).1} := by
        change (ω.2 (oth a)).1 < (ω.2 a).1
        rw [hab]; exact hlt'
      have h2 : ω ∉ {ω : S × (Fin 2 → ℝ × R) | (ω.2 (oth b)).1 < (ω.2 b).1} := by
        change ¬ (ω.2 (oth b)).1 < (ω.2 b).1
        rw [hba]; exact not_lt.2 hlt'.le
      rw [hM]; dsimp only
      rw [hsum (fun i => _), indicator_of_mem h1, indicator_of_notMem h2]
      simp
    have hva := hv.pos _ (hω a)
    have hvb := hv.pos _ (hω b)
    have hvlt : v (ω.2 b).1 < v (ω.2 a).1 := hs (hω b) (hω a) hlt'
    have hqa := G.hq0 a ω
    have hqb := G.hq0 b ω
    have hq1 : G.q a ω + G.q b ω ≤ 1 := by
      have := G.hq1 ω
      have e : ∑ i, G.q i ω = G.q a ω + G.q b ω := by
        have hne' : a ≠ b := fun h => (lt_irrefl _ (h ▸ hlt'))
        rw [← Finset.sum_pair (f := fun i => G.q i ω) hne']
        refine (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)).symm
        exfalso
        refine hx ?_
        rw [Finset.mem_insert, Finset.mem_singleton]
        have : ∀ a x : Fin 2, x = a ∨ x = oth a := by decide
        rw [← hab]; exact this a x
      linarith
    have hS : ∑ i, ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (v (ω.2 i).1)
        = ENNReal.ofReal (G.q a ω * v (ω.2 a).1 + G.q b ω * v (ω.2 b).1) := by
      rw [hsum (fun i => _), ← ENNReal.ofReal_mul hqa, ← ENNReal.ofReal_mul hqb,
        ← ENNReal.ofReal_add (mul_nonneg hqa hva.le) (mul_nonneg hqb hvb.le)]
    have key : G.q a ω * v (ω.2 a).1 + G.q b ω * v (ω.2 b).1
        ≤ v (ω.2 a).1 - G.q b ω * (v (ω.2 a).1 - v (ω.2 b).1) := by
      have := mul_le_mul_of_nonneg_right hq1 hva.le
      nlinarith
    have hnn : 0 ≤ G.q b ω * (v (ω.2 a).1 - v (ω.2 b).1) := mul_nonneg hqb (by linarith)
    rw [hS, hMv]
    refine ⟨ENNReal.ofReal_le_ofReal (by linarith), fun h => ?_⟩
    rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hqa hva.le)
      (mul_nonneg hqb hvb.le))] at h
    have hb0 : G.q b ω = 0 := by
      have : G.q b ω * (v (ω.2 a).1 - v (ω.2 b).1) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    have ha1 : G.q a ω = 1 := by
      rw [hb0, zero_mul, add_zero] at h
      have : 1 * v (ω.2 a).1 ≤ G.q a ω * v (ω.2 a).1 := by rwa [one_mul]
      have := le_of_mul_le_mul_right this hva
      linarith
    intro i
    have : ∀ a x : Fin 2, x = a ∨ x = oth a := by decide
    rcases this a i with h | h
    · rw [h, ha1, ENNReal.ofReal_one, if_pos]
      rw [hab]; exact hlt'
    · rw [h, hab, hb0, ENNReal.ofReal_zero, if_neg]
      rw [hba]; exact not_lt.2 hlt'.le
  have hQsum : Q 0 + Q 1 = ∫⁻ ω, ∑ i, ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (v (ω.2 i).1)
      ∂(μ σ ρ 1) := by
    have hm : ∀ i : Fin 2, Measurable (fun ω : S × (Fin 2 → ℝ × R) =>
        ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (v (ω.2 i).1)) := fun i =>
      (hqm i).mul (hvm.comp (htm i))
    rw [lintegral_finsetSum _ (fun i _ => hm i), Fin.sum_univ_two, hQ', hQ']
  have hQle : Q 0 + Q 1 ≤ T + T := by
    rw [hQsum, ← hMint]
    exact lintegral_mono_ae (hpt.mono (fun ω h => h.1))
  -- the deviations to β(t)
  have hA1 : ∀ i, ENNReal.ofReal β1 ≤ A i + B (oth i) := by
    intro i
    have hm : Measurable (fun p : ℝ × (S × (Fin 2 → ℝ × R)) =>
        {p : ℝ × (S × (Fin 2 → ℝ × R)) | G.b (oth i) p.2 < cbeta v 1 p.1}.indicator
          (fun p => ENNReal.ofReal (v p.1)) p) :=
      (hvm.comp measurable_fst).indicator
        (measurableSet_lt ((G.bm _).comp measurable_snd) (hcm.comp measurable_fst))
    have h1 : A i = ∫⁻ ω, ∫⁻ t, {t | G.b (oth i) ω < cbeta v 1 t}.indicator
        (fun t => ENNReal.ofReal (v t)) t ∂τ ∂(μ σ ρ 1) := by
      refine Eq.trans ?_ (lintegral_lintegral_swap (μ := τ) (ν := μ σ ρ 1)
        (f := fun t ω => {p : ℝ × (S × (Fin 2 → ℝ × R)) | G.b (oth i) p.2 < cbeta v 1 p.1}.indicator
          (fun p => ENNReal.ofReal (v p.1)) (t, ω)) hm.aemeasurable)
      refine lintegral_congr (fun t => ?_)
      have hs' : MeasurableSet {ω : S × (Fin 2 → ℝ × R) | G.b (oth i) ω < cbeta v 1 t} :=
        measurableSet_lt (G.bm _) measurable_const
      rw [H_two σ ρ G, ← lintegral_indicator_const hs']
      rfl
    have hmi : Measurable (fun ω => ∫⁻ t, {t | G.b (oth i) ω < cbeta v 1 t}.indicator
        (fun t => ENNReal.ofReal (v t)) t ∂τ) := by
      have : Measurable (fun p : (S × (Fin 2 → ℝ × R)) × ℝ =>
          {p : (S × (Fin 2 → ℝ × R)) × ℝ | G.b (oth i) p.1 < cbeta v 1 p.2}.indicator
            (fun p => ENNReal.ofReal (v p.2)) p) :=
        (hvm.comp measurable_snd).indicator
          (measurableSet_lt ((G.bm _).comp measurable_fst) (hcm.comp measurable_snd))
      exact this.lintegral_prod_right'
    rw [h1, hB', ← lintegral_add_left hmi]
    have : ∀ ω, ENNReal.ofReal β1 ≤ (∫⁻ t, {t | G.b (oth i) ω < cbeta v 1 t}.indicator
        (fun t => ENNReal.ofReal (v t)) t ∂τ) + ENNReal.ofReal (G.b (oth i) ω) := by
      intro ω
      set b := G.b (oth i) ω with hb
      have hsb : MeasurableSet {y : ℝ | cbeta v 1 y ≤ b} := measurableSet_le hcm measurable_const
      have hlay : ∫⁻ y, {y | cbeta v 1 y ≤ b}.indicator (fun y => ENNReal.ofReal (v y)) y ∂τ
          ≤ ENNReal.ofReal b := by
        have h := layer_le hv (le_refl 1) (b := b) (G.hB0 _ _)
        simpa using h
      rw [hβ1, ← lint_v_all hv, ← lintegral_add_compl _ hsb.compl, compl_compl]
      refine add_le_add ?_ ?_
      · rw [← lintegral_indicator hsb.compl]
        refine lintegral_mono (fun y => le_of_eq ?_)
        simp only [indicator, mem_compl_iff, mem_setOf_eq, not_le]
      · rw [← lintegral_indicator hsb]; exact hlay
    refine le_trans ?_ (lintegral_mono this)
    rw [lintegral_const, measure_univ, mul_one]
  set lhs : Fin 2 → ℝ → ℝ≥0∞ := fun i t =>
    ENNReal.ofReal (v t) * G.H σ ρ i (cbeta v 1 t) + G.Pay σ ρ i t with hlhs
  set rhs : Fin 2 → ℝ → ℝ≥0∞ := fun i t =>
    ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal (cbeta v 1 t) with hrhs
  have hdev : ∀ i, ∀ᵐ t ∂τ, lhs i t ≤ rhs i t := by
    intro i
    filter_upwards [hR i, τ_ae_mem] with t ht htI
    have htI' := Ioo_subset_Icc_self htI
    have h := ht (beta v 1 t) ⟨beta_nonneg hv le_rfl htI',
      (beta_strict hv le_rfl).monotoneOn htI' h1I htI'.2⟩
    simp only [hlhs, hrhs, cbeta_eq hv htI]
    exact h
  have hlm : ∀ i, Measurable (lhs i) := fun i => (hvm.mul (hHm i)).add (hPm i)
  have hrm : ∀ i, Measurable (rhs i) := fun i => (hvm.mul (hWm i)).add hβt
  have hIl : ∀ i, ∫⁻ t, lhs i t ∂τ = A i + B i := fun i =>
    lintegral_add_left (hvm.mul (hHm i)) _
  have hIr : ∀ i, ∫⁻ t, rhs i t ∂τ = Q i + C := fun i =>
    lintegral_add_left (hvm.mul (hWm i)) _
  have hCfin : C ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCT ▸ le_self_add)
  have hTfin : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCT ▸ le_add_self)
  have hQfin : ∀ i, Q i ≠ ⊤ := by
    intro i
    have h : Q i ≤ Q 0 + Q 1 := by
      fin_cases i
      · exact le_self_add
      · exact le_add_self
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hTfin, hTfin⟩) (h.trans hQle)
  have hchain : (Q 0 + C) + (Q 1 + C) ≤ (A 0 + B 0) + (A 1 + B 1) := by
    have h0 := hA1 0
    have h1 := hA1 1
    rw [show oth 0 = 1 from rfl] at h0
    rw [show oth 1 = 0 from rfl] at h1
    calc (Q 0 + C) + (Q 1 + C) = (Q 0 + Q 1) + (C + C) := by ring
      _ ≤ (T + T) + (C + C) := by gcongr
      _ = ENNReal.ofReal β1 + ENNReal.ofReal β1 := by rw [← hCT]; ring
      _ ≤ (A 0 + B 1) + (A 1 + B 0) := add_le_add h0 h1
      _ = (A 0 + B 0) + (A 1 + B 1) := by ring
  -- (c): the winner term is maximal
  have hQeq : T + T ≤ Q 0 + Q 1 := by
    have h1 : (A 0 + B 0) + (A 1 + B 1) ≤ (Q 0 + C) + (Q 1 + C) := by
      rw [← hIl, ← hIl, ← hIr, ← hIr]
      exact add_le_add (lintegral_mono_ae (hdev 0)) (lintegral_mono_ae (hdev 1))
    have h2 : (T + T) + (C + C) ≤ (Q 0 + Q 1) + (C + C) := by
      calc (T + T) + (C + C) = ENNReal.ofReal β1 + ENNReal.ofReal β1 := by rw [← hCT]; ring
        _ ≤ (A 0 + B 1) + (A 1 + B 0) := add_le_add (hA1 0) (hA1 1)
        _ = (A 0 + B 0) + (A 1 + B 1) := by ring
        _ ≤ (Q 0 + C) + (Q 1 + C) := h1
        _ = (Q 0 + Q 1) + (C + C) := by ring
    exact (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2 ⟨hCfin, hCfin⟩)).1 h2
  have hq : ∀ᵐ ω ∂(μ σ ρ 1), ∀ i,
      ENNReal.ofReal (G.q i ω) = if (ω.2 (oth i)).1 < (ω.2 i).1 then 1 else 0 := by
    have hsm2 : Measurable (fun ω : S × (Fin 2 → ℝ × R) =>
        ∑ i, ENNReal.ofReal (G.q i ω) * ENNReal.ofReal (v (ω.2 i).1)) :=
      Finset.measurable_fun_sum _ (fun i _ => (hqm i).mul (hvm.comp (htm i)))
    have hMm' : Measurable M := Finset.measurable_fun_sum _ (fun i _ => hMm i)
    have h := ae_eq_of_ae_le_of_lintegral_le (hpt.mono (fun ω h => h.1))
      (by rw [← hQsum]; exact ENNReal.add_ne_top.2 ⟨hQfin 0, hQfin 1⟩) hMm'.aemeasurable
      (by rw [← hQsum, hMint]; exact hQeq)
    filter_upwards [h, hpt] with ω h1 h2
    exact h2.2 h1.ge
  have hW : ∀ i, ∀ᵐ t ∂τ, G.W σ ρ i t = ENNReal.ofReal t := by
    intro i
    set N : Set (S × (Fin 2 → ℝ × R)) := {ω |
      ENNReal.ofReal (G.q i ω) ≠ if (ω.2 (oth i)).1 < (ω.2 i).1 then 1 else 0} with hN
    have hNm : MeasurableSet N :=
      (measurableSet_eq_fun (hqm i) (Measurable.ite (hsm i) measurable_const
        measurable_const)).compl
    have h0 : μ σ ρ 1 N = 0 := by
      refine measure_mono_null (t := {ω | ¬ ∀ i, ENNReal.ofReal (G.q i ω)
        = if (ω.2 (oth i)).1 < (ω.2 i).1 then 1 else 0}) (fun ω hω h => hω (h i)) (ae_iff.1 hq)
    have h := fubini_type σ ρ i (N.indicator (fun _ => (1:ℝ≥0∞))) (measurable_const.indicator hNm)
      (fun _ => 1) measurable_const
    simp only [mul_one, one_mul] at h
    rw [lintegral_indicator_const hNm, one_mul, h0] at h
    have hm : Measurable (fun t => ∫⁻ ω, N.indicator (fun _ => (1:ℝ≥0∞)) (upd i t ω) ∂(μ σ ρ 1)) :=
      (((measurable_const (a := (1:ℝ≥0∞))).indicator hNm).comp
        (upd_meas i)).lintegral_prod_right'
    filter_upwards [(lintegral_eq_zero_iff hm).1 h.symm, τ_ae_mem] with t ht htI
    have hm2 : Measurable (fun ω => N.indicator (fun _ => (1:ℝ≥0∞)) (upd i t ω)) :=
      ((measurable_const (a := (1:ℝ≥0∞))).indicator hNm).comp
        ((upd_meas i).comp (measurable_prodMk_left (x := t)))
    have h1 := (lintegral_eq_zero_iff hm2).1 ht
    rw [← hlt i t htI, ← lintegral_indicator_one (measurableSet_lt (htm _) measurable_const),
      Play.W]
    refine lintegral_congr_ae ?_
    filter_upwards [h1] with ω hω
    have hn : upd i t ω ∉ N := fun h => by
      rw [indicator_of_mem h] at hω; exact one_ne_zero hω
    have e := not_not.1 hn
    have e0 : ((upd i t ω).2 i).1 = t := by simp [upd]
    have e1 : (upd i t ω).2 (oth i) = ω.2 (oth i) := by
      simp [upd, Function.update_of_ne (oth_ne i)]
    rw [e, e0, e1]
    simp only [indicator, mem_setOf_eq]
    rfl
  -- (a): each deviation inequality is an equality
  have heq : ∀ᵐ t ∂τ, ∀ i, lhs i t = rhs i t := by
    have hle : (fun t => lhs 0 t + lhs 1 t) ≤ᵐ[τ] fun t => rhs 0 t + rhs 1 t := by
      filter_upwards [hdev 0, hdev 1] with t h0 h1
      exact add_le_add h0 h1
    have hfin : ∫⁻ t, lhs 0 t + lhs 1 t ∂τ ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
      rw [lintegral_add_left (hrm 0), hIr, hIr]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hQfin 0, hCfin⟩,
        ENNReal.add_ne_top.2 ⟨hQfin 1, hCfin⟩⟩
    have h := ae_eq_of_ae_le_of_lintegral_le hle hfin ((hrm 0).add (hrm 1)).aemeasurable (by
      rw [lintegral_add_left (hrm 0), lintegral_add_left (hlm 0), hIr, hIr, hIl, hIl]
      exact hchain)
    filter_upwards [h, hdev 0, hdev 1] with t ht h0 h1 i
    have hfin' : rhs 0 t ≠ ⊤ ∧ rhs 1 t ≠ ⊤ := by
      have hw : ∀ i, G.W σ ρ i t ≠ ⊤ := by
        intro i
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        refine (lintegral_mono (g := fun _ => 1) (fun ω => ?_)).trans (by simp)
        refine ENNReal.ofReal_le_one.2 ?_
        exact (Finset.single_le_sum (fun j _ => G.hq0 j _) (Finset.mem_univ i)).trans (G.hq1 _)
      exact ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hw 0),
        ENNReal.ofReal_ne_top⟩, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (hw 1), ENNReal.ofReal_ne_top⟩⟩
    have hsum : ∑ i, lhs i t = ∑ i, rhs i t := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]; exact ht
    have hle' : ∀ i ∈ Finset.univ, lhs i t ≤ rhs i t := fun i _ => by
      fin_cases i
      · exact h0
      · exact h1
    have hl0 : lhs 0 t ≠ ⊤ := ne_top_of_le_ne_top hfin'.1 h0
    have hl1 : lhs 1 t ≠ ⊤ := ne_top_of_le_ne_top hfin'.2 h1
    fin_cases i
    · refine le_antisymm h0 ((ENNReal.add_le_add_iff_right hl1).1 ?_)
      change rhs 0 t + lhs 1 t ≤ lhs 0 t + lhs 1 t
      rw [ht]; exact add_le_add_right h1 _
    · refine le_antisymm h1 ((ENNReal.add_le_add_iff_left hl0).1 ?_)
      change lhs 0 t + rhs 1 t ≤ lhs 0 t + lhs 1 t
      rw [ht]; exact add_le_add_left h0 _
  -- the envelope argument: bidder `i` wins at `β(t)` with probability `t`
  have hmain : ∀ i, ∀ᵐ t ∂τ, G.H σ ρ i (cbeta v 1 t) = ENNReal.ofReal t ∧
      G.Pay σ ρ i t = ENNReal.ofReal (beta v 1 t) := by
    intro i
    set Gf : ℝ → ℝ := fun t => (G.H σ ρ i (cbeta v 1 t)).toReal with hGf
    have hHfin : ∀ d, G.H σ ρ i d ≠ ⊤ := fun d => measure_ne_top _ _
    set E : ℝ → Prop := fun t => t ∈ Ioo (0:ℝ) 1 ∧ G.Pay σ ρ i t ≠ ⊤ ∧
      (∀ d ∈ Icc 0 β1, v t * (G.H σ ρ i d).toReal + (G.Pay σ ρ i t).toReal ≤ v t * t + d) ∧
      v t * Gf t + (G.Pay σ ρ i t).toReal = v t * t + beta v 1 t with hE
    have hEae : ∀ᵐ t ∂τ, E t := by
      filter_upwards [hR i, hW i, heq, τ_ae_mem] with t ht hw he htI
      have htI' := Ioo_subset_Icc_self htI
      have hvt := (hv.pos t htI).le
      have hb0 := beta_nonneg hv (le_refl 1) htI'
      have hPfin : G.Pay σ ρ i t ≠ ⊤ := by
        have h := ht 0 ⟨le_rfl, beta_nonneg hv le_rfl h1I⟩
        rw [hw] at h
        exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ENNReal.ofReal_ne_top⟩) (le_add_self.trans h)
      refine ⟨htI, hPfin, fun d hd => ?_, ?_⟩
      · have h := ht d hd
        rw [hw] at h
        have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ENNReal.ofReal_ne_top⟩) h
        rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hHfin _)) hPfin,
          ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hvt, ENNReal.toReal_ofReal htI.1.le,
          ENNReal.toReal_ofReal hd.1] at h'
      · have h := congrArg ENNReal.toReal (he i)
        simp only [hlhs, hrhs, hw, cbeta_eq hv htI] at h
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hHfin _)) hPfin,
          ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hvt, ENNReal.toReal_ofReal htI.1.le,
          ENNReal.toReal_ofReal hb0] at h
        simp only [hGf, cbeta_eq hv htI]; exact h
    have henv := envelope hv E hEae (fun t h => h.1) (G := Gf)
      (fun t _ => ENNReal.toReal_nonneg)
      (fun t _ => ENNReal.toReal_le_of_le_ofReal zero_le_one (by
        rw [ENNReal.ofReal_one]; exact prob_le_one))
      (fun s t hs' ht' => by
        have htI' := Ioo_subset_Icc_self ht'.1
        have h := hs'.2.2.1 (beta v 1 t) ⟨beta_nonneg hv le_rfl htI',
          (beta_strict hv le_rfl).monotoneOn htI' h1I htI'.2⟩
        have e : (G.H σ ρ i (beta v 1 t)).toReal = Gf t := by
          simp only [hGf, cbeta_eq hv ht'.1]
        rw [e] at h
        have h2 := hs'.2.2.2
        linarith)
    filter_upwards [hEae] with t ht
    have h1 := henv t ht
    refine ⟨?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal (hHfin (cbeta v 1 t))]
      exact congrArg ENNReal.ofReal h1
    · have h2 := ht.2.2.2
      rw [h1] at h2
      rw [← ENNReal.ofReal_toReal ht.2.1]
      congr 1; linarith
  -- hence the law of the other bid is that of `β(U)`, and `b = β(t)`
  intro j
  obtain ⟨i, rfl⟩ : ∃ i, j = oth i := by
    have : ∀ j : Fin 2, ∃ i, j = oth i := by decide
    exact this j
  have hbo : Measurable (G.b (oth i)) := G.bm _
  set F : ℝ → ℝ≥0∞ := fun x => μ σ ρ 1 {ω | G.b (oth i) ω < x} with hF
  have hFmono : Monotone F := fun a b h => measure_mono (fun ω (h' : G.b (oth i) ω < a) =>
    lt_of_lt_of_le h' h)
  have hFy : ∀ᵐ y ∂τ, F (cbeta v 1 y) = ENNReal.ofReal y := by
    filter_upwards [hmain i] with y hy
    rw [hF]; dsimp only
    rw [← H_two σ ρ G]; exact hy.1
  have hlaw : (μ σ ρ 1).map (G.b (oth i)) = τ.map (cbeta v 1) := by
    haveI : IsProbabilityMeasure ((μ σ ρ 1).map (G.b (oth i))) :=
      ⟨by rw [Measure.map_apply hbo MeasurableSet.univ, preimage_univ, measure_univ]⟩
    haveI : IsProbabilityMeasure (τ.map (cbeta v 1)) :=
      ⟨by rw [Measure.map_apply hcm MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hIio : ∀ x, (μ σ ρ 1).map (G.b (oth i)) (Iio x) = τ.map (cbeta v 1) (Iio x) := by
      intro x
      rw [Measure.map_apply hbo measurableSet_Iio, Measure.map_apply hcm measurableSet_Iio]
      change F x = τ (cbeta v 1 ⁻¹' Iio x)
      set c := τ (cbeta v 1 ⁻¹' Iio x) with hc
      have hcfin : c ≠ ⊤ := measure_ne_top _ _
      have hc1 : c.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
        rw [ENNReal.ofReal_one]; exact prob_le_one)
      have hdown : ∀ y z : ℝ, y ≤ z → cbeta v 1 z < x → cbeta v 1 y < x := fun y z h h' =>
        lt_of_le_of_lt (cbeta_mono hv le_rfl h) h'
      refine le_antisymm ?_ ?_
      · rcases eq_or_lt_of_le hc1 with h | h
        · have : c = 1 := by rw [← ENNReal.ofReal_toReal hcfin, h, ENNReal.ofReal_one]
          rw [this]; exact prob_le_one
        rw [← ENNReal.ofReal_toReal hcfin]
        refine le_of_forall_gt_imp_ge_of_dense (fun w hw => ?_)
        by_cases hw1 : 1 ≤ w
        · exact prob_le_one.trans hw1
        have hwfin : w ≠ ⊤ := ne_top_of_lt (not_le.1 hw1)
        have hcw : c.toReal < w.toReal := by
          have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hwfin).2 hw
          rwa [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at this
        have hw1' : w.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
          rw [ENNReal.ofReal_one]; exact (not_le.1 hw1).le)
        obtain ⟨y, hy, hFy'⟩ := dense_of_ae hFy (a := c.toReal) (b := w.toReal)
          ENNReal.toReal_nonneg hcw hw1'
        have hyx : x ≤ cbeta v 1 y := by
          by_contra hcon
          push Not at hcon
          have h1 : ENNReal.ofReal y ≤ c := by
            rw [← τ_Iic2 (ENNReal.toReal_nonneg.trans hy.1.le) (hy.2.le.trans hw1')]
            exact measure_mono (fun z (hz : z ≤ y) => hdown z y hz hcon)
          have := ENNReal.toReal_mono hcfin h1
          rw [ENNReal.toReal_ofReal (ENNReal.toReal_nonneg.trans hy.1.le)] at this
          linarith [hy.1]
        refine (hFmono hyx).trans ?_
        rw [hFy', ← ENNReal.ofReal_toReal hwfin]
        exact ENNReal.ofReal_le_ofReal hy.2.le
      · rw [← ENNReal.ofReal_toReal hcfin]
        refine le_of_forall_lt_imp_le_of_dense (fun w hw => ?_)
        have hwfin : w ≠ ⊤ := ne_top_of_lt hw
        have hwc : w.toReal < c.toReal := by
          have := (ENNReal.toReal_lt_toReal hwfin ENNReal.ofReal_ne_top).2 hw
          rwa [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at this
        obtain ⟨y, hy, hFy'⟩ := dense_of_ae hFy (a := w.toReal) (b := c.toReal)
          ENNReal.toReal_nonneg hwc hc1
        have hy0 : 0 ≤ y := ENNReal.toReal_nonneg.trans hy.1.le
        have hyx : cbeta v 1 y < x := by
          by_contra hcon
          push Not at hcon
          have h1 : c ≤ ENNReal.ofReal y := by
            rw [← τ_Iic2 hy0 (hy.2.le.trans hc1)]
            refine measure_mono (fun z (hz : cbeta v 1 z < x) => ?_)
            change z ≤ y
            by_contra h
            exact absurd (hdown y z (not_le.1 h).le hz) (not_lt.2 hcon)
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          rw [ENNReal.toReal_ofReal hy0] at this
          linarith [hy.2]
        refine le_trans ?_ (hFmono hyx.le)
        rw [hFy', ← ENNReal.ofReal_toReal hwfin]
        exact ENNReal.ofReal_le_ofReal hy.1.le
    refine Measure.ext_of_Ico _ _ (fun a b hab => ?_)
    rw [← Iio_sdiff_Iio, measure_sdiff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
      (measure_ne_top _ _), measure_sdiff (Iio_subset_Iio hab.le)
      measurableSet_Iio.nullMeasurableSet (measure_ne_top _ _), hIio, hIio]
  set f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (cbeta v 1 t) with hf
  set S2 : ℝ≥0∞ := ∫⁻ t, f t * f t ∂τ with hS2
  have hS2fin : S2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (a := ENNReal.ofReal β1) (b := ENNReal.ofReal β1)) ?_
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal β1 * ENNReal.ofReal β1) (fun t => ?_)).trans
      (by rw [lintegral_const, measure_univ, mul_one])
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hβm t).2) (ENNReal.ofReal_le_ofReal (hβm t).2)
  have hfb : Measurable (fun ω => ENNReal.ofReal (G.b (oth i) ω)) := hbm _
  have hfc : Measurable (fun ω : S × (Fin 2 → ℝ × R) => f (ω.2 (oth i)).1) := hβt.comp (htm _)
  have hbb : ∫⁻ ω, ENNReal.ofReal (G.b (oth i) ω) * ENNReal.ofReal (G.b (oth i) ω) ∂(μ σ ρ 1)
      = S2 := by
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal x * ENNReal.ofReal x) :=
      ENNReal.measurable_ofReal.mul ENNReal.measurable_ofReal
    rw [← lintegral_map hm hbo, hlaw, lintegral_map hm hcm]
  have hcc : ∫⁻ ω, f (ω.2 (oth i)).1 * f (ω.2 (oth i)).1 ∂(μ σ ρ 1) = S2 := by
    have h := fubini_type σ ρ (oth i) (fun _ => 1) measurable_const (fun t => f t * f t)
      (hβt.mul hβt)
    simpa using h
  have hbc : ∫⁻ ω, ENNReal.ofReal (G.b (oth i) ω) * f (ω.2 (oth i)).1 ∂(μ σ ρ 1) = S2 := by
    rw [fubini_type σ ρ (oth i) _ hfb f hβt, hS2]
    refine lintegral_congr_ae ?_
    filter_upwards [hmain (oth i), τ_ae_mem] with t ht htI
    change f t * G.Pay σ ρ (oth i) t = f t * f t
    rw [ht.2, hf]; dsimp only; rw [cbeta_eq hv htI]
  have hsq : ∫⁻ ω, ENNReal.ofReal ((G.b (oth i) ω - cbeta v 1 (ω.2 (oth i)).1)^2) ∂(μ σ ρ 1)
      = 0 := by
    have hpt' : ∀ ω, ENNReal.ofReal ((G.b (oth i) ω - cbeta v 1 (ω.2 (oth i)).1)^2)
          + (ENNReal.ofReal (G.b (oth i) ω) * f (ω.2 (oth i)).1
            + ENNReal.ofReal (G.b (oth i) ω) * f (ω.2 (oth i)).1)
        = ENNReal.ofReal (G.b (oth i) ω) * ENNReal.ofReal (G.b (oth i) ω)
          + f (ω.2 (oth i)).1 * f (ω.2 (oth i)).1 := by
      intro ω
      have h1 : 0 ≤ G.b (oth i) ω := G.hB0 _ _
      have h2 := (hβm (ω.2 (oth i)).1).1
      simp only [hf]
      rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2,
        ← ENNReal.ofReal_add (mul_nonneg h1 h2) (mul_nonneg h1 h2),
        ← ENNReal.ofReal_add (sq_nonneg _) (add_nonneg (mul_nonneg h1 h2) (mul_nonneg h1 h2)),
        ← ENNReal.ofReal_add (mul_nonneg h1 h1) (mul_nonneg h2 h2)]
      congr 1; ring
    have h := lintegral_congr (μ := μ σ ρ 1) hpt'
    have m1 : Measurable (fun ω => ENNReal.ofReal (G.b (oth i) ω) * f (ω.2 (oth i)).1) :=
      hfb.mul hfc
    have m2 : Measurable (fun ω => ENNReal.ofReal (G.b (oth i) ω) * f (ω.2 (oth i)).1
        + ENNReal.ofReal (G.b (oth i) ω) * f (ω.2 (oth i)).1) := m1.add m1
    have m3 : Measurable (fun ω =>
        ENNReal.ofReal (G.b (oth i) ω) * ENNReal.ofReal (G.b (oth i) ω)) := hfb.mul hfb
    rw [lintegral_add_right _ m2, lintegral_add_left m1, hbc, lintegral_add_left m3, hbb, hcc] at h
    refine nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_right
      (ENNReal.add_ne_top.2 ⟨hS2fin, hS2fin⟩)).1 ?_)
    rw [zero_add]; exact h.le
  have hm : Measurable (fun ω =>
      ENNReal.ofReal ((G.b (oth i) ω - cbeta v 1 (ω.2 (oth i)).1)^2)) :=
    ((hbo.sub (hcm.comp (htm _))).pow_const 2).ennreal_ofReal
  filter_upwards [(lintegral_eq_zero_iff hm).1 hsq, hty] with ω hω ht
  have h1 : (G.b (oth i) ω - cbeta v 1 (ω.2 (oth i)).1)^2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
  have h2 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  rw [← cbeta_eq hv (ht _)]
  linarith

end Two

/-! ## With two bidders an atom breaks uniqueness -/

section Atom
variable {v : ℝ → ℝ} (hv : Values v) (a p V : ℝ)

/-- Types in the atom `(a, a+p)` all bid the common signal `β(a) + V p s`; the others bid `β(t)`. -/
noncomputable def Ba (v : ℝ → ℝ) (a p V : ℝ) (j : Fin 2) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  if z.2.1 ∈ Ioo a (a+p) then beta v 1 a + V * p * max 0 (min z.1 1) else cbeta v 1 z.2.1

include hv in
lemma Bam (j : Fin 2) : Measurable (Ba v a p V j) := by
  have h2 : Measurable (fun z : ℝ × (ℝ × ℝ) => z.2.1) := measurable_fst.comp measurable_snd
  refine Measurable.ite (h2 measurableSet_Ioo) ?_ ((cbeta_cont hv).measurable.comp h2)
  fun_prop

include hv in
lemma Ba0 (ha : 0 ≤ a) (ha1 : a ≤ 1) (hp : 0 ≤ p) (hV : 0 ≤ V) (j : Fin 2) (z : ℝ × (ℝ × ℝ)) :
    0 ≤ Ba v a p V j z := by
  unfold Ba; split
  · have := beta_nonneg hv (le_refl 1) (show a ∈ Icc (0:ℝ) 1 from ⟨ha, ha1⟩)
    have : (0:ℝ) ≤ max 0 (min z.1 1) := le_max_left _ _
    positivity
  · exact cbeta_nonneg hv le_rfl _

include hv in
/-- If `v = V` on an interval of types, there is a play with even ties and no
regret that does not bid `β(type)`. -/
theorem atom_play (ha : 0 ≤ a) (hp : 0 < p) (hap : a + p ≤ 1)
    (hat : ∀ t ∈ Ioo a (a+p), v t = V) :
    ∃ (B : Fin 2 → ℝ × (ℝ × ℝ) → ℝ) (hBm : ∀ i, Measurable (B i)) (hB0 : ∀ i y, 0 ≤ B i y),
      (mkPlay B hBm hB0).Usual τ τ v ∧
      ∀ i, ¬ ∀ᵐ ω ∂(μ τ τ 1), (mkPlay B hBm hB0).b i ω = beta v 1 (ω.2 i).1 := by
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have haI : a ∈ Icc (0:ℝ) 1 := ⟨ha, by linarith⟩
  have hapI : a + p ∈ Icc (0:ℝ) 1 := ⟨by linarith, hap⟩
  have hV : 0 < V := by
    have hm : a + p/2 ∈ Ioo a (a+p) := ⟨by linarith, by linarith⟩
    rw [← hat _ hm]
    exact hv.pos _ ⟨by linarith, by linarith⟩
  -- `β` is linear on the atom
  have hlin : ∀ t ∈ Icc a (a+p), beta v 1 t = beta v 1 a + V * (t - a) := by
    intro t ht
    have htI : t ∈ Icc (0:ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans hap⟩
    have hsub : ∀ r ∈ Ioo a t, v r = V := fun r hr => hat r ⟨hr.1, hr.2.trans_le ht.2⟩
    have h1 := pow_le_beta hv (le_refl 1) haI htI ht.1 (w := V) (fun r hr => (hsub r hr).ge)
    have h2 := beta_le_pow hv (le_refl 1) haI htI ht.1 (w := V) (fun r hr => (hsub r hr).le)
    simp only [pow_one] at h1 h2
    linarith
  set B := Ba v a p V with hBdef
  have hBm : ∀ i, Measurable (B i) := Bam hv a p V
  have hB0 : ∀ i y, 0 ≤ B i y := Ba0 hv a p V ha haI.2 hp.le hV.le
  set c : ℝ → ℝ := fun s => beta v 1 a + V * p * max 0 (min s 1) with hc
  have hcl : ∀ s ∈ Ioo (0:ℝ) 1, c s = beta v 1 a + V * p * s := fun s hs => by
    simp only [hc]; rw [min_eq_left hs.2.le, max_eq_right hs.1.le]
  have hBat : ∀ j s t u, t ∈ Ioo a (a+p) → B j (s, (t, u)) = c s := fun j s t u ht => by
    simp only [hBdef, Ba, if_pos ht, hc]
  have hBout : ∀ j s t u, t ∈ Ioo (0:ℝ) 1 → t ∉ Ioo a (a+p) → B j (s, (t, u)) = beta v 1 t :=
    fun j s t u ht h => by simp only [hBdef, Ba, if_neg h, cbeta_eq hv ht]
  have hb := beta_strict hv (le_refl 1)
  have hcm : Measurable c := by rw [hc]; fun_prop
  have htm : ∀ j : Fin 2, Measurable (fun ω : ℝ × (Fin 2 → ℝ × ℝ) => (ω.2 j).1) := fun j =>
    measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
  -- the law of one rival's type
  have hty1 : ∀ (j : Fin 2) (A : Set ℝ), MeasurableSet A →
      μ τ τ 1 {ω | (ω.2 j).1 ∈ A} = τ A := by
    intro j A hA
    have hmp : MeasurePreserving (fun ω : ℝ × (Fin 2 → ℝ × ℝ) => ω.2 j) (μ τ τ 1) (ν τ) :=
      (measurePreserving_eval (fun _ : Fin 2 => ν τ) j).comp
        (measurePreserving_snd (μ := τ) (ν := π τ 1))
    have hm : MeasurableSet {y : ℝ × ℝ | y.1 ∈ A} := hA.preimage measurable_fst
    rw [show {ω : ℝ × (Fin 2 → ℝ × ℝ) | (ω.2 j).1 ∈ A}
      = (fun ω => ω.2 j) ⁻¹' {y : ℝ × ℝ | y.1 ∈ A} from rfl,
      hmp.measure_preimage hm.nullMeasurableSet, ν_fst τ hA]
  have hIoo : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → τ (Ioo x y) = ENNReal.ofReal (y - x) := by
    intro x y hx hy
    rw [τ, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo hx hy),
      Real.volume_Ioo]
  have hae : ∀ᵐ ω ∂(μ τ τ 1), ω.1 ∈ Ioo (0:ℝ) 1 ∧ ∀ j, (ω.2 j).1 ∈ Ioo (0:ℝ) 1 := by
    have h1 : ∀ᵐ ω ∂(μ τ τ 1), ω.1 ∈ Ioo (0:ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := π τ 1)).ae τ_ae_mem
    exact h1.and ((Measure.quasiMeasurePreserving_snd (μ := τ) (ν := π τ 1)).ae (π_types τ))
  refine ⟨B, hBm, hB0, ?_, fun i h => ?_⟩
  swap
  · -- not `β(type)`
    have hne : ∀ᵐ ω ∂(μ τ τ 1), c ω.1 ≠ beta v 1 (cbeta v 1 0 + (ω.2 i).1) → True :=
      Eventually.of_forall (fun _ _ => trivial)
    clear hne
    have h0 : μ τ τ 1 {ω | (ω.2 i).1 ∈ Ioo a (a+p)} = 0 := by
      have hs : MeasurableSet {ω : ℝ × (Fin 2 → ℝ × ℝ) | (ω.2 i).1 = a + p * ω.1} :=
        measurableSet_eq_fun (htm i) (measurable_const.add (measurable_const.mul measurable_fst))
      have h1 : μ τ τ 1 {ω | (ω.2 i).1 = a + p * ω.1} = 0 := by
        rw [μ, Measure.prod_apply hs]
        refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall (fun s => ?_))
        have hmp := measurePreserving_eval (fun _ : Fin 2 => ν τ) i
        have hm : MeasurableSet {y : ℝ × ℝ | y.1 ∈ ({a + p * s} : Set ℝ)} :=
          (measurableSet_singleton _).preimage measurable_fst
        change π τ 1 ((fun x => x i) ⁻¹' {y : ℝ × ℝ | y.1 ∈ ({a + p * s} : Set ℝ)}) = 0
        rw [π, hmp.measure_preimage hm.nullMeasurableSet, ν_fst τ (measurableSet_singleton _),
          measure_singleton]
      refine measure_mono_null (t := {ω | (ω.2 i).1 = a + p * ω.1} ∪
        {ω | ¬ ((mkPlay B hBm hB0).b i ω = beta v 1 (ω.2 i).1 ∧ ω.1 ∈ Ioo (0:ℝ) 1)})
        (fun ω hω => ?_) (measure_union_null h1 (ae_iff.1 (h.and (hae.mono (fun ω h => h.1)))))
      by_cases hcon : (mkPlay B hBm hB0).b i ω = beta v 1 (ω.2 i).1 ∧ ω.1 ∈ Ioo (0:ℝ) 1
      swap
      · exact Or.inr hcon
      left
      have h2 : B i (ω.1, ω.2 i) = beta v 1 (ω.2 i).1 := hcon.1
      rw [show (ω.1, ω.2 i) = (ω.1, ((ω.2 i).1, (ω.2 i).2)) from rfl, hBat i _ _ _ hω,
        hcl _ hcon.2, hlin _ (Ioo_subset_Icc_self hω)] at h2
      change (ω.2 i).1 = a + p * ω.1
      have : V * (p * ω.1) = V * ((ω.2 i).1 - a) := by linear_combination h2
      have := mul_left_cancel₀ hV.ne' this
      linarith
    rw [hty1 i _ measurableSet_Ioo, hIoo a (a+p) ha hap, ENNReal.ofReal_eq_zero] at h0
    linarith
  · -- no regret
    intro i d hd G' hG'
    obtain ⟨G, hG⟩ : ∃ G : Play 1 ℝ ℝ, G = mkPlay B hBm hB0 := ⟨_, rfl⟩
    rw [← hG]
    have hGB : ∀ j y, G.B j y = B j y := fun _ _ => by rw [hG]; rfl
    have hG'B : ∀ j, j ≠ i → ∀ y, G'.B j y = B j y := fun j hj y => by
      rw [hG'.2 j hj]; rfl
    have hfull : ∀ ω, ∑ j, G.q j ω = 1 := fun ω => by
      rw [hG]; exact evenTie_sum (k := 1) (S := ℝ) (R := ℝ) B ω
    set o : Fin 2 := oth i with ho
    have hoi : o ≠ i := oth_ne i
    filter_upwards [τ_ae_mem] with t ht
    have htI := Ioo_subset_Icc_self ht
    have hvt := (hv.pos t ht).le
    have hbt0 := beta_nonneg hv (le_refl 1) htI
    have finish : ∀ P E x : ℝ, 0 ≤ P → 0 ≤ E → x ∈ Icc (0:ℝ) 1 → beta v 1 x ≤ d →
        G'.W τ τ i t ≤ ENNReal.ofReal x → ENNReal.ofReal P ≤ G.W τ τ i t →
        G.Pay τ τ i t = ENNReal.ofReal E → v t * P - E = v t * t - beta v 1 t →
        ENNReal.ofReal (v t) * G'.W τ τ i t + G.Pay τ τ i t
          ≤ ENNReal.ofReal (v t) * G.W τ τ i t + ENNReal.ofReal d := by
      intro P E x hP hE hx hxd h1 h2 h3 h4
      have h5 := usual_ineq hv (le_refl 1) ht hx
      simp only [pow_one] at h5
      have h6 : v t * x + E ≤ v t * P + d := by linarith
      have h := ENNReal.ofReal_le_ofReal h6
      rw [ENNReal.ofReal_add (mul_nonneg hvt hx.1) hE, ENNReal.ofReal_add (mul_nonneg hvt hP) hd,
        ENNReal.ofReal_mul hvt, ENNReal.ofReal_mul hvt] at h
      rw [h3]
      exact le_trans (add_le_add_left (mul_le_mul_right h1 _) _)
        (h.trans (add_le_add_left (mul_le_mul_right h2 _) _))
    -- the deviator
    have hdev : ∃ x ∈ Icc (0:ℝ) 1, beta v 1 x ≤ d ∧ G'.W τ τ i t ≤ ENNReal.ofReal x := by
      obtain ⟨x, hxI, hxd, hx⟩ : ∃ x ∈ Icc (0:ℝ) 1, beta v 1 x ≤ d ∧
          (x = 1 ∨ beta v 1 x = d) := by
        by_cases h1 : beta v 1 1 ≤ d
        · exact ⟨1, h1I, h1, Or.inl rfl⟩
        · have hmem : d ∈ Icc (beta v 1 0) (beta v 1 1) := by
            rw [beta_zero hv]; exact ⟨hd, (not_le.1 h1).le⟩
          obtain ⟨x, hxI, hxd⟩ := intermediate_value_Icc zero_le_one (beta_cont hv) hmem
          exact ⟨x, hxI, hxd.le, Or.inr hxd⟩
      refine ⟨x, hxI, hxd, ?_⟩
      set W : Set (ℝ × (Fin 2 → ℝ × ℝ)) := {ω | B o (ω.1, ω.2 o) ≤ d} with hW
      have hWm : MeasurableSet W := measurableSet_le ((hBm o).comp (measurable_fst.prodMk
        ((measurable_pi_apply o).comp measurable_snd))) measurable_const
      have h1 : G'.W τ τ i t ≤ μ τ τ 1 W := by
        rw [Play.W, ← lintegral_indicator_one hWm]
        refine lintegral_mono (fun ω => ?_)
        by_cases hω : ω ∈ W
        · rw [indicator_of_mem hω, Pi.one_apply]
          refine ENNReal.ofReal_le_one.2 ?_
          exact (Finset.single_le_sum (fun j _ => G'.hq0 j _) (Finset.mem_univ i)).trans (G'.hq1 _)
        · rw [indicator_of_notMem hω]
          have hz : G'.q i (upd i t ω) = 0 := by
            by_contra hcon
            refine hω ?_
            have h2 := G'.hqw i _ hcon o
            have e1 : (upd i t ω).2 o = ω.2 o := by simp [upd, Function.update_of_ne hoi]
            rw [hG'.1, hG'B o hoi, e1] at h2
            exact h2
          rw [hz, ENNReal.ofReal_zero]
      refine h1.trans ?_
      rcases hx with hx | hx
      · rw [hx, ENNReal.ofReal_one]; exact prob_le_one
      -- split the rival's types into the atom and the rest
      set X : Set (ℝ × (Fin 2 → ℝ × ℝ)) := {ω | (ω.2 o).1 ∈ Iic x \ Ioo a (a+p)} with hX
      set Y : Set (ℝ × (Fin 2 → ℝ × ℝ)) :=
        {ω | ω.1 ∈ Iic ((x - a)/p) ∧ (ω.2 o).1 ∈ Ioo a (a+p)} with hY
      have h2 : μ τ τ 1 W ≤ μ τ τ 1 X + μ τ τ 1 Y := by
        refine le_trans (measure_mono_ae ?_) (measure_union_le X Y)
        filter_upwards [hae] with ω hω hmem
        change B o (ω.1, ω.2 o) ≤ d at hmem
        by_cases hA : (ω.2 o).1 ∈ Ioo a (a+p)
        · refine Or.inr ⟨?_, hA⟩
          rw [show (ω.1, ω.2 o) = (ω.1, ((ω.2 o).1, (ω.2 o).2)) from rfl, hBat o _ _ _ hA,
            hcl _ hω.1, ← hx] at hmem
          change ω.1 ≤ (x - a)/p
          rw [le_div_iff₀ hp]
          have hs := mul_lt_mul_of_pos_left hω.1.2 (mul_pos hV hp)
          have hxa : a ≤ x := by
            by_contra h
            have := hb hxI haI (not_le.1 h)
            have : 0 ≤ V * p * ω.1 := by have := hω.1.1.le; positivity
            linarith
          rcases le_or_gt x (a+p) with h | h
          · rw [hlin x ⟨hxa, h⟩] at hmem
            refine le_of_mul_le_mul_left ?_ hV
            linear_combination hmem
          · have : ω.1 * p ≤ 1 * p := mul_le_mul_of_nonneg_right hω.1.2.le hp.le
            linarith
        · refine Or.inl ⟨?_, hA⟩
          rw [show (ω.1, ω.2 o) = (ω.1, ((ω.2 o).1, (ω.2 o).2)) from rfl,
            hBout o _ _ _ (hω.2 o) hA, ← hx] at hmem
          exact (hb.le_iff_le (Ioo_subset_Icc_self (hω.2 o)) hxI).1 hmem
      refine h2.trans ?_
      have hXv : μ τ τ 1 X = τ (Iic x \ Ioo a (a+p)) :=
        hty1 o _ (measurableSet_Iic.diff measurableSet_Ioo)
      have hYv : μ τ τ 1 Y = τ (Iic ((x - a)/p)) * ENNReal.ofReal p := by
        have e : Y = Iic ((x - a)/p) ×ˢ ((fun z : Fin 2 → ℝ × ℝ => z o) ⁻¹'
            {y | y.1 ∈ Ioo a (a+p)}) := by ext ω; rfl
        have hm : MeasurableSet {y : ℝ × ℝ | y.1 ∈ Ioo a (a+p)} :=
          measurableSet_Ioo.preimage measurable_fst
        rw [e, μ, Measure.prod_prod, π, (measurePreserving_eval (fun _ : Fin 2 => ν τ)
          o).measure_preimage hm.nullMeasurableSet, ν_fst τ measurableSet_Ioo,
          hIoo a (a+p) ha hap, add_sub_cancel_left]
      rw [hXv, hYv]
      -- the rest: `τ(Iic x \ atom) = x - |atom ∩ [0,x]|`
      have hdiff : τ (Iic x \ Ioo a (a+p)) + τ (Iic x ∩ Ioo a (a+p)) = ENNReal.ofReal x := by
        rw [add_comm, measure_inter_add_diff _ measurableSet_Ioo, τ_Iic2 hxI.1 hxI.2]
      have hint : τ (Iic ((x - a)/p)) * ENNReal.ofReal p ≤ τ (Iic x ∩ Ioo a (a+p)) := by
        rcases le_or_gt x a with h | h
        · have h0 : (x - a)/p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
          have : τ (Iic ((x - a)/p)) = 0 := by
            rw [τ, Measure.restrict_apply measurableSet_Iic]
            refine measure_mono_null (t := ∅) (fun y hy => ?_) measure_empty
            exact absurd (hy.1.trans h0) (not_le.2 hy.2.1)
          rw [this, zero_mul]; exact zero_le
        · have hsub : Ioo a (min x (a+p)) ⊆ Iic x ∩ Ioo a (a+p) := fun y hy =>
            ⟨(hy.2.trans_le (min_le_left _ _)).le, hy.1, hy.2.trans_le (min_le_right _ _)⟩
          refine le_trans ?_ (measure_mono hsub)
          rw [hIoo a _ ha ((min_le_right _ _).trans hap)]
          have h0 : 0 ≤ (x - a)/p := div_nonneg (by linarith) hp.le
          rcases le_or_gt x (a+p) with h' | h'
          · have h1 : (x - a)/p ≤ 1 := by rw [div_le_one hp]; linarith
            rw [τ_Iic2 h0 h1, ← ENNReal.ofReal_mul h0, div_mul_cancel₀ _ hp.ne', min_eq_left h']
          · rw [min_eq_right h'.le, add_sub_cancel_left]
            exact (mul_le_mul' prob_le_one le_rfl).trans (one_mul _).le
      rw [← hdiff]
      exact add_le_add_right hint _
    obtain ⟨x, hxI, hxd, hW'⟩ := hdev
    have hbi : ∀ ω : ℝ × (Fin (1+1) → ℝ × ℝ), (upd i t ω).2 o = ω.2 o := fun ω => by simp [upd, Function.update_of_ne hoi]
    have hbt : ∀ ω : ℝ × (Fin (1+1) → ℝ × ℝ), (upd i t ω).2 i = (t, (ω.2 i).2) := fun ω => by simp [upd]
    have htwo : ∀ j : Fin 2, j = i ∨ j = o := by
      have : ∀ a x : Fin 2, x = a ∨ x = oth a := by decide
      exact this i
    -- `i` wins alone when its bid is higher
    have hwin : ∀ ω : ℝ × (Fin (1+1) → ℝ × ℝ), B o (ω.1, ω.2 o) < B i (ω.1, (t, (ω.2 i).2)) → G.q i (upd i t ω) = 1 := by
      intro ω h
      have hz : G.q o (upd i t ω) = 0 := by
        by_contra hcon
        have h2 := G.hqw o _ hcon i
        rw [hGB, hGB, hbi, hbt] at h2
        exact absurd h2 (not_le.2 h)
      have h3 := hfull (upd i t ω)
      rw [Finset.sum_eq_single i (fun j _ hj => by
        rcases htwo j with h | h
        · exact absurd h hj
        · rw [h]; exact hz) (fun h => absurd (Finset.mem_univ i) h)] at h3
      exact h3
    by_cases hA : t ∈ Ioo a (a+p)
    · -- an atom type
      have hbid : ∀ s u, B i (s, (t, u)) = c s := fun s u => hBat i s t u hA
      have hPay : G.Pay τ τ i t = ENNReal.ofReal (beta v 1 a + V * p / 2) := by
        have h1 : G.Pay τ τ i t = ∫⁻ s, ENNReal.ofReal (c s) ∂τ := by
          have hm : MeasurePreserving Prod.fst (μ τ τ 1) τ := measurePreserving_fst
          rw [← hm.lintegral_comp hcm.ennreal_ofReal, Play.Pay]
          refine lintegral_congr (fun ω => ?_)
          rw [Play.b, hGB, hbt, hbid]
          rfl
        have hi1 : Integrable (fun s : ℝ => beta v 1 a + V * p * s) τ := by
          unfold τ
          exact ((show Continuous (fun s : ℝ => beta v 1 a + V * p * s) by
            fun_prop).integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
        have hid : Integrable (fun s : ℝ => V * p * s) τ := by
          unfold τ
          exact ((show Continuous (fun s : ℝ => V * p * s) by
            fun_prop).integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
        have h2 : ∫⁻ s, ENNReal.ofReal (c s) ∂τ
            = ∫⁻ s, ENNReal.ofReal (beta v 1 a + V * p * s) ∂τ := by
          refine lintegral_congr_ae ?_
          filter_upwards [τ_ae_mem] with s hs
          rw [hcl s hs]
        rw [h1, h2, ← ofReal_integral_eq_lintegral_ofReal hi1]
        · congr 1
          rw [integral_add (integrable_const _) hid, integral_const, probReal_univ, one_smul,
            integral_const_mul, τ, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le zero_le_one, integral_id]
          ring
        · filter_upwards [τ_ae_mem] with s hs
          have := beta_nonneg hv (le_refl 1) haI
          have := hs.1
          simp only [Pi.zero_apply]; positivity
      have hWl : ENNReal.ofReal (a + p/2) ≤ G.W τ τ i t := by
        set L : Set (ℝ × (Fin 2 → ℝ × ℝ)) := {ω | (ω.2 o).1 ∈ Ioo 0 a} with hL
        set M : Set (ℝ × (Fin 2 → ℝ × ℝ)) := {ω | (ω.2 o).1 ∈ Ioo a (a+p)} with hM
        have hLm : MeasurableSet L := measurableSet_Ioo.preimage (htm o)
        have hMm : MeasurableSet M := measurableSet_Ioo.preimage (htm o)
        have h1 : ∫⁻ ω, L.indicator (fun _ => (1:ℝ≥0∞)) ω + M.indicator (fun _ => ENNReal.ofReal (1/2)) ω ∂(μ τ τ 1)
            = ENNReal.ofReal (a + p/2) := by
          rw [lintegral_add_left (measurable_const.indicator hLm), lintegral_indicator_const hLm, one_mul,
            lintegral_indicator_const hMm, hL, hM, hty1 o _ measurableSet_Ioo,
            hty1 o _ measurableSet_Ioo, hIoo 0 a le_rfl haI.2, hIoo a (a+p) ha hap, sub_zero,
            add_sub_cancel_left, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add ha (by linarith)]
          congr 1; ring
        rw [← h1, Play.W]
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω hω
        by_cases h2 : ω ∈ L
        · have h3 : ω ∉ M := fun h => lt_irrefl a (h.1.trans h2.2)
          rw [indicator_of_mem h2, indicator_of_notMem h3, add_zero]
          have h4 : B o (ω.1, ω.2 o) < B i (ω.1, (t, (ω.2 i).2)) := by
            have h5 : (ω.2 o).1 ∉ Ioo a (a+p) := h3
            rw [show (ω.1, ω.2 o) = (ω.1, ((ω.2 o).1, (ω.2 o).2)) from rfl,
              hBout o _ _ _ (hω.2 o) h5, hbid, hcl _ hω.1]
            have := hb (Ioo_subset_Icc_self (hω.2 o)) haI h2.2
            have : 0 ≤ V * p * ω.1 := by have := hω.1.1.le; positivity
            linarith
          rw [hwin ω h4, ENNReal.ofReal_one]
        by_cases h3 : ω ∈ M
        swap
        · rw [indicator_of_notMem h2, indicator_of_notMem h3, add_zero]; exact zero_le
        rw [indicator_of_notMem h2, indicator_of_mem h3, zero_add]
        refine ENNReal.ofReal_le_ofReal ?_
        have heqb : ∀ j, G.B j ((upd i t ω).1, (upd i t ω).2 j) = c ω.1 := by
          intro j
          rcases htwo j with h | h
          · rw [h, hGB, hbt]; exact hbid _ _
          · rw [h, hGB, hbi]
            exact hBat o ω.1 (ω.2 o).1 (ω.2 o).2 h3
        have hq : G.q i (upd i t ω) = 1/2 := by
          have e : G.q i (upd i t ω) = evenTie B i (upd i t ω) := by rw [hG]; rfl
          have htop : ∀ l j : Fin 2, B j ((upd i t ω).1, (upd i t ω).2 j)
              ≤ B l ((upd i t ω).1, (upd i t ω).2 l) := by
            intro l j
            rw [← hGB, ← hGB, heqb, heqb]
          rw [e]; unfold evenTie; dsimp only
          rw [Finset.filter_true_of_mem (fun l _ => htop l), if_pos (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
          norm_num
        rw [hq]
      refine finish (a + p/2) (beta v 1 a + V * p / 2) x (by linarith) ?_ hxI hxd hW' hWl hPay ?_
      · have := beta_nonneg hv (le_refl 1) haI
        positivity
      · rw [hat t hA, hlin t (Ioo_subset_Icc_self hA)]; ring
    · -- a type outside the atom
      have hbid : ∀ s u, B i (s, (t, u)) = beta v 1 t := fun s u => hBout i s t u ht hA
      have hPay : G.Pay τ τ i t = ENNReal.ofReal (beta v 1 t) := by
        have : ∀ ω, G.b i (upd i t ω) = beta v 1 t := fun ω => by
          rw [Play.b, hGB, hbt, hbid]
        simp only [Play.Pay, this, lintegral_const, measure_univ, mul_one]
      have hWl : ENNReal.ofReal t ≤ G.W τ τ i t := by
        set L : Set (ℝ × (Fin 2 → ℝ × ℝ)) := {ω | (ω.2 o).1 ∈ Ioo 0 t} with hL
        have hLm : MeasurableSet L := measurableSet_Ioo.preimage (htm o)
        have h1 : μ τ τ 1 L = ENNReal.ofReal t := by
          rw [hL, hty1 o _ measurableSet_Ioo, hIoo 0 t le_rfl ht.2.le, sub_zero]
        rw [← h1, Play.W, ← lintegral_indicator_one hLm]
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω hω
        by_cases h2 : ω ∈ L
        swap
        · rw [indicator_of_notMem h2]; exact zero_le
        rw [indicator_of_mem h2, Pi.one_apply]
        have h4 : B o (ω.1, ω.2 o) < B i (ω.1, (t, (ω.2 i).2)) := by
          rw [hbid, show (ω.1, ω.2 o) = (ω.1, ((ω.2 o).1, (ω.2 o).2)) from rfl]
          by_cases h3 : (ω.2 o).1 ∈ Ioo a (a+p)
          · rw [hBat o _ _ _ h3, hcl _ hω.1]
            have hge : a + p ≤ t := by
              by_contra h
              exact hA ⟨h3.1.trans h2.2, not_le.1 h⟩
            have h5 := hb.monotoneOn hapI htI hge
            rw [hlin (a+p) ⟨by linarith, le_rfl⟩] at h5
            have := mul_lt_mul_of_pos_left hω.1.2 (mul_pos hV hp)
            linarith
          · rw [hBout o _ _ _ (hω.2 o) h3]
            exact hb (Ioo_subset_Icc_self (hω.2 o)) htI h2.2
        rw [hwin ω h4, ENNReal.ofReal_one]
      exact finish t (beta v 1 t) x ht.1.le hbt0 hxI hxd hW' hWl hPay rfl

end Atom

/-! ### Two bidders: atomless values give uniqueness, an atom destroys it -/

/-- A quantile function of an atomless law on `[0,∞)` with finite mean. -/
lemma values_of_strict {v : ℝ → ℝ} (hm : Measurable v) (h0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ v t)
    (hs : StrictMonoOn v (Ioo 0 1)) (hi : IntegrableOn v (Ioo 0 1)) : Values v := by
  refine ⟨hm, fun t ht => ?_, hs.monotoneOn, hi⟩
  have h2 : t/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
  exact (h0 _ h2).trans_lt (hs h2 ht (by linarith [ht.1]))

/-- Two-bidder uniqueness under the usual condition. -/
theorem two_unique {v : ℝ → ℝ} (hv : Values v) (hs : StrictMonoOn v (Ioo 0 1)) : Unique 1 v := by
  intro S R _ _ σ ρ _ _ G hR
  exact two_bidders σ ρ hv hs G (upTo_of_usual σ ρ hv le_rfl G hR)

theorem atom_not_unique {v : ℝ → ℝ} (hv : Values v) {a p V : ℝ} (ha : 0 ≤ a) (hp : 0 < p)
    (hap : a + p ≤ 1) (hat : ∀ t ∈ Ioo a (a+p), v t = V) : ¬ Unique 1 v := by
  intro h
  obtain ⟨B, hBm, hB0, hR, hne⟩ := atom_play hv a p V ha hp hap hat
  exact hne 0 (h ℝ ℝ τ τ (mkPlay B hBm hB0) hR 0)

/-! ### How far the second play is from the equilibrium -/

/-- A type above `t1` bids `β(t) - D0` in the second play (`Bf_high`); this bounds `D0`. -/
theorem departure_bounds (hk : 2 ≤ k) {v : ℝ → ℝ} (hv : Values v) {a t1 : ℝ}
    (ht1 : t1 ∈ Ioo (0:ℝ) 1) (h : ∀ r ∈ Ioo 0 t1, a ≤ v r ∧ v r ≤ a * (1 + κc k)) :
    a * t1^k * δc k ≤ beta v k t1 - a * t1^k * cc k ∧
    beta v k t1 - a * t1^k * cc k ≤ a * t1^k * (δc k + κc k) := by
  have hk1 : 1 ≤ k := by omega
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := pow_le_beta hv hk1 h0 (Ioo_subset_Icc_self ht1) ht1.1.le (w := a)
    (fun r hr => (h r hr).1)
  have h2 := beta_le_pow hv hk1 h0 (Ioo_subset_Icc_self ht1) ht1.1.le (w := a * (1 + κc k))
    (fun r hr => (h r hr).2)
  rw [beta_zero hv, zero_pow (by omega : k ≠ 0), mul_zero, sub_zero, sub_zero] at h1 h2
  have e : cc k = 1 - δc k := rfl
  rw [e]
  constructor <;> linarith

end AP


/-!
# A large departure from equilibrium, three bidders, values uniform on [1,2]

The signal leaves one bidder out (bid 0), uniformly at random, and independently picks one of four
increasing functions; the two others bid that function of their type.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AP
namespace G

/-! ### The inequality -/

noncomputable def f0 (s : ℝ) : ℝ := 21/20 * s + 13/20 * s^2

noncomputable def Gm (s x1 x2 x3 : ℝ) : ℝ :=
  7/8 * (2*s + s^2) + 1/24 * ((2*x1 + x1^2) + (2*x2 + x2^2) + (2*x3 + x3^2))

/-- `g` at the bid `f0(s)`. -/
noncomputable def gs (s : ℝ) : ℝ :=
  Gm s (min (f0 s / (1/5)) 1) (min (f0 s / (2/5)) 1) (min (f0 s / (7/10)) 1)

lemma low_case {g F t : ℝ} (ht0 : 0 ≤ t) (c1 : g - 2 * (13/480) ≤ 0) (c2 : g - 3 * F ≤ 0) :
    (1+t) * g - 3 * F - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have h := mul_nonpos_of_nonneg_of_nonpos ht0 c1
  have := sq_nonneg t
  nlinarith

lemma mid_case {g F t : ℝ} (c1 : 8 * (69/160) * (g - 3 * F) + (g - 2 * (13/480))^2 ≤ 0) :
    (1+t) * g - 3 * F - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have := sq_nonneg (4 * (69/160) * t - (g - 2 * (13/480)))
  nlinarith

lemma high_case {g F t : ℝ} (ht1 : t ≤ 1) (c1 : 2 * (13/480) + 4 * (69/160) - g ≤ 0)
    (c2 : 2 * g - 3 * F - 2 * (13/480) - 2 * (69/160) ≤ 0) :
    (1+t) * g - 3 * F - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have h : 0 ≤ (1-t) * (g - 2 * (13/480) - 2 * (69/160) * (1+t)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma f0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f0 s := by unfold f0; positivity

/-- Each `min(d/c, 1)` may be replaced by either of its two branches. -/
lemma cell_of {s t x1 x2 x3 : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h1 : min (f0 s / (1/5)) 1 ≤ x1) (h2 : min (f0 s / (2/5)) 1 ≤ x2)
    (h3 : min (f0 s / (7/10)) 1 ≤ x3)
    (h : (1+t) * Gm s x1 x2 x3 - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0) :
    (1+t) * gs s - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have mono : ∀ {c x : ℝ}, 0 < c → min (f0 s / c) 1 ≤ x →
      2 * min (f0 s / c) 1 + (min (f0 s / c) 1)^2 ≤ 2 * x + x^2 := by
    intro c x hc hx
    have h0 : 0 ≤ min (f0 s / c) 1 := le_min (div_nonneg (f0_nonneg hs) hc.le) zero_le_one
    have := pow_le_pow_left₀ h0 hx 2
    linarith
  have hg : gs s ≤ Gm s x1 x2 x3 := by
    have a := mono (by norm_num) h1
    have b := mono (by norm_num) h2
    have c := mono (by norm_num) h3
    unfold gs Gm; linarith
  have := mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ 1+t by linarith)
  linarith

lemma cell0 {s t : ℝ} (h1 : (0/1 : ℝ) ≤ s) (h2 : s ≤ (1/64 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480) ≤ 0 := by
    have e : Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480)
      = -((13631488/15 : ℝ) * ((s - (0/1 : ℝ))^0 * ((1/64 : ℝ) - s)^4) +
        (44572672/15 : ℝ) * ((s - (0/1 : ℝ))^1 * ((1/64 : ℝ) - s)^3) +
        (362261576/105 : ℝ) * ((s - (0/1 : ℝ))^2 * ((1/64 : ℝ) - s)^2) +
        (97237703/60 : ℝ) * ((s - (0/1 : ℝ))^3 * ((1/64 : ℝ) - s)^1) +
        (29260529493/125440 : ℝ) * ((s - (0/1 : ℝ))^4 * ((1/64 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (0/1 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (1/64 : ℝ) - s := sub_nonneg.2 h2
    positivity
  have c2 : Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s ≤ 0 := by
    have e : Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s
      = -((0/1 : ℝ) * ((s - (0/1 : ℝ))^0 * ((1/64 : ℝ) - s)^4) +
        (811008/5 : ℝ) * ((s - (0/1 : ℝ))^1 * ((1/64 : ℝ) - s)^3) +
        (10138024/21 : ℝ) * ((s - (0/1 : ℝ))^2 * ((1/64 : ℝ) - s)^2) +
        (28728007/60 : ℝ) * ((s - (0/1 : ℝ))^3 * ((1/64 : ℝ) - s)^1) +
        (59548155391/376320 : ℝ) * ((s - (0/1 : ℝ))^4 * ((1/64 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (0/1 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (1/64 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact low_case ht0 c1 c2

lemma cell1 {s t : ℝ} (h1 : (1/64 : ℝ) ≤ s) (h2 : s ≤ (1/32 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : 8 * (69/160) * (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2 ≤ 0 := by
    have e : 8 * (69/160) * (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2
      = -((143263105010808237919687/15735193600 : ℝ) * ((s - (1/64 : ℝ))^0 * ((1/32 : ℝ) - s)^8) +
        (80721889384580039621591/983449600 : ℝ) * ((s - (1/64 : ℝ))^1 * ((1/32 : ℝ) - s)^7) +
        (80651281325542822408147/252887040 : ℝ) * ((s - (1/64 : ℝ))^2 * ((1/32 : ℝ) - s)^6) +
        (221175306302078310807983/316108800 : ℝ) * ((s - (1/64 : ℝ))^3 * ((1/32 : ℝ) - s)^5) +
        (13347662642716136466951/14049280 : ℝ) * ((s - (1/64 : ℝ))^4 * ((1/32 : ℝ) - s)^4) +
        (64717086078922478661839/79027200 : ℝ) * ((s - (1/64 : ℝ))^5 * ((1/32 : ℝ) - s)^3) +
        (34624842778810045439327/79027200 : ℝ) * ((s - (1/64 : ℝ))^6 * ((1/32 : ℝ) - s)^2) +
        (1227671726012503679521/9219840 : ℝ) * ((s - (1/64 : ℝ))^7 * ((1/32 : ℝ) - s)^1) +
        (1082596386321261667911/61465600 : ℝ) * ((s - (1/64 : ℝ))^8 * ((1/32 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (1/64 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (1/32 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact mid_case c1

lemma cell2 {s t : ℝ} (h1 : (1/32 : ℝ) ≤ s) (h2 : s ≤ (1/16 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : 8 * (69/160) * (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2 ≤ 0 := by
    have e : 8 * (69/160) * (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2
      = -((1082596386321261667911/15735193600 : ℝ) * ((s - (1/32 : ℝ))^0 * ((1/16 : ℝ) - s)^8) +
        (1802504423414418306797/2950348800 : ℝ) * ((s - (1/32 : ℝ))^1 * ((1/16 : ℝ) - s)^7) +
        (422310526060961049401/180633600 : ℝ) * ((s - (1/32 : ℝ))^2 * ((1/16 : ℝ) - s)^6) +
        (1596296471421315673559/316108800 : ℝ) * ((s - (1/32 : ℝ))^3 * ((1/16 : ℝ) - s)^5) +
        (284375216272119438901/42147840 : ℝ) * ((s - (1/32 : ℝ))^4 * ((1/16 : ℝ) - s)^4) +
        (451922343716522372327/79027200 : ℝ) * ((s - (1/32 : ℝ))^5 * ((1/16 : ℝ) - s)^3) +
        (33934688586650420249/11289600 : ℝ) * ((s - (1/32 : ℝ))^6 * ((1/16 : ℝ) - s)^2) +
        (41332007253776135677/46099200 : ℝ) * ((s - (1/32 : ℝ))^7 * ((1/16 : ℝ) - s)^1) +
        (7146491983616422023/61465600 : ℝ) * ((s - (1/32 : ℝ))^8 * ((1/16 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (1/32 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (1/16 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact mid_case c1

lemma cell3 {s t : ℝ} (h1 : (1/16 : ℝ) ≤ s) (h2 : s ≤ (1/8 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : 8 * (69/160) * (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2 ≤ 0 := by
    have e : 8 * (69/160) * (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2
      = -((7146491983616422023/15735193600 : ℝ) * ((s - (1/16 : ℝ))^0 * ((1/8 : ℝ) - s)^8) +
        (2298642059877166253/590069760 : ℝ) * ((s - (1/16 : ℝ))^1 * ((1/8 : ℝ) - s)^7) +
        (3621627010575634171/252887040 : ℝ) * ((s - (1/16 : ℝ))^2 * ((1/8 : ℝ) - s)^6) +
        (9333500213172208139/316108800 : ℝ) * ((s - (1/16 : ℝ))^3 * ((1/8 : ℝ) - s)^5) +
        (314967149186884993/8429568 : ℝ) * ((s - (1/16 : ℝ))^4 * ((1/8 : ℝ) - s)^4) +
        (2347747185545311091/79027200 : ℝ) * ((s - (1/16 : ℝ))^5 * ((1/8 : ℝ) - s)^3) +
        (228733706505276811/15805440 : ℝ) * ((s - (1/16 : ℝ))^6 * ((1/8 : ℝ) - s)^2) +
        (12102140001714599/3073280 : ℝ) * ((s - (1/16 : ℝ))^7 * ((1/8 : ℝ) - s)^1) +
        (28029551734975783/61465600 : ℝ) * ((s - (1/16 : ℝ))^8 * ((1/8 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (1/16 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (1/8 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact mid_case c1

lemma cell4 {s t : ℝ} (h1 : (1/8 : ℝ) ≤ s) (h2 : s ≤ (5/32 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : 8 * (69/160) * (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2 ≤ 0 := by
    have e : 8 * (69/160) * (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2
      = -((28029551734975783/240100 : ℝ) * ((s - (1/8 : ℝ))^0 * ((5/32 : ℝ) - s)^8) +
        (107666610401281703/120050 : ℝ) * ((s - (1/8 : ℝ))^1 * ((5/32 : ℝ) - s)^7) +
        (3690087693732654287/1234800 : ℝ) * ((s - (1/8 : ℝ))^2 * ((5/32 : ℝ) - s)^6) +
        (13911334564389572911/2469600 : ℝ) * ((s - (1/8 : ℝ))^3 * ((5/32 : ℝ) - s)^5) +
        (17272155326836229461/2634240 : ℝ) * ((s - (1/8 : ℝ))^4 * ((5/32 : ℝ) - s)^4) +
        (190172884502171733823/39513600 : ℝ) * ((s - (1/8 : ℝ))^5 * ((5/32 : ℝ) - s)^3) +
        (685020381873045529583/316108800 : ℝ) * ((s - (1/8 : ℝ))^6 * ((5/32 : ℝ) - s)^2) +
        (267491718287908550487/491724800 : ℝ) * ((s - (1/8 : ℝ))^7 * ((5/32 : ℝ) - s)^1) +
        (908446957608693297511/15735193600 : ℝ) * ((s - (1/8 : ℝ))^8 * ((5/32 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (1/8 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (5/32 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact mid_case c1

lemma cell5 {s t : ℝ} (h1 : (5/32 : ℝ) ≤ s) (h2 : s ≤ (11/64 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : 8 * (69/160) * (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2 ≤ 0 := by
    have e : 8 * (69/160) * (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s (f0 s / (1/5)) (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2
      = -((908446957608693297511/61465600 : ℝ) * ((s - (5/32 : ℝ))^0 * ((11/64 : ℝ) - s)^8) +
        (331074799934889138117/3073280 : ℝ) * ((s - (5/32 : ℝ))^1 * ((11/64 : ℝ) - s)^7) +
        (26766318526084638666527/79027200 : ℝ) * ((s - (5/32 : ℝ))^2 * ((11/64 : ℝ) - s)^6) +
        (47222530904644925517089/79027200 : ℝ) * ((s - (5/32 : ℝ))^3 * ((11/64 : ℝ) - s)^5) +
        (9035542369444737755751/14049280 : ℝ) * ((s - (5/32 : ℝ))^4 * ((11/64 : ℝ) - s)^4) +
        (135366501382771517264033/316108800 : ℝ) * ((s - (5/32 : ℝ))^5 * ((11/64 : ℝ) - s)^3) +
        (42822891876184663151827/252887040 : ℝ) * ((s - (5/32 : ℝ))^6 * ((11/64 : ℝ) - s)^2) +
        (103598252528308767885323/2950348800 : ℝ) * ((s - (5/32 : ℝ))^7 * ((11/64 : ℝ) - s)^1) +
        (42024419913704463651687/15735193600 : ℝ) * ((s - (5/32 : ℝ))^8 * ((11/64 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (5/32 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (11/64 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact mid_case c1

lemma cell6 {s t : ℝ} (h1 : (11/64 : ℝ) ≤ s) (h2 : s ≤ (3/16 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : 8 * (69/160) * (Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2 ≤ 0 := by
    have e : 8 * (69/160) * (Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2
      = -((36670552951888968886527/15735193600 : ℝ) * ((s - (11/64 : ℝ))^0 * ((3/16 : ℝ) - s)^8) +
        (12499902941780576545183/491724800 : ℝ) * ((s - (11/64 : ℝ))^1 * ((3/16 : ℝ) - s)^7) +
        (2363368352048395687321/21073920 : ℝ) * ((s - (11/64 : ℝ))^2 * ((3/16 : ℝ) - s)^6) +
        (3550202552481797730397/13171200 : ℝ) * ((s - (11/64 : ℝ))^3 * ((3/16 : ℝ) - s)^5) +
        (619731213661277067979/1580544 : ℝ) * ((s - (11/64 : ℝ))^4 * ((3/16 : ℝ) - s)^4) +
        (880886090625672526487/2469600 : ℝ) * ((s - (11/64 : ℝ))^5 * ((3/16 : ℝ) - s)^3) +
        (27341596991748357887/137200 : ℝ) * ((s - (11/64 : ℝ))^6 * ((3/16 : ℝ) - s)^2) +
        (13560828572043099499/216090 : ℝ) * ((s - (11/64 : ℝ))^7 * ((3/16 : ℝ) - s)^1) +
        (18477504834601703159/2160900 : ℝ) * ((s - (11/64 : ℝ))^8 * ((3/16 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (11/64 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (3/16 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact mid_case c1

lemma cell7 {s t : ℝ} (h1 : (3/16 : ℝ) ≤ s) (h2 : s ≤ (1/4 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : 8 * (69/160) * (Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2 ≤ 0 := by
    have e : 8 * (69/160) * (Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2
      = -((18477504834601703159/141616742400 : ℝ) * ((s - (3/16 : ℝ))^0 * ((1/4 : ℝ) - s)^8) +
        (245833813127930183/177020928 : ℝ) * ((s - (3/16 : ℝ))^1 * ((1/4 : ℝ) - s)^7) +
        (624386774762975521/105369600 : ℝ) * ((s - (3/16 : ℝ))^2 * ((1/4 : ℝ) - s)^6) +
        (540732704209474547/39513600 : ℝ) * ((s - (3/16 : ℝ))^3 * ((1/4 : ℝ) - s)^5) +
        (30046317321510691/1580544 : ℝ) * ((s - (3/16 : ℝ))^4 * ((1/4 : ℝ) - s)^4) +
        (13507070612639197/823200 : ℝ) * ((s - (3/16 : ℝ))^5 * ((1/4 : ℝ) - s)^3) +
        (710859349870709/82320 : ℝ) * ((s - (3/16 : ℝ))^6 * ((1/4 : ℝ) - s)^2) +
        (304956820762563/120050 : ℝ) * ((s - (3/16 : ℝ))^7 * ((1/4 : ℝ) - s)^1) +
        (76860586930287/240100 : ℝ) * ((s - (3/16 : ℝ))^8 * ((1/4 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (3/16 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (1/4 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact mid_case c1

lemma cell8 {s t : ℝ} (h1 : (1/4 : ℝ) ≤ s) (h2 : s ≤ (5/16 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : 8 * (69/160) * (Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2 ≤ 0 := by
    have e : 8 * (69/160) * (Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 3 * f0 s) + (Gm s 1 (f0 s / (2/5)) (f0 s / (7/10)) - 2 * (13/480))^2
      = -((76860586930287/240100 : ℝ) * ((s - (1/4 : ℝ))^0 * ((5/16 : ℝ) - s)^8) +
        (309927874679733/120050 : ℝ) * ((s - (1/4 : ℝ))^1 * ((5/16 : ℝ) - s)^7) +
        (20992011676375/2352 : ℝ) * ((s - (1/4 : ℝ))^2 * ((5/16 : ℝ) - s)^6) +
        (14198784137530427/823200 : ℝ) * ((s - (1/4 : ℝ))^3 * ((5/16 : ℝ) - s)^5) +
        (32105443870402627/1580544 : ℝ) * ((s - (1/4 : ℝ))^4 * ((5/16 : ℝ) - s)^4) +
        (195473821241681399/13171200 : ℝ) * ((s - (1/4 : ℝ))^5 * ((5/16 : ℝ) - s)^3) +
        (97876239998060423/15052800 : ℝ) * ((s - (1/4 : ℝ))^6 * ((5/16 : ℝ) - s)^2) +
        (150666056640286333/98344960 : ℝ) * ((s - (1/4 : ℝ))^7 * ((5/16 : ℝ) - s)^1) +
        (2243200982604246591/15735193600 : ℝ) * ((s - (1/4 : ℝ))^8 * ((5/16 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (1/4 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (5/16 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact mid_case c1

lemma cell9 {s t : ℝ} (h1 : (5/16 : ℝ) ≤ s) (h2 : s ≤ (3/8 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s 1 1 (f0 s / (7/10)) - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : 8 * (69/160) * (Gm s 1 1 (f0 s / (7/10)) - 3 * f0 s) + (Gm s 1 1 (f0 s / (7/10)) - 2 * (13/480))^2 ≤ 0 := by
    have e : 8 * (69/160) * (Gm s 1 1 (f0 s / (7/10)) - 3 * f0 s) + (Gm s 1 1 (f0 s / (7/10)) - 2 * (13/480))^2
      = -((35672286285771959/553190400 : ℝ) * ((s - (5/16 : ℝ))^0 * ((3/8 : ℝ) - s)^8) +
        (33213094949349829/34574400 : ℝ) * ((s - (5/16 : ℝ))^1 * ((3/8 : ℝ) - s)^7) +
        (7932375066468277/1646400 : ℝ) * ((s - (5/16 : ℝ))^2 * ((3/8 : ℝ) - s)^6) +
        (1692888349975541/137200 : ℝ) * ((s - (5/16 : ℝ))^3 * ((3/8 : ℝ) - s)^5) +
        (3051084828052397/164640 : ℝ) * ((s - (5/16 : ℝ))^4 * ((3/8 : ℝ) - s)^4) +
        (5275220897968117/308700 : ℝ) * ((s - (5/16 : ℝ))^5 * ((3/8 : ℝ) - s)^3) +
        (2951217199384687/308700 : ℝ) * ((s - (5/16 : ℝ))^6 * ((3/8 : ℝ) - s)^2) +
        (1613970350089933/540225 : ℝ) * ((s - (5/16 : ℝ))^7 * ((3/8 : ℝ) - s)^1) +
        (866641725658967/2160900 : ℝ) * ((s - (5/16 : ℝ))^8 * ((3/8 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (5/16 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (3/8 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact mid_case c1

lemma cell10 {s t : ℝ} (h1 : (3/8 : ℝ) ≤ s) (h2 : s ≤ (1/2 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s 1 1 (f0 s / (7/10)) - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : 8 * (69/160) * (Gm s 1 1 (f0 s / (7/10)) - 3 * f0 s) + (Gm s 1 1 (f0 s / (7/10)) - 2 * (13/480))^2 ≤ 0 := by
    have e : 8 * (69/160) * (Gm s 1 1 (f0 s / (7/10)) - 3 * f0 s) + (Gm s 1 1 (f0 s / (7/10)) - 2 * (13/480))^2
      = -((866641725658967/553190400 : ℝ) * ((s - (3/8 : ℝ))^0 * ((1/2 : ℝ) - s)^8) +
        (123244353360871/8643600 : ℝ) * ((s - (3/8 : ℝ))^1 * ((1/2 : ℝ) - s)^7) +
        (66698164360987/1234800 : ℝ) * ((s - (3/8 : ℝ))^2 * ((1/2 : ℝ) - s)^6) +
        (8655164350453/77175 : ℝ) * ((s - (3/8 : ℝ))^3 * ((1/2 : ℝ) - s)^5) +
        (1439471932261/10290 : ℝ) * ((s - (3/8 : ℝ))^4 * ((1/2 : ℝ) - s)^4) +
        (917997116336/8575 : ℝ) * ((s - (3/8 : ℝ))^5 * ((1/2 : ℝ) - s)^3) +
        (1251598682896/25725 : ℝ) * ((s - (3/8 : ℝ))^6 * ((1/2 : ℝ) - s)^2) +
        (6357958484224/540225 : ℝ) * ((s - (3/8 : ℝ))^7 * ((1/2 : ℝ) - s)^1) +
        (598073848256/540225 : ℝ) * ((s - (3/8 : ℝ))^8 * ((1/2 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (3/8 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (1/2 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact mid_case c1

lemma cell11 {s t : ℝ} (h1 : (1/2 : ℝ) ≤ s) (h2 : s ≤ (5/8 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s 1 1 1 - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : 8 * (69/160) * (Gm s 1 1 1 - 3 * f0 s) + (Gm s 1 1 1 - 2 * (13/480))^2 ≤ 0 := by
    have e : 8 * (69/160) * (Gm s 1 1 1 - 3 * f0 s) + (Gm s 1 1 1 - 2 * (13/480))^2
      = -((43676/225 : ℝ) * ((s - (1/2 : ℝ))^0 * ((5/8 : ℝ) - s)^4) +
        (302828/225 : ℝ) * ((s - (1/2 : ℝ))^1 * ((5/8 : ℝ) - s)^3) +
        (125547/50 : ℝ) * ((s - (1/2 : ℝ))^2 * ((5/8 : ℝ) - s)^2) +
        (1551497/900 : ℝ) * ((s - (1/2 : ℝ))^3 * ((5/8 : ℝ) - s)^1) +
        (5241119/14400 : ℝ) * ((s - (1/2 : ℝ))^4 * ((5/8 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (1/2 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (5/8 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact mid_case c1

lemma cell12 {s t : ℝ} (h1 : (5/8 : ℝ) ≤ s) (h2 : s ≤ (3/4 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s 1 1 1 - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : 2 * (13/480) + 4 * (69/160) - Gm s 1 1 1 ≤ 0 := by
    have e : 2 * (13/480) + 4 * (69/160) - Gm s 1 1 1
      = -((241/120 : ℝ) * ((s - (5/8 : ℝ))^0 * ((3/4 : ℝ) - s)^2) +
        (803/30 : ℝ) * ((s - (5/8 : ℝ))^1 * ((3/4 : ℝ) - s)^1) +
        (769/30 : ℝ) * ((s - (5/8 : ℝ))^2 * ((3/4 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (5/8 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (3/4 : ℝ) - s := sub_nonneg.2 h2
    positivity
  have c2 : 2 * Gm s 1 1 1 - 3 * f0 s - 2 * (13/480) - 2 * (69/160) ≤ 0 := by
    have e : 2 * Gm s 1 1 1 - 3 * f0 s - 2 * (13/480) - 2 * (69/160)
      = -((5/3 : ℝ) * ((s - (5/8 : ℝ))^0 * ((3/4 : ℝ) - s)^2) +
        (38/15 : ℝ) * ((s - (5/8 : ℝ))^1 * ((3/4 : ℝ) - s)^1) +
        (16/15 : ℝ) * ((s - (5/8 : ℝ))^2 * ((3/4 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (5/8 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (3/4 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact high_case ht1 c1 c2

lemma cell13 {s t : ℝ} (h1 : (3/4 : ℝ) ≤ s) (h2 : s ≤ (1/1 : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * Gm s 1 1 1 - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have c1 : 2 * (13/480) + 4 * (69/160) - Gm s 1 1 1 ≤ 0 := by
    have e : 2 * (13/480) + 4 * (69/160) - Gm s 1 1 1
      = -((769/120 : ℝ) * ((s - (3/4 : ℝ))^0 * ((1/1 : ℝ) - s)^2) +
        (376/15 : ℝ) * ((s - (3/4 : ℝ))^1 * ((1/1 : ℝ) - s)^1) +
        (293/15 : ℝ) * ((s - (3/4 : ℝ))^2 * ((1/1 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (3/4 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (1/1 : ℝ) - s := sub_nonneg.2 h2
    positivity
  have c2 : 2 * Gm s 1 1 1 - 3 * f0 s - 2 * (13/480) - 2 * (69/160) ≤ 0 := by
    have e : 2 * Gm s 1 1 1 - 3 * f0 s - 2 * (13/480) - 2 * (69/160)
      = -((4/15 : ℝ) * ((s - (3/4 : ℝ))^0 * ((1/1 : ℝ) - s)^2) +
        (1/3 : ℝ) * ((s - (3/4 : ℝ))^1 * ((1/1 : ℝ) - s)^1) +
        (4/15 : ℝ) * ((s - (3/4 : ℝ))^2 * ((1/1 : ℝ) - s)^0)) := by
      unfold Gm; try unfold f0
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ s - (3/4 : ℝ) := sub_nonneg.2 h1
    have h2 : 0 ≤ (1/1 : ℝ) - s := sub_nonneg.2 h2
    positivity
  exact high_case ht1 c1 c2

lemma core {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t) * gs s - 3 * f0 s - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  rcases le_total s (1/64 : ℝ) with h0 | h0
  · exact cell_of hs0 ht0 (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) (cell0 (by linarith) h0 ht0 ht1)
  rcases le_total s (1/32 : ℝ) with h1 | h1
  · exact cell_of hs0 ht0 (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) (cell1 (by linarith) h1 ht0 ht1)
  rcases le_total s (1/16 : ℝ) with h2 | h2
  · exact cell_of hs0 ht0 (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) (cell2 (by linarith) h2 ht0 ht1)
  rcases le_total s (1/8 : ℝ) with h3 | h3
  · exact cell_of hs0 ht0 (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) (cell3 (by linarith) h3 ht0 ht1)
  rcases le_total s (5/32 : ℝ) with h4 | h4
  · exact cell_of hs0 ht0 (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) (cell4 (by linarith) h4 ht0 ht1)
  rcases le_total s (11/64 : ℝ) with h5 | h5
  · exact cell_of hs0 ht0 (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) (cell5 (by linarith) h5 ht0 ht1)
  rcases le_total s (3/16 : ℝ) with h6 | h6
  · exact cell_of hs0 ht0 (min_le_right _ _) (min_le_left _ _) (min_le_left _ _) (cell6 (by linarith) h6 ht0 ht1)
  rcases le_total s (1/4 : ℝ) with h7 | h7
  · exact cell_of hs0 ht0 (min_le_right _ _) (min_le_left _ _) (min_le_left _ _) (cell7 (by linarith) h7 ht0 ht1)
  rcases le_total s (5/16 : ℝ) with h8 | h8
  · exact cell_of hs0 ht0 (min_le_right _ _) (min_le_left _ _) (min_le_left _ _) (cell8 (by linarith) h8 ht0 ht1)
  rcases le_total s (3/8 : ℝ) with h9 | h9
  · exact cell_of hs0 ht0 (min_le_right _ _) (min_le_right _ _) (min_le_left _ _) (cell9 (by linarith) h9 ht0 ht1)
  rcases le_total s (1/2 : ℝ) with h10 | h10
  · exact cell_of hs0 ht0 (min_le_right _ _) (min_le_right _ _) (min_le_left _ _) (cell10 (by linarith) h10 ht0 ht1)
  rcases le_total s (5/8 : ℝ) with h11 | h11
  · exact cell_of hs0 ht0 (min_le_right _ _) (min_le_right _ _) (min_le_right _ _) (cell11 (by linarith) h11 ht0 ht1)
  rcases le_total s (3/4 : ℝ) with h12 | h12
  · exact cell_of hs0 ht0 (min_le_right _ _) (min_le_right _ _) (min_le_right _ _) (cell12 (by linarith) h12 ht0 ht1)
  exact cell_of hs0 ht0 (min_le_right _ _) (min_le_right _ _) (min_le_right _ _) (cell13 (by linarith) (by linarith) ht0 ht1)

/-! ### The play -/

/-- Left-out bidder and index of the function. -/
abbrev Sig := Fin 3 × Fin 4

noncomputable def fc (c : Fin 4) (t : ℝ) : ℝ := ![f0 t, t/5, 2*t/5, 7*t/10] c

noncomputable def wc (c : Fin 4) : ℝ := ![7/8, 1/24, 1/24, 1/24] c

noncomputable def σG : Measure Sig :=
  ∑ s : Sig, ENNReal.ofReal (wc s.2 / 3) • Measure.dirac s

lemma wc_pos (c : Fin 4) : 0 < wc c := by fin_cases c <;> simp [wc]

lemma fc_mono (c : Fin 4) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : fc c x < fc c y := by
  have h2 : x^2 ≤ y^2 := pow_le_pow_left₀ hx hxy.le 2
  fin_cases c <;> simp [fc, f0] <;> linarith

lemma fc_zero (c : Fin 4) : fc c 0 = 0 := by fin_cases c <;> simp [fc, f0]

lemma fc_nonneg (c : Fin 4) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fc c t := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h, fc_zero]
  · have := fc_mono c le_rfl h
    rw [fc_zero] at this; exact this.le

lemma fc_cont (c : Fin 4) : Continuous (fc c) := by
  fin_cases c
  · change Continuous (fun t : ℝ => 21/20 * t + 13/20 * t^2); fun_prop
  · change Continuous (fun t : ℝ => t/5); fun_prop
  · change Continuous (fun t : ℝ => 2*t/5); fun_prop
  · change Continuous (fun t : ℝ => 7*t/10); fun_prop

noncomputable def clamp (t : ℝ) : ℝ := max 0 (min t 1)

noncomputable def Bg (j : Fin 3) (z : Sig × (ℝ × ℝ)) : ℝ :=
  if j = z.1.1 then 0 else fc z.1.2 (clamp z.2.1)

lemma Bgm (j : Fin 3) : Measurable (Bg j) := by
  have h1 : Measurable (fun z : Sig × (ℝ × ℝ) => z.2.1) := measurable_fst.comp measurable_snd
  unfold Bg
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurable_fst (show MeasurableSet {s : Sig | j = s.1} from (Set.toFinite _).measurableSet)
  · have h2 : Measurable (fun p : Fin 4 × ℝ => fc p.1 p.2) :=
      measurable_from_prod_countable_right (fun c => (fc_cont c).measurable)
    have h4 : Measurable clamp := by unfold clamp; fun_prop
    have h3 : Measurable (fun z : Sig × (ℝ × ℝ) => (z.1.2, clamp z.2.1)) :=
      (measurable_snd.comp measurable_fst).prodMk (h4.comp h1)
    exact Measurable.comp (g := fun p : Fin 4 × ℝ => fc p.1 p.2)
      (f := fun z : Sig × (ℝ × ℝ) => (z.1.2, clamp z.2.1)) h2 h3

lemma Bg0 (j : Fin 3) (z : Sig × (ℝ × ℝ)) : 0 ≤ Bg j z := by
  unfold Bg; split
  · exact le_rfl
  · exact fc_nonneg _ (le_max_left _ _)

/-- The play, ties split evenly. -/
noncomputable def play : Play 2 Sig ℝ := mkPlay Bg Bgm Bg0

lemma clamp_eq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : clamp t = t := by
  unfold clamp; rw [min_eq_left ht.2.le, max_eq_right ht.1.le]

/-! ### Averages over the signal -/

lemma lint_σG (f : Sig → ℝ) (hf : ∀ s, 0 ≤ f s) :
    ∫⁻ s, ENNReal.ofReal (f s) ∂σG = ENNReal.ofReal (∑ s : Sig, wc s.2 / 3 * f s) := by
  have hw : ∀ s : Sig, 0 ≤ wc s.2 / 3 := fun s => by have := wc_pos s.2; positivity
  rw [σG, lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg
    (fun s _ => mul_nonneg (hw s) (hf s))]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [lintegral_smul_measure, lintegral_dirac, ENNReal.ofReal_mul (hw s), smul_eq_mul]

/-- `i` is left out with probability 1/3. -/
lemma sum_part (i : Fin 3) (α β : Fin 4 → ℝ) :
    ∑ s : Sig, wc s.2 / 3 * (if i = s.1 then α s.2 else β s.2)
      = ∑ c, wc c * (α c + 2 * β c) / 3 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  dsimp only
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

instance σG_prob : IsProbabilityMeasure σG := by
  refine ⟨?_⟩
  have h := lint_σG (fun _ => 1) (fun _ => zero_le_one)
  simp only [ENNReal.ofReal_one, lintegral_one, mul_one] at h
  rw [h, ← ENNReal.ofReal_one]
  congr 1
  have h2 := sum_part 0 (fun _ => 1) (fun _ => 1)
  simp only [ite_self, mul_one] at h2
  rw [h2, Fin.sum_univ_four]
  simp [wc]; norm_num

/-- Mean bid function of an active bidder. -/
noncomputable def Ef (t : ℝ) : ℝ := 467/480 * t + 91/160 * t^2

lemma sum_fc (t : ℝ) : ∑ c, wc c * fc c t = Ef t := by
  rw [Fin.sum_univ_four]; simp [wc, fc, f0, Ef]; ring

lemma sum_pay (i : Fin 3) (t : ℝ) :
    ∑ s : Sig, wc s.2 / 3 * (if i = s.1 then 0 else fc s.2 t) = 2/3 * Ef t := by
  rw [sum_part i (fun _ => 0) (fun c => fc c t), ← sum_fc, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun c _ => by ring)

lemma Ef_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Ef t := by unfold Ef; positivity

/-! ### The payoffs -/

/-- Values uniform on [1,2]. -/
noncomputable def v (t : ℝ) : ℝ := 1 + t

lemma values_v : Values v where
  meas := by unfold v; fun_prop
  pos t ht := by unfold v; linarith [ht.1]
  mono x _ y _ h := by unfold v; linarith
  int := ((show Continuous v by unfold v; fun_prop).integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set
    Ioo_subset_Icc_self

/-- Rivals' probability bound at the bid `d`, for each function. -/
lemma dev_prob (d : ℝ) (hd : 0 ≤ d) : ∃ x : Fin 4 → ℝ, (∀ c, 0 ≤ x c ∧ x c ≤ 1) ∧
    (∀ c, ∀ y ∈ Ioo (0:ℝ) 1, fc c y ≤ d → y ≤ x c) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, (1+t) * (∑ c, wc c * (x c ^ 2 + 2 * x c))
      - 3 * d - 2 * (13/480) * t - 2 * (69/160) * t^2 ≤ 0 := by
  have hlin : ∀ c : ℝ, 0 < c → ∀ y ∈ Ioo (0:ℝ) 1, c * y ≤ d → y ≤ min (d / c) 1 := by
    intro c hc y hy h
    refine le_min ?_ hy.2.le
    rw [le_div_iff₀ hc]; linarith
  have hmin : ∀ c : ℝ, 0 < c → 0 ≤ min (d / c) 1 ∧ min (d / c) 1 ≤ 1 := fun c hc =>
    ⟨le_min (div_nonneg hd hc.le) zero_le_one, min_le_right _ _⟩
  obtain ⟨s, hs0, hs1, hsd, hsx⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ f0 s ≤ d ∧
      (f0 s = d ∨ s = 1) := by
    by_cases h : f0 1 ≤ d
    · exact ⟨1, zero_le_one, le_rfl, h, Or.inr rfl⟩
    · have hm : d ∈ Icc (f0 0) (f0 1) := by
        refine ⟨?_, (not_le.1 h).le⟩
        simpa [f0] using hd
      have hc : Continuous f0 := by unfold f0; fun_prop
      obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hm
      exact ⟨s, hs.1, hs.2, e.le, Or.inl e⟩
  refine ⟨![s, min (d / (1/5)) 1, min (d / (2/5)) 1, min (d / (7/10)) 1], ?_, ?_, ?_⟩
  · intro c
    fin_cases c
    · exact ⟨hs0, hs1⟩
    · exact hmin _ (by norm_num)
    · exact hmin _ (by norm_num)
    · exact hmin _ (by norm_num)
  · intro c y hy h
    fin_cases c
    · change y ≤ s
      replace h : f0 y ≤ d := h
      rcases hsx with e | e
      · by_contra hcon
        have := fc_mono 0 hs0 (not_le.1 hcon)
        change f0 s < f0 y at this
        linarith
      · rw [e]; exact hy.2.le
    · change y ≤ min (d / (1/5)) 1
      replace h : y / 5 ≤ d := h
      exact hlin _ (by norm_num) y hy (by linarith)
    · change y ≤ min (d / (2/5)) 1
      replace h : 2 * y / 5 ≤ d := h
      exact hlin _ (by norm_num) y hy (by linarith)
    · change y ≤ min (d / (7/10)) 1
      replace h : 7 * y / 10 ≤ d := h
      exact hlin _ (by norm_num) y hy (by linarith)
  · intro t ht
    have e : (∑ c, wc c * ((![s, min (d / (1/5)) 1, min (d / (2/5)) 1, min (d / (7/10)) 1] c) ^ 2
          + 2 * (![s, min (d / (1/5)) 1, min (d / (2/5)) 1, min (d / (7/10)) 1] c)))
        = Gm s (min (d / (1/5)) 1) (min (d / (2/5)) 1) (min (d / (7/10)) 1) := by
      rw [Fin.sum_univ_four]; simp [wc, Gm]; ring
    rw [e]
    rcases hsx with h | h
    · have := core hs0 hs1 ht.1.le ht.2.le
      unfold gs at this
      rwa [h] at this
    · -- `d ≥ f0 1 = 17/10`
      have hd' : 17/10 ≤ d := by
        have : f0 1 = 17/10 := by norm_num [f0]
        rw [h] at hsd; linarith
      have m : ∀ c : ℝ, 0 < c → c ≤ 1 → min (d / c) 1 = 1 := fun c hc hc1 => by
        refine min_eq_right ?_
        rw [le_div_iff₀ hc]; linarith
      rw [m _ (by norm_num) (by norm_num), m _ (by norm_num) (by norm_num),
        m _ (by norm_num) (by norm_num), h]
      have e2 : Gm 1 1 1 1 = 3 := by norm_num [Gm]
      rw [e2]
      have h1 : 0 ≤ (1-t) * (3 - 2 * (13/480) - 2 * (69/160) * (1+t)) :=
        mul_nonneg (by linarith [ht.2]) (by linarith [ht.2])
      nlinarith

/-- **The play has no regret** (usual condition, any tie rule for the deviator). -/
theorem play_usual : play.Usual σG τ v := by
  intro i d hd G' hG'
  obtain ⟨P, hP⟩ : ∃ P : Play 2 Sig ℝ, P = play := ⟨_, rfl⟩
  rw [← hP]
  have hPB : ∀ j y, P.B j y = Bg j y := fun _ _ => by rw [hP]; rfl
  have hfull : ∀ ω, ∑ j, P.q j ω = 1 := fun ω => by
    rw [hP]; exact evenTie_sum (k := 2) (S := Sig) (R := ℝ) Bg ω
  obtain ⟨x, hx, hxd, hineq⟩ := dev_prob d hd
  have hBm : ∀ j s, Measurable (fun y : ℝ × ℝ => Bg j (s, y)) := fun j s =>
    (Bgm j).comp measurable_prodMk_left
  -- the deviator
  have hdev : ∀ t, G'.W σG τ i t ≤ ENNReal.ofReal (∑ c, wc c * (x c ^ 2 + 2 * x c) / 3) := by
    intro t
    set E : Set (Sig × (Fin 3 → ℝ × ℝ)) := {ω | ∀ j, j ≠ i → Bg j (ω.1, ω.2 j) ≤ d} with hE
    have hEm : MeasurableSet E := by
      rw [hE]; simp only [setOf_forall]
      exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
        measurableSet_le ((Bgm j).comp
          (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
          measurable_const))
    have h1 : G'.W σG τ i t ≤ μ σG τ 2 E := by
      rw [Play.W, ← lintegral_indicator_one hEm]
      refine lintegral_mono (fun ω => ?_)
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω, Pi.one_apply]
        refine ENNReal.ofReal_le_one.2 ?_
        exact (Finset.single_le_sum (fun j _ => G'.hq0 j _) (Finset.mem_univ i)).trans (G'.hq1 _)
      · rw [indicator_of_notMem hω]
        have hz : G'.q i (upd i t ω) = 0 := by
          by_contra hcon
          refine hω (fun j hj => ?_)
          have h2 := G'.hqw i _ hcon j
          have e1 : (upd i t ω).2 j = ω.2 j := by simp [upd, Function.update_of_ne hj]
          have e3 : G'.B j = Bg j := by rw [hG'.2 j hj]; rfl
          rw [hG'.1, e3, e1] at h2
          exact h2
        rw [hz, ENNReal.ofReal_zero]
    refine h1.trans ?_
    -- at each signal the rivals are independent
    have h2 : ∀ s : Sig, π τ 2 {y | ∀ j, j ≠ i → Bg j (s, y j) ≤ d}
        ≤ ENNReal.ofReal (if i = s.1 then x s.2 ^ 2 else x s.2) := by
      intro s
      have hsp := pi_split τ i (fun j _ => {y : ℝ × ℝ | Bg j (s, y) ≤ d})
        (fun j => measurableSet_le ((hBm j s).comp measurable_snd) measurable_const)
      simp only [mem_setOf_eq, lintegral_const, measure_univ, mul_one] at hsp
      change π τ 2 {y | ∀ j, j ≠ i → Bg j (s, y j) ≤ d} = _ at hsp
      rw [hsp]
      have hone : ∀ j, ν τ {y : ℝ × ℝ | Bg j (s, y) ≤ d}
          ≤ ENNReal.ofReal (if j = s.1 then 1 else x s.2) := by
        intro j
        split
        · rw [ENNReal.ofReal_one]; exact prob_le_one
        rename_i hj
        have e : ν τ {y : ℝ × ℝ | y.1 ∈ Iic (x s.2)} = ENNReal.ofReal (x s.2) := by
          rw [ν_fst τ measurableSet_Iic, τ_Iic2 (hx _).1 (hx _).2]
        rw [← e]
        refine measure_mono_ae ?_
        filter_upwards [ν_ae_fst τ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem] with y hy h
        change Bg j (s, y) ≤ d at h
        unfold Bg at h
        rw [if_neg hj] at h
        dsimp only at h
        rw [clamp_eq hy] at h
        exact hxd s.2 y.1 hy h
      refine le_trans (Finset.prod_le_prod' (g := fun l : Fin 2 =>
        ENNReal.ofReal (if i.succAbove l = s.1 then 1 else x s.2)) (fun l _ => hone _)) ?_
      rw [← ENNReal.ofReal_prod_of_nonneg (fun l _ => by
        split
        · exact zero_le_one
        · exact (hx _).1)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      rw [Fin.prod_univ_two]
      obtain ⟨l, c⟩ := s
      fin_cases i <;> fin_cases l <;> simp [Fin.succAbove, sq]
    have h3 : μ σG τ 2 E ≤ ∫⁻ s, ENNReal.ofReal (if i = s.1 then x s.2 ^ 2 else x s.2) ∂σG := by
      rw [μ, Measure.prod_apply hEm]
      exact lintegral_mono h2
    refine h3.trans (le_of_eq ?_)
    rw [lint_σG _ (fun s => by
      split
      · exact sq_nonneg _
      · exact (hx _).1), sum_part i (fun c => x c ^ 2) x]
  filter_upwards [τ_ae_mem] with t ht
  have hvt : 0 ≤ v t := by unfold v; linarith [ht.1]
  -- following: payment
  have hbid : ∀ (s : Sig) (u : ℝ), Bg i (s, (t, u)) = if i = s.1 then 0 else fc s.2 t := by
    intro s u
    unfold Bg
    split <;> simp [clamp_eq ht]
  have hbid0 : ∀ s : Sig, 0 ≤ (if i = s.1 then (0:ℝ) else fc s.2 t) := fun s => by
    split
    · exact le_rfl
    · exact fc_nonneg _ ht.1.le
  have hPay : P.Pay σG τ i t = ENNReal.ofReal (2/3 * Ef t) := by
    have h1 : P.Pay σG τ i t
        = ∫⁻ s, ENNReal.ofReal (if i = s.1 then 0 else fc s.2 t) ∂σG := by
      have hm : MeasurePreserving Prod.fst (μ σG τ 2) σG := measurePreserving_fst
      rw [← hm.lintegral_comp (measurable_of_finite (fun s : Sig =>
        ENNReal.ofReal (if i = s.1 then 0 else fc s.2 t))), Play.Pay]
      refine lintegral_congr (fun ω => congrArg ENNReal.ofReal ?_)
      have e : (upd i t ω).2 i = (t, (ω.2 i).2) := by simp [upd]
      rw [Play.b, hPB, e, hbid]
      rfl
    rw [h1, lint_σG _ hbid0, sum_pay]
  -- following: winning probability
  have hW : ENNReal.ofReal (2/3 * t) ≤ P.W σG τ i t := by
    set E : Set (Sig × (Fin 3 → ℝ × ℝ)) := {ω | i ≠ ω.1.1 ∧
      ∀ j, j ≠ i → j ≠ ω.1.1 → (ω.2 j).1 ∈ Ioo 0 t} with hE
    have hEs : ∀ s : Sig, Prod.mk s ⁻¹' E = {y | i ≠ s.1 ∧
        ∀ j, j ≠ i → y j ∈ {z : ℝ × ℝ | j ≠ s.1 → z.1 ∈ Ioo 0 t}} := fun s => rfl
    have hS : ∀ (s : Sig) (j : Fin 3),
        MeasurableSet {z : ℝ × ℝ | j ≠ s.1 → z.1 ∈ Ioo 0 t} := by
      intro s j
      by_cases h : j = s.1
      · have : {z : ℝ × ℝ | j ≠ s.1 → z.1 ∈ Ioo 0 t} = univ := by ext z; simp [h]
        rw [this]; exact MeasurableSet.univ
      · have : {z : ℝ × ℝ | j ≠ s.1 → z.1 ∈ Ioo 0 t} = Prod.fst ⁻¹' Ioo 0 t := by
          ext z; simp [h]
        rw [this]; exact measurableSet_Ioo.preimage measurable_fst
    have hEm : MeasurableSet E := by
      have : E = ⋃ s : Sig, ({s} : Set Sig) ×ˢ (Prod.mk s ⁻¹' E) := by
        ext ω; obtain ⟨s, y⟩ := ω; simp
      rw [this]
      refine MeasurableSet.iUnion (fun s => (measurableSet_singleton s).prod ?_)
      have e : Prod.mk s ⁻¹' E = {y : Fin 3 → ℝ × ℝ | i ≠ s.1} ∩
          ⋂ j, ⋂ (_ : j ≠ i), (fun y => y j) ⁻¹' {z : ℝ × ℝ | j ≠ s.1 → z.1 ∈ Ioo 0 t} := by
        rw [hEs]; ext y; simp
      rw [e]
      exact (MeasurableSet.const _).inter (MeasurableSet.iInter (fun j => MeasurableSet.iInter
        (fun _ => (hS s j).preimage (measurable_pi_apply j))))
    have h1 : μ σG τ 2 E ≤ P.W σG τ i t := by
      rw [Play.W, ← lintegral_indicator_one hEm]
      refine lintegral_mono (fun ω => ?_)
      by_cases hω : ω ∈ E
      swap
      · rw [indicator_of_notMem hω]; exact zero_le
      rw [indicator_of_mem hω, Pi.one_apply]
      obtain ⟨hi, hrest⟩ := hω
      have hz : ∀ j, j ≠ i → P.q j (upd i t ω) = 0 := by
        intro j hj
        by_contra hcon
        have h2 := P.hqw j _ hcon i
        have e1 : (upd i t ω).2 j = ω.2 j := by simp [upd, Function.update_of_ne hj]
        have e2 : (upd i t ω).2 i = (t, (ω.2 i).2) := by simp [upd]
        have e4 : (upd i t ω).1 = ω.1 := rfl
        rw [hPB, hPB, e1, e2, e4, hbid, if_neg hi] at h2
        have hpos : 0 < fc ω.1.2 t := by
          have := fc_mono ω.1.2 le_rfl ht.1
          rwa [fc_zero] at this
        unfold Bg at h2
        split at h2
        · linarith
        rename_i hj1
        have hm := hrest j hj hj1
        dsimp only at h2
        rw [clamp_eq ⟨hm.1, hm.2.trans ht.2⟩] at h2
        exact absurd h2 (not_le.2 (fc_mono _ hm.1.le hm.2))
      have hq : P.q i (upd i t ω) = 1 := by
        rw [← hfull (upd i t ω)]
        exact (Finset.sum_eq_single i (fun j _ hj => hz j hj)
          (fun h => absurd (Finset.mem_univ i) h)).symm
      rw [hq, ENNReal.ofReal_one]
    refine le_trans ?_ h1
    have h2 : ∀ s : Sig, ENNReal.ofReal (if i = s.1 then 0 else t)
        ≤ π τ 2 (Prod.mk s ⁻¹' E) := by
      intro s
      by_cases hi : i = s.1
      · rw [if_pos hi, ENNReal.ofReal_zero]; exact zero_le
      rw [if_neg hi]
      have hsp := pi_split τ i (fun j _ => {z : ℝ × ℝ | j ≠ s.1 → z.1 ∈ Ioo 0 t})
        (fun j => (hS s j).preimage measurable_snd)
      simp only [lintegral_const, measure_univ, mul_one] at hsp
      have e : Prod.mk s ⁻¹' E
          = {y | ∀ j, j ≠ i → y j ∈ {z : ℝ × ℝ | j ≠ s.1 → z.1 ∈ Ioo 0 t}} := by
        rw [hEs]; ext y; exact and_iff_right hi
      rw [e, hsp]
      have hone : ∀ j, ν τ {z : ℝ × ℝ | j ≠ s.1 → z.1 ∈ Ioo 0 t}
          = ENNReal.ofReal (if j = s.1 then 1 else t) := by
        intro j
        split
        · rename_i hj
          have : {z : ℝ × ℝ | j ≠ s.1 → z.1 ∈ Ioo 0 t} = univ := by
            ext z; simp [hj]
          rw [this, measure_univ, ENNReal.ofReal_one]
        · rename_i hj
          have : {z : ℝ × ℝ | j ≠ s.1 → z.1 ∈ Ioo 0 t} = {z | z.1 ∈ Ioo 0 t} := by
            ext z; simp [hj]
          rw [this, ν_fst τ measurableSet_Ioo, τ, Measure.restrict_apply measurableSet_Ioo,
            inter_eq_left.2 (Ioo_subset_Ioo le_rfl ht.2.le), Real.volume_Ioo, sub_zero]
      simp only [hone]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun l _ => by
        split
        · exact zero_le_one
        · exact ht.1.le)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      rw [Fin.prod_univ_two]
      obtain ⟨l, c⟩ := s
      fin_cases i <;> fin_cases l <;> simp [Fin.succAbove] at hi ⊢
    have h3 : ∫⁻ s, ENNReal.ofReal (if i = s.1 then 0 else t) ∂σG ≤ μ σG τ 2 E := by
      rw [μ, Measure.prod_apply hEm]
      exact lintegral_mono h2
    refine le_trans (le_of_eq ?_) h3
    rw [lint_σG _ (fun s => by
      split
      · exact le_rfl
      · exact ht.1.le), sum_part i (fun _ => 0) (fun _ => t), Fin.sum_univ_four]
    congr 1
    simp [wc]; ring
  -- the comparison
  have hfin : v t * (∑ c, wc c * (x c ^ 2 + 2 * x c) / 3) + 2/3 * Ef t
      ≤ v t * (2/3 * t) + d := by
    have h := hineq t ht
    have e : ∑ c, wc c * (x c ^ 2 + 2 * x c) / 3 = (∑ c, wc c * (x c ^ 2 + 2 * x c)) / 3 :=
      (Finset.sum_div _ _ _).symm
    rw [e]; unfold v Ef; nlinarith
  have hS : 0 ≤ ∑ c, wc c * (x c ^ 2 + 2 * x c) / 3 := Finset.sum_nonneg (fun c _ => by
    have := wc_pos c
    have := (hx c).1
    positivity)
  have hE := Ef_nonneg ht.1.le
  have h := ENNReal.ofReal_le_ofReal hfin
  rw [ENNReal.ofReal_add (mul_nonneg hvt hS) (by positivity),
    ENNReal.ofReal_add (mul_nonneg hvt (by linarith [ht.1])) hd,
    ENNReal.ofReal_mul hvt, ENNReal.ofReal_mul hvt] at h
  rw [hPay]
  exact le_trans (add_le_add_left (mul_le_mul_right (hdev t) _) _)
    (h.trans (add_le_add_left (mul_le_mul_right hW _) _))

/-! ### Revenue and efficiency -/

lemma int_tau_poly (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∫⁻ t, ENNReal.ofReal (p * t + q * t^2) ∂τ = ENNReal.ofReal (p/2 + q/3) := by
  have hc : Continuous (fun t : ℝ => p * t + q * t^2) := by fun_prop
  have hi : Integrable (fun t : ℝ => p * t + q * t^2) τ := by
    unfold τ
    exact (hc.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [τ, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add ((by fun_prop : Continuous (fun t : ℝ => p * t)).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun t : ℝ => q * t^2)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num; ring
  · filter_upwards [τ_ae_mem] with t ht
    have := ht.1
    simp only [Pi.zero_apply]; positivity

/-- **Revenue** of the play: 649/480. -/
theorem revenue : ∫ ω, ∑ i, play.b i ω ∂(μ σG τ 2) = 649/480 := by
  have hb0 : ∀ i ω, 0 ≤ play.b i ω := fun i ω => Bg0 _ _
  have hm : ∀ i, Measurable (play.b i) := fun i => play.bm i
  have h1 : ∀ i : Fin 3, ∫⁻ ω, ENNReal.ofReal (play.b i ω) ∂(μ σG τ 2)
      = ENNReal.ofReal (649/1440) := by
    intro i
    have hf : Measurable (fun p : Sig × (ℝ × ℝ) => ENNReal.ofReal (Bg i p)) :=
      (Bgm i).ennreal_ofReal
    change ∫⁻ ω, ENNReal.ofReal (Bg i (ω.1, ω.2 i)) ∂(μ σG τ 2) = _
    rw [lint_marg σG τ i _ hf, lintegral_lintegral_swap hf.aemeasurable]
    have h2 : ∀ᵐ y ∂(ν τ), ∫⁻ s, ENNReal.ofReal (Bg i (s, y)) ∂σG
        = ENNReal.ofReal (2/3 * Ef y.1) := by
      filter_upwards [ν_ae_fst τ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem] with y hy
      have e : ∀ s : Sig, Bg i (s, y) = if i = s.1 then 0 else fc s.2 y.1 := fun s => by
        unfold Bg; split <;> simp [clamp_eq hy]
      simp only [e]
      rw [lint_σG _ (fun s => by
        split
        · exact le_rfl
        · exact fc_nonneg _ hy.1.le), sum_pay]
    rw [lintegral_congr_ae h2]
    have h3 : MeasurePreserving Prod.fst (ν τ) τ := by unfold ν; exact measurePreserving_fst
    have hg : Measurable (fun t => ENNReal.ofReal (2/3 * Ef t)) :=
      (show Continuous (fun t => 2/3 * Ef t) by unfold Ef; fun_prop).measurable.ennreal_ofReal
    rw [h3.lintegral_comp hg]
    have e : ∀ t : ℝ, 2/3 * Ef t = (2/3 * (467/480)) * t + (2/3 * (91/160)) * t^2 := fun t => by
      unfold Ef; ring
    simp only [e]
    rw [int_tau_poly _ _ (by norm_num) (by norm_num)]
    norm_num
  have hsm : Measurable (fun ω => ∑ i, play.b i ω) := Finset.measurable_fun_sum _ (fun i _ => hm i)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun ω => Finset.sum_nonneg (fun i _ => hb0 i ω)))
    hsm.aestronglyMeasurable]
  have : ∫⁻ ω, ENNReal.ofReal (∑ i, play.b i ω) ∂(μ σG τ 2) = ENNReal.ofReal (649/480) := by
    simp only [ENNReal.ofReal_sum_of_nonneg (fun i _ => hb0 i _)]
    rw [lintegral_finsetSum _ (fun i _ => (hm i).ennreal_ofReal)]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    norm_num
  rw [this, ENNReal.toReal_ofReal (by norm_num)]

lemma beta_v (t : ℝ) : beta v 2 t = t^2 + 2/3 * t^3 := by
  have : ∀ r : ℝ, ((2:ℕ):ℝ) * r^(2-1) * v r = 2 * r + 2 * r^2 := fun r => by
    unfold v; push_cast; ring
  unfold beta
  simp only [this]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun r : ℝ => 2 * r)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun r : ℝ => 2 * r^2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  norm_num; ring

/-- **Revenue of the usual equilibrium**: 3/2. -/
theorem revenue_usual {S R : Type*} [MeasurableSpace S] [MeasurableSpace R] (σ : Measure S)
    (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ] :
    ∫ ω, ∑ i, (usualPlay 2 S R v values_v one_le_two).b i ω ∂(μ σ ρ 2) = 3/2 := by
  set U := usualPlay 2 S R v values_v one_le_two with hU
  have hb0 : ∀ i ω, 0 ≤ U.b i ω := fun i ω => U.hB0 _ _
  have hm : ∀ i, Measurable (U.b i) := fun i => U.bm i
  have h1 : ∀ i : Fin 3, ∫⁻ ω, ENNReal.ofReal (U.b i ω) ∂(μ σ ρ 2) = ENNReal.ofReal (1/2) := by
    intro i
    have hf : Measurable (fun p : S × (ℝ × R) => ENNReal.ofReal (cbeta v 2 p.2.1)) :=
      ((cbeta_cont values_v).measurable.comp
        (measurable_fst.comp measurable_snd)).ennreal_ofReal
    change ∫⁻ ω, ENNReal.ofReal (cbeta v 2 (ω.2 i).1) ∂(μ σ ρ 2) = _
    rw [lint_marg σ ρ i _ hf]
    have h3 : MeasurePreserving Prod.fst (ν ρ) τ := by unfold ν; exact measurePreserving_fst
    have hg : Measurable (fun t => ENNReal.ofReal (cbeta v 2 t)) :=
      (cbeta_cont values_v).measurable.ennreal_ofReal
    simp only [h3.lintegral_comp hg, lintegral_const, measure_univ, mul_one]
    have e : ∫⁻ t, ENNReal.ofReal (cbeta v 2 t) ∂τ
        = ∫⁻ t, ENNReal.ofReal (t^2 + 2/3 * t^3) ∂τ := by
      refine lintegral_congr_ae ?_
      filter_upwards [τ_ae_mem] with t ht
      rw [cbeta_eq values_v ht, beta_v]
    have hc : Continuous (fun t : ℝ => t^2 + 2/3 * t^3) := by fun_prop
    have hi : Integrable (fun t : ℝ => t^2 + 2/3 * t^3) τ := by
      unfold τ
      exact (hc.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
    rw [e, ← ofReal_integral_eq_lintegral_ofReal hi]
    · congr 1
      rw [τ, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_add ((by fun_prop : Continuous (fun t : ℝ => t^2)).intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun t : ℝ => 2/3 * t^3)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
      norm_num
    · filter_upwards [τ_ae_mem] with t ht
      have := ht.1
      simp only [Pi.zero_apply]; positivity
  have hsm : Measurable (fun ω => ∑ i, U.b i ω) := Finset.measurable_fun_sum _ (fun i _ => hm i)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun ω => Finset.sum_nonneg (fun i _ => hb0 i ω)))
    hsm.aestronglyMeasurable]
  have : ∫⁻ ω, ENNReal.ofReal (∑ i, U.b i ω) ∂(μ σ ρ 2) = ENNReal.ofReal (3/2) := by
    simp only [ENNReal.ofReal_sum_of_nonneg (fun i _ => hb0 i _)]
    rw [lintegral_finsetSum _ (fun i _ => (hm i).ennreal_ofReal)]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    norm_num
  rw [this, ENNReal.toReal_ofReal (by norm_num)]

/-- Bidder `i` has the strictly highest type. -/
def Top (i : Fin 3) : Set (Fin 3 → ℝ × ℝ) := {y | ∀ j, j ≠ i → (y j).1 < (y i).1}

/-- **The highest type loses with probability 1/3.** -/
theorem highest_loses : ∑ i, ∫ ω, {ω : Sig × (Fin 3 → ℝ × ℝ) | ω.2 ∈ Top i}.indicator
    (fun ω => 1 - play.q i ω) ω ∂(μ σG τ 2) = 1/3 := by
  have hTm : ∀ i, MeasurableSet (Top i) := fun i => by
    unfold Top; simp only [setOf_forall]
    exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
      measurableSet_lt (measurable_fst.comp (measurable_pi_apply j))
        (measurable_fst.comp (measurable_pi_apply i))))
  have hgood : ∀ᵐ ω ∂(μ σG τ 2), (∀ j, (ω.2 j).1 ∈ Ioo (0:ℝ) 1) ∧
      (∀ i j : Fin 3, i ≠ j → (ω.2 i).1 ≠ (ω.2 j).1) := by
    have h : ∀ᵐ y ∂(π τ 2), (∀ j, (y j).1 ∈ Ioo (0:ℝ) 1) ∧
        (∀ i j : Fin 3, i ≠ j → (y i).1 ≠ (y j).1) := by
      refine (π_types τ).and ?_
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact Eventually.of_forall (fun _ h => absurd hij h)
      have hs : MeasurableSet {y : Fin 3 → ℝ × ℝ | (y i).1 = (y j).1} :=
        measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i))
          (measurable_fst.comp (measurable_pi_apply j))
      have h0 : π τ 2 {y | (y i).1 = (y j).1} = 0 := by
        have hsp := pi_split τ i (fun l z => if l = j then {w : ℝ × ℝ | w.1 = z.1} else univ)
          (fun l => by
            by_cases h : l = j
            · simp only [h, if_true]
              exact measurableSet_eq_fun (measurable_fst.comp measurable_snd)
                (measurable_fst.comp measurable_fst)
            · simp only [h, if_false]; exact MeasurableSet.univ)
        have e : {y : Fin (2+1) → ℝ × ℝ | ∀ l, l ≠ i → y l ∈ (if l = j then
            {w : ℝ × ℝ | w.1 = (y i).1} else univ)} = {y | (y i).1 = (y j).1} := by
          ext y
          simp only [mem_setOf_eq]
          refine ⟨fun h => ?_, fun h l _ => ?_⟩
          · have := h j (Ne.symm hij)
            rw [if_pos rfl] at this
            exact this.symm
          · split
            · rename_i hl; rw [hl]; exact h.symm
            · exact mem_univ _
        rw [e] at hsp
        rw [hsp]
        refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall (fun z => ?_))
        obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
        refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
        rw [hl, if_pos rfl]
        have : {w : ℝ × ℝ | w.1 = z.1} = {w | w.1 ∈ ({z.1} : Set ℝ)} := rfl
        rw [this, ν_fst τ (measurableSet_singleton _), measure_singleton]
      have : ∀ᵐ y ∂(π τ 2), (y i).1 ≠ (y j).1 := by
        rw [ae_iff]; simpa using h0
      exact this.mono (fun y h _ => h)
    exact (Measure.quasiMeasurePreserving_snd (μ := σG) (ν := π τ 2)).ae h
  -- the highest type loses exactly when it is left out
  have hq : ∀ i, ∀ᵐ ω ∂(μ σG τ 2),
      {ω : Sig × (Fin 3 → ℝ × ℝ) | ω.2 ∈ Top i}.indicator (fun ω => 1 - play.q i ω) ω
        = (({i} : Set (Fin 3)) ×ˢ (univ : Set (Fin 4)) ×ˢ Top i |> fun _ =>
          {ω : Sig × (Fin 3 → ℝ × ℝ) | ω.1.1 = i ∧ ω.2 ∈ Top i}.indicator
            (fun _ => (1:ℝ)) ω) := by
    intro i
    filter_upwards [hgood] with ω hω
    by_cases hT : ω.2 ∈ Top i
    swap
    · rw [indicator_of_notMem (by exact hT), indicator_of_notMem (fun h : ω ∈ {ω : Sig × (Fin 3 → ℝ × ℝ) | ω.1.1 = i ∧ ω.2 ∈ Top i} => hT h.2)]
    have hbB : ∀ j, Bg j (ω.1, ω.2 j) = if j = ω.1.1 then 0 else fc ω.1.2 (ω.2 j).1 := fun j => by
      unfold Bg; split <;> simp [clamp_eq (hω.1 j)]
    have hfull : ∑ j, play.q j ω = 1 := evenTie_sum (k := 2) (S := Sig) (R := ℝ) Bg ω
    have hpos : ∀ j, 0 < fc ω.1.2 (ω.2 j).1 := fun j => by
      have := fc_mono ω.1.2 le_rfl (hω.1 j).1
      rwa [fc_zero] at this
    have hmem : ω ∈ {ω : Sig × (Fin 3 → ℝ × ℝ) | ω.2 ∈ Top i} := hT
    rw [indicator_of_mem hmem]
    by_cases hl : ω.1.1 = i
    · have hq0 : play.q i ω = 0 := by
        by_contra hcon
        obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := by
          have : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i := by decide
          exact this i
        have h2 := play.hqw i ω hcon j
        change Bg j (ω.1, ω.2 j) ≤ Bg i (ω.1, ω.2 i) at h2
        rw [hbB, hbB, if_pos hl.symm, if_neg (hl ▸ hj)] at h2
        linarith [hpos j]
      rw [hq0, sub_zero, indicator_of_mem (show ω ∈ {ω : Sig × (Fin 3 → ℝ × ℝ) |
        ω.1.1 = i ∧ ω.2 ∈ Top i} from ⟨hl, hT⟩)]
    · have hq1 : play.q i ω = 1 := by
        have hz : ∀ j, j ≠ i → play.q j ω = 0 := by
          intro j hj
          by_contra hcon
          have h2 := play.hqw j ω hcon i
          change Bg i (ω.1, ω.2 i) ≤ Bg j (ω.1, ω.2 j) at h2
          rw [hbB, hbB, if_neg (Ne.symm hl)] at h2
          split at h2
          · linarith [hpos i]
          exact absurd h2 (not_le.2 (fc_mono _ (hω.1 j).1.le (hT j hj)))
        rw [← hfull]
        exact (Finset.sum_eq_single i (fun j _ hj => hz j hj)
          (fun h => absurd (Finset.mem_univ i) h)).symm
      rw [hq1, sub_self, indicator_of_notMem (fun h : ω ∈ {ω : Sig × (Fin 3 → ℝ × ℝ) | ω.1.1 = i ∧ ω.2 ∈ Top i} => hl h.1)]
  have hsm : ∀ i, MeasurableSet {ω : Sig × (Fin 3 → ℝ × ℝ) | ω.1.1 = i ∧ ω.2 ∈ Top i} :=
    fun i => (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).inter
      (measurable_snd (hTm i))
  have hval : ∀ i, ∫ ω, {ω : Sig × (Fin 3 → ℝ × ℝ) | ω.2 ∈ Top i}.indicator
      (fun ω => 1 - play.q i ω) ω ∂(μ σG τ 2) = 1/3 * (π τ 2).real (Top i) := by
    intro i
    rw [integral_congr_ae (hq i)]
    dsimp only
    rw [integral_indicator_const _ (hsm i), smul_eq_mul, mul_one]
    have e : {ω : Sig × (Fin 3 → ℝ × ℝ) | ω.1.1 = i ∧ ω.2 ∈ Top i}
        = {s : Sig | s.1 = i} ×ˢ Top i := rfl
    have hs : σG {s : Sig | s.1 = i} = ENNReal.ofReal (1/3) := by
      have hm : MeasurableSet {s : Sig | s.1 = i} := (Set.toFinite _).measurableSet
      have h := lint_σG (fun s => if i = s.1 then 1 else 0) (fun s => by split <;> norm_num)
      rw [sum_part i (fun _ => 1) (fun _ => 0), Fin.sum_univ_four] at h
      have e2 : ∫⁻ s, ENNReal.ofReal (if i = s.1 then 1 else 0) ∂σG = σG {s : Sig | s.1 = i} := by
        rw [← lintegral_indicator_one hm]
        refine lintegral_congr (fun s => ?_)
        by_cases h : s.1 = i
        · rw [if_pos h.symm, indicator_of_mem (show s ∈ {s : Sig | s.1 = i} from h),
            ENNReal.ofReal_one, Pi.one_apply]
        · rw [if_neg (Ne.symm h), indicator_of_notMem (show s ∉ {s : Sig | s.1 = i} from h),
            ENNReal.ofReal_zero]
      rw [← e2, h]; congr 1; simp [wc]; norm_num
    rw [e, μ, measureReal_prod_prod, Measure.real, hs, ENNReal.toReal_ofReal (by norm_num)]
  simp only [hval, ← Finset.mul_sum]
  have h1 : ∑ i, (π τ 2).real (Top i) = 1 := by
    have hdisj : Pairwise (Function.onFun Disjoint Top) := fun i j hij => by
      refine Set.disjoint_left.2 (fun y hi hj => ?_)
      exact lt_asymm (hi j (Ne.symm hij)) (hj i hij)
    have h := measureReal_iUnion_fintype (μ := π τ 2) hdisj hTm
    rw [← h]
    have : π τ 2 (⋃ i, Top i) = 1 := by
      have : ∀ᵐ y ∂(π τ 2), y ∈ ⋃ i, Top i := by
        have h2 : ∀ᵐ y ∂(π τ 2), ∀ i j : Fin 3, i ≠ j → (y i).1 ≠ (y j).1 := by
          have h3 : ∀ᵐ ω ∂(μ σG τ 2), ∀ i j : Fin 3, i ≠ j → (ω.2 i).1 ≠ (ω.2 j).1 :=
            hgood.mono (fun ω h => h.2)
          rw [μ] at h3
          have h4 := Measure.ae_ae_of_ae_prod h3
          exact h4.exists.elim (fun _ h => h)
        filter_upwards [h2] with y hy
        obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => (y i).1)
          Finset.univ_nonempty
        exact mem_iUnion.2 ⟨i, fun j hj => lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hy j i hj)⟩
      rw [← measure_univ (μ := π τ 2)]
      exact measure_congr (eventuallyEq_univ.2 this)
    rw [Measure.real, this, ENNReal.toReal_one]
  rw [h1, mul_one]

end G
end AP
