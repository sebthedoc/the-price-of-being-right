import Mathlib

/-!
# A distance bound in regret for the all-pay auction, without symmetry

`k+1` bidders (`N = k+1`, `k ≥ 1`), types uniform on (0,1), value `v t`, any common signal, own
randomness and tie rule, at most one winner.  Regret `r i t ≥ 0` only against the one bid `β(t)`
of the own type (`Play.NoRegretR`), `rho = Σ_i ∫ r_i/v`.  Main results: `lemmaA`, `master`,
`theorem1`, `theorem2`, `overbid`, `theorem2_bid`, `rho_zero`, `uniform_eps`, `uniform_two`,
`uniform_three`, `usual_instance`, `sharp`, `no_square_bound`.
The first part (model and uniqueness, `allpay_unique`) is copied from the earlier uniqueness file.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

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

/-! ## uniqueness when `v(t)/t` is nondecreasing -/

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
end AP

namespace AP

/-! # A distance bound in regret -/

/-! ## the one-state inequality (elementary proof) -/

noncomputable def psi (a : ℝ) : ℝ := 1 - Real.exp (-|a|)

lemma psi_nonneg (a : ℝ) : 0 ≤ psi a := by
  have : Real.exp (-|a|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg a))
  unfold psi; linarith

lemma psi_mono {a b : ℝ} (h : |a| ≤ |b|) : psi a ≤ psi b := by
  have := Real.exp_le_exp.2 (neg_le_neg h)
  unfold psi; linarith

lemma psi_le_abs (a : ℝ) : psi a ≤ |a| := by
  have := Real.add_one_le_exp (-|a|)
  unfold psi; linarith

lemma phi_ge (z : ℝ) : psi z ^ 2 / 2 ≤ Real.exp z - 1 - z := by
  rcases le_total 0 z with hz | hz
  · have h1 := Real.quadratic_le_exp_of_nonneg hz
    have h2 := psi_le_abs z
    rw [abs_of_nonneg hz] at h2
    have h3 := pow_le_pow_left₀ (psi_nonneg z) h2 2
    linarith
  · have hα : 0 ≤ -z := neg_nonneg.2 hz
    have hx : 0 ≤ Real.exp (-z) - 1 := sub_nonneg.2 (Real.one_le_exp hα)
    have h := Real.le_log_one_add_of_nonneg hx
    rw [add_sub_cancel, Real.log_exp] at h
    have he : psi z = 1 - Real.exp z := by
      unfold psi; rw [abs_of_nonpos hz, neg_neg]
    set q := 1 - Real.exp z with hq
    have hez : Real.exp z = 1 - q := by rw [hq]; ring
    have h1q : 0 < 1 - q := by rw [← hez]; exact Real.exp_pos _
    have hq0 : 0 ≤ q := by rw [← he]; exact psi_nonneg z
    have e : 2 * (Real.exp (-z) - 1) / (Real.exp (-z) - 1 + 2) = 2 * q / (2 - q) := by
      rw [Real.exp_neg, hez]
      have : (1 - q)⁻¹ - 1 + 2 ≠ 0 := by
        have := inv_pos.2 h1q; linarith
      have h2q : 2 - q ≠ 0 := by linarith
      field_simp
      ring_nf
      rw [show q * (2 - q)⁻¹ * 2 - q ^ 2 * (2 - q)⁻¹ = q * ((2 - q) * (2 - q)⁻¹) by ring,
        mul_inv_cancel₀ h2q, mul_one]
    rw [e, div_le_iff₀ (by linarith)] at h
    have h2 : q + q^2/2 ≤ -z := by
      have : 0 ≤ q^3 := pow_nonneg hq0 3
      nlinarith
    rw [he]
    linarith

lemma cauchy_two {n X Y : ℝ} (hn : 1 < n) :
    (X + Y)^2 ≤ n * X^2 + n / (n-1) * Y^2 := by
  have h1 : 0 < n - 1 := by linarith
  have e : n * X^2 + n / (n-1) * Y^2 - (X+Y)^2 = ((n-1) * X - Y)^2 / (n-1) := by
    field_simp; ring
  have : 0 ≤ ((n-1) * X - Y)^2 / (n-1) := div_nonneg (sq_nonneg _) h1.le
  linarith

/-- The inequality in two real variables to which the inequality reduces. -/
lemma two_var {n : ℝ} (hn : 1 ≤ n) (a s : ℝ) :
    psi a ^ 2 / 2 ≤ (Real.exp s - 1 - s)
      + n * (Real.exp (a + (n-1)/n * s) - 1 - (a + (n-1)/n * s)) := by
  set κ := (n-1)/n with hκ
  set w := a + κ * s with hw
  have hn0 : 0 < n := by linarith
  have hφ : ∀ z : ℝ, 0 ≤ Real.exp z - 1 - z := fun z => by
    have := Real.add_one_le_exp z; linarith
  have hsq : ∀ {a b : ℝ}, |a| ≤ |b| → psi a ^ 2 / 2 ≤ Real.exp b - 1 - b := fun {a b} h =>
    le_trans (by have := pow_le_pow_left₀ (psi_nonneg a) (psi_mono h) 2; linarith) (phi_ge b)
  have hnw : Real.exp w - 1 - w ≤ n * (Real.exp w - 1 - w) := le_mul_of_one_le_left (hφ w) hn
  have hnw0 : 0 ≤ n * (Real.exp w - 1 - w) := mul_nonneg hn0.le (hφ w)
  have hs0 := hφ s
  rcases eq_or_lt_of_le hn with h1 | h1
  · have hk0 : κ = 0 := by rw [hκ, ← h1]; simp
    have : w = a := by rw [hw, hk0]; ring
    have h2 := hsq (le_refl |a|)
    rw [this] at hnw ⊢ hnw0
    linarith
  have hκ0 : 0 < κ := div_pos (by linarith) hn0
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hn0]; linarith
  have hfin : ∀ {X Y : ℝ}, 0 ≤ X → 0 ≤ Y → psi a ≤ X + Y →
      psi a ^ 2 / 2 ≤ n * (X^2/2) + Y^2/(2*κ) := by
    intro X Y hX hY h
    have h2 := pow_le_pow_left₀ (psi_nonneg a) h 2
    have h3 := cauchy_two (n := n) (X := X) (Y := Y) h1
    have e : Y^2/(2*κ) = n/(n-1) * Y^2 / 2 := by
      have : n - 1 ≠ 0 := by linarith
      rw [hκ]; field_simp
    rw [e]; linarith
  rcases le_total 0 a with ha | ha
  · rcases le_total 0 s with hs | hs
    · have : a ≤ w := by have := mul_nonneg hκ0.le hs; linarith
      have := hsq (a := a) (b := w) (by rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans this)]; exact this)
      linarith
    set p := -s with hp
    have hp0 : 0 ≤ p := by linarith
    have hsp : s = -p := by rw [hp, neg_neg]
    set u := κ * p with hu
    have hu0 : 0 ≤ u := mul_nonneg hκ0.le hp0
    have hau : a = w + u := by rw [hw, hu, hsp]; ring
    have hup : u ≤ p := mul_le_of_le_one_left hp0 hκ1
    rcases lt_or_ge w 0 with hw0 | hw0
    · have := hsq (a := a) (b := s) (by rw [abs_of_nonneg ha, abs_of_nonpos hs]; linarith)
      linarith
    -- convexity: phi(-u) ≤ κ phi(-p)
    have hconv : Real.exp (-u) ≤ κ * Real.exp (-p) + (1-κ) := by
      have h := convexOn_exp.2 (mem_univ (-p)) (mem_univ (0:ℝ)) hκ0.le (sub_nonneg.2 hκ1)
        (by ring : κ + (1-κ) = 1)
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
      rwa [show -u = κ * -p by rw [hu]; ring]
    have hq := phi_ge (-u)
    have hqe : psi (-u) = 1 - Real.exp (-u) := by
      unfold psi; rw [abs_neg, abs_of_nonneg hu0]
    set q := psi (-u) with hqdef
    have hq0 : 0 ≤ q := psi_nonneg _
    have hφs : q^2/(2*κ) ≤ Real.exp s - 1 - s := by
      rw [div_le_iff₀ (by positivity), hsp]
      have : Real.exp (-u) - 1 - -u ≤ κ * (Real.exp (-p) - 1 - -p) := by
        rw [hu] at hconv ⊢; linarith
      nlinarith
    have hφw : w^2/2 ≤ Real.exp w - 1 - w := by
      have := Real.quadratic_le_exp_of_nonneg hw0; linarith
    have hψ : psi a ≤ w + q := by
      have e : psi a = 1 - Real.exp (-w) * Real.exp (-u) := by
        unfold psi; rw [abs_of_nonneg ha, ← Real.exp_add, hau]; ring_nf
      have h1 := Real.add_one_le_exp (-w)
      have h2 := Real.exp_pos (-u)
      have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h4 := mul_le_mul_of_nonneg_right h1 h2.le
      have h5 := mul_le_mul_of_nonneg_left h3 hw0
      rw [e, hqe]; linarith
    have := hfin hw0 hq0 hψ
    have := mul_le_mul_of_nonneg_left hφw hn0.le
    linarith
  · rcases le_total s 0 with hs | hs
    · have : w ≤ a := by have := mul_nonpos_of_nonneg_of_nonpos hκ0.le hs; linarith
      have := hsq (a := a) (b := w) (by rw [abs_of_nonpos ha, abs_of_nonpos (this.trans ha)]; linarith)
      linarith
    have hks : κ * s ≤ s := mul_le_of_le_one_left hs hκ1
    rcases lt_or_ge 0 w with hw0 | hw0
    · have := hsq (a := a) (b := s) (by rw [abs_of_nonpos ha, abs_of_nonneg hs]; linarith)
      linarith
    set u := κ * s with hu
    set t := -w with ht
    have hu0 : 0 ≤ u := mul_nonneg hκ0.le hs
    have ht0 : 0 ≤ t := by linarith
    have hat : -a = t + u := by rw [ht, hw]; ring
    have hqu : psi u = 1 - Real.exp (-u) := by unfold psi; rw [abs_of_nonneg hu0]
    have hqt : psi t = 1 - Real.exp (-t) := by unfold psi; rw [abs_of_nonneg ht0]
    have hφw : psi t ^ 2/2 ≤ Real.exp w - 1 - w :=
      hsq (by rw [abs_of_nonneg ht0, abs_of_nonpos hw0])
    have hφs : psi u ^2/(2*κ) ≤ Real.exp s - 1 - s := by
      have h1 := psi_le_abs u
      rw [abs_of_nonneg hu0] at h1
      have h2 := pow_le_pow_left₀ (psi_nonneg u) h1 2
      have h3 := Real.quadratic_le_exp_of_nonneg hs
      have h4 : u^2 ≤ κ * s^2 := by
        have : u^2 = κ * (κ * s^2) := by rw [hu]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg s) hκ1) hκ0.le
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hψ : psi a ≤ psi t + psi u := by
      have e : psi a = 1 - Real.exp (-t) * Real.exp (-u) := by
        unfold psi; rw [abs_of_nonpos ha, ← Real.exp_add, hat]; ring_nf
      have := mul_nonneg (psi_nonneg t) (psi_nonneg u)
      rw [hqt, hqu] at this
      rw [e, hqt, hqu]; nlinarith
    have := hfin (psi_nonneg t) (psi_nonneg u) hψ
    have := mul_le_mul_of_nonneg_left hφw hn0.le
    linarith

/-- -/
theorem lemmaA {k : ℕ} (hk : 1 ≤ k) (l : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    psi (l i) ^ 2 / 2 ≤ ∑ j, Real.exp ((∑ m, l m) - l j) - (k+1) - k * ∑ m, l m := by
  set T := ∑ m, l m with hT
  set s := T - l i with hs
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hcard : (Finset.univ.erase i).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.add_sub_cancel]
  have hsum : ∑ j ∈ Finset.univ.erase i, l j = s := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  set m := T - s / k with hm
  have hJ : (k:ℝ) * Real.exp m ≤ ∑ j ∈ Finset.univ.erase i, Real.exp (T - l j) := by
    have h : ∀ j ∈ Finset.univ.erase i, Real.exp m * (1 + (s/k - l j)) ≤ Real.exp (T - l j) := by
      intro j _
      have e : Real.exp (T - l j) = Real.exp m * Real.exp (s/k - l j) := by
        rw [← Real.exp_add, hm]; ring_nf
      rw [e, add_comm]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    have e : ∑ j ∈ Finset.univ.erase i, Real.exp m * (1 + (s/k - l j)) = k * Real.exp m := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.sum_const, hcard, hsum, nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel₀ _ hk0.ne']
      ring
    exact e ▸ Finset.sum_le_sum h
  have h2 := two_var (n := (k:ℝ)) (by exact_mod_cast hk) (l i) s
  have ew : l i + ((k:ℝ)-1)/k * s = m := by
    rw [hm, show T = l i + s by rw [hs]; ring]; field_simp; ring
  rw [ew] at h2
  have e2 : (k:ℝ) * m = k * T - s := by rw [hm, mul_sub, mul_div_cancel₀ _ hk0.ne']
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hs]
  have : (k:ℝ) * (Real.exp m - 1 - m) = k * Real.exp m - k - k * m := by ring
  linarith

/-- `|c - y| ≤ psi (log (c/y))` on the unit interval. -/
lemma abs_le_psi {c y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    |c - y| ≤ psi (Real.log (c/y)) := by
  have hr : 0 < c/y := div_pos hc hy
  rcases le_total c y with h | h
  · have hl : Real.log (c/y) ≤ 0 := Real.log_nonpos hr.le ((div_le_one hy).2 h)
    unfold psi
    rw [abs_of_nonpos hl, neg_neg, Real.exp_log hr, abs_of_nonpos (sub_nonpos.2 h)]
    have e : y * (1 - c/y) = -(c - y) := by field_simp; ring
    rw [← e]
    exact mul_le_of_le_one_left (sub_nonneg.2 ((div_le_one hy).2 h)) hy1
  · have hl : 0 ≤ Real.log (c/y) := Real.log_nonneg ((one_le_div hy).2 h)
    unfold psi
    rw [abs_of_nonneg hl, Real.exp_neg, Real.exp_log hr, inv_div, abs_of_nonneg (sub_nonneg.2 h)]
    have e : c * (1 - y/c) = c - y := by field_simp
    rw [← e]
    exact mul_le_of_le_one_left (sub_nonneg.2 ((div_le_one hc).2 h)) hc1

/-! ## A bathtub bound for a density bounded by `L` -/

lemma sq_le_moment_left {f : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hf : IntervalIntegrable f volume a b) (h0 : ∀ y ∈ Ioo a b, 0 ≤ f y)
    (h1 : ∀ y ∈ Ioo a b, f y ≤ L) :
    (∫ y in a..b, f y)^2 ≤ 2 * L * ∫ y in a..b, f y * (y - a) := by
  set D := ∫ y in a..b, f y with hD
  have hD0 : 0 ≤ D := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hab
      (intervalIntegrable_const (c := (0:ℝ))) hf h0
    simpa using h
  have hD1 : D ≤ L * (b - a) := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hab hf
      (intervalIntegrable_const (c := L)) h1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  set m := a + D / L with hm
  have ham : a ≤ m := le_add_of_nonneg_right (div_nonneg hD0 hL.le)
  have hmb : m ≤ b := by
    have : D / L ≤ b - a := by rw [div_le_iff₀ hL]; linarith
    linarith
  have hfm : IntervalIntegrable (fun y => f y * (y - m)) volume a b :=
    hf.mul_continuousOn (by fun_prop)
  have hsub1 : uIcc a m ⊆ uIcc a b := by
    rw [uIcc_of_le ham, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hmb
  have hsub2 : uIcc m b ⊆ uIcc a b := by
    rw [uIcc_of_le hmb, uIcc_of_le hab]; exact Icc_subset_Icc ham le_rfl
  have h2 : ∫ y in a..m, L * (y - m) ≤ ∫ y in a..m, f y * (y - m) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo ham
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hfm.mono_set hsub1) (fun y hy => ?_)
    have := h1 y ⟨hy.1, hy.2.trans_le hmb⟩
    exact mul_le_mul_of_nonpos_right this (by linarith [hy.2])
  have h3 : 0 ≤ ∫ y in m..b, f y * (y - m) := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hmb
      (intervalIntegrable_const (c := (0:ℝ))) (hfm.mono_set hsub2)
      (fun y hy => mul_nonneg (h0 y ⟨ham.trans_lt hy.1, hy.2⟩) (by linarith [hy.1]))
    simpa using h
  have h4 : ∫ y in a..m, L * (y - m) = -(L * (D/L)^2/2) := by
    have e : ∫ y in a..m, (y - m) = -((D/L)^2/2) := by
      rw [intervalIntegral.integral_comp_sub_right (fun y => y) m, integral_id, hm]; ring
    rw [intervalIntegral.integral_const_mul, e]; ring
  have h5 := intervalIntegral.integral_add_adjacent_intervals (hfm.mono_set hsub1)
    (hfm.mono_set hsub2)
  have h6 : ∫ y in a..b, f y * (y - a) = (∫ y in a..b, f y * (y - m)) + (D/L) * D := by
    have e : (fun y => f y * (y - a)) = fun y => f y * (y - m) + (D/L) * f y := by
      funext y; rw [hm]; ring
    rw [e, intervalIntegral.integral_add hfm (hf.const_mul _),
      intervalIntegral.integral_const_mul]
  have h7 : -(L * (D/L)^2/2) + D/L * D ≤ ∫ y in a..b, f y * (y - a) := by
    rw [h6, ← h5]; linarith
  have e : -(L * (D/L)^2/2) + D/L * D = D^2 / (2*L) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)] at h7
  linarith

lemma sq_le_moment_right {f : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hf : IntervalIntegrable f volume a b) (h0 : ∀ y ∈ Ioo a b, 0 ≤ f y)
    (h1 : ∀ y ∈ Ioo a b, f y ≤ L) :
    (∫ y in a..b, f y)^2 ≤ 2 * L * ∫ y in a..b, f y * (b - y) := by
  have hf' : IntervalIntegrable (fun y => f (a+b-y)) volume a b := by
    have h := (hf.comp_sub_left (a+b)).symm
    rwa [add_sub_cancel_right, add_sub_cancel_left] at h
  have hmem : ∀ y ∈ Ioo a b, a+b-y ∈ Ioo a b := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := sq_le_moment_left hab hL hf' (fun y hy => h0 _ (hmem y hy))
    (fun y hy => h1 _ (hmem y hy))
  have e1 : ∫ y in a..b, f (a+b-y) = ∫ y in a..b, f y := by
    rw [intervalIntegral.integral_comp_sub_left f (a+b), add_sub_cancel_right,
      add_sub_cancel_left]
  have e2 : ∫ y in a..b, f (a+b-y) * (y - a) = ∫ y in a..b, f y * (b - y) := by
    have h2 := intervalIntegral.integral_comp_sub_left (a := a) (b := b)
      (fun z => f z * (b - z)) (a+b)
    rw [add_sub_cancel_right, add_sub_cancel_left] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    ring
  rwa [e1, e2] at h

/-! ## The setting with regret -/

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- Regret at most `r i t` against the one bid `β(t)` of the own type. -/
def Play.NoRegretR (G : Play k S R) (σ : Measure S) (ρ : Measure R) (v : ℝ → ℝ)
    (r : Fin (k+1) → ℝ → ℝ≥0∞) : Prop :=
  ∀ i, ∀ᵐ t ∂τ,
    ENNReal.ofReal (v t) * G.H σ ρ i (beta v k t) + G.Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal (beta v k t) + r i t

/-- `ρ = Σ_i ∫ r_i / v`. -/
noncomputable def rho (v : ℝ → ℝ) (r : Fin (k+1) → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ i, ∫⁻ t, r i t * gv v t ∂τ

/-- Probability that `i` bids below `β(y)`, given the signal. -/
noncomputable def cR (G : Play k S R) (ρ : Measure R) (v : ℝ → ℝ) (i : Fin (k+1)) (z : S × ℝ) : ℝ :=
  (ν ρ).real {x | G.B i (z.1, x) < cbeta v k z.2}

section Quant
variable {v : ℝ → ℝ} (hv : Admissible v) (hk : 1 ≤ k) (G : Play k S R)
include hv

lemma fstp : MeasurePreserving Prod.fst (ν ρ) τ := by unfold ν; exact measurePreserving_fst

/-- The exchange inequality for a general set of draws. -/
lemma shift (B : Set (ℝ × R)) (hB : MeasurableSet B) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    Lam v y + ENNReal.ofReal (y / v y)
        * ∫⁻ x, B.indicator (fun x => ENNReal.ofReal x.1⁻¹) x ∂(ν ρ)
      ≤ (∫⁻ x, B.indicator (fun x => gv v x.1) x ∂(ν ρ))
        + ENNReal.ofReal (y / v y) * ENNReal.ofReal (-Real.log y) := by
  have hvy := hv.pos y hy
  have hy0 := hy.1
  set κ : ℝ := y / v y with hκ
  have hκ0 : 0 < κ := div_pos hy0 hvy
  have hinv : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := measurable_inv.ennreal_ofReal
  have m1 : Measurable (fun x : ℝ × R => (Ici y).indicator (gv v) x.1) :=
    ((gvm hv).indicator measurableSet_Ici).comp measurable_fst
  have m2 : Measurable (fun x : ℝ × R => B.indicator (fun x => gv v x.1) x) :=
    ((gvm hv).comp measurable_fst).indicator hB
  have m3 : Measurable (fun x : ℝ × R => B.indicator (fun x => ENNReal.ofReal x.1⁻¹) x) :=
    (hinv.comp measurable_fst).indicator hB
  have m4 : Measurable (fun x : ℝ × R =>
      (Ici y).indicator (fun t => ENNReal.ofReal t⁻¹) x.1) :=
    (hinv.indicator measurableSet_Ici).comp measurable_fst
  have hpt : ∀ᵐ x ∂(ν ρ), (Ici y).indicator (gv v) x.1
        + ENNReal.ofReal κ * B.indicator (fun x => ENNReal.ofReal x.1⁻¹) x
      ≤ B.indicator (fun x => gv v x.1) x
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
    by_cases h1 : x ∈ B <;> by_cases h2 : y ≤ x.1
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
    lintegral_const_mul _ m3, lintegral_const_mul _ m4] at h
  have e1 : ∫⁻ x, (Ici y).indicator (gv v) x.1 ∂(ν ρ) = Lam v y :=
    (fstp ρ hv).lintegral_comp ((gvm hv).indicator measurableSet_Ici)
  have e2 : ∫⁻ x, (Ici y).indicator (fun t => ENNReal.ofReal t⁻¹) x.1 ∂(ν ρ)
      = ENNReal.ofReal (-Real.log y) := by
    rw [← lint_inv hy0 hy.2.le]
    exact (fstp ρ hv).lintegral_comp (hinv.indicator measurableSet_Ici)
  rwa [e1, e2] at h

lemma Lam_top_of (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) : τ (Ici c) = ENNReal.ofReal (1-c) := by
  have e : Ici c ∩ Ioo (0:ℝ) 1 = Ico c 1 := by
    ext a
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hc.trans_le h.1, h.2⟩⟩
  rw [τ, Measure.restrict_apply measurableSet_Ici, e, Real.volume_Ico]

/-- Among draws of probability `1-c`, `E[1_B/v]` is smallest for the types above `c`. -/
lemma bathtub_v {B : Set (ℝ × R)} (hB : MeasurableSet B) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hmass : ν ρ B = ENNReal.ofReal (1-c)) :
    Lam v c ≤ ∫⁻ x, B.indicator (fun x => gv v x.1) x ∂(ν ρ) := by
  rcases eq_or_lt_of_le hc1 with h1 | h1
  · have : Lam v c = 0 := by
      rw [Lam, lintegral_indicator measurableSet_Ici]
      refine setLIntegral_measure_zero _ _ ?_
      rw [Lam_top_of hv c hc hc1, h1]; simp
    rw [this]; exact zero_le
  have hcI : c ∈ Ioo (0:ℝ) 1 := ⟨hc, h1⟩
  have m1 : Measurable (fun x : ℝ × R => (Ici c).indicator (gv v) x.1) :=
    ((gvm hv).indicator measurableSet_Ici).comp measurable_fst
  have m2 : Measurable (fun x : ℝ × R => B.indicator (fun x => gv v x.1) x) :=
    ((gvm hv).comp measurable_fst).indicator hB
  have hpt : ∀ᵐ x ∂(ν ρ), (Ici c).indicator (gv v) x.1 + B.indicator (fun _ => gv v c) x
      ≤ B.indicator (fun x => gv v x.1) x + (Ici c).indicator (fun _ => gv v c) x.1 := by
    filter_upwards [ν_ae_fst ρ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem] with x hx
    have mono : ∀ {a b : ℝ}, a ∈ Ioo (0:ℝ) 1 → b ∈ Ioo (0:ℝ) 1 → a ≤ b → gv v b ≤ gv v a :=
      fun ha hb hab => ENNReal.ofReal_le_ofReal
        (inv_anti₀ (hv.pos _ ha) (v_mono hv ha hb hab))
    by_cases h2 : x ∈ B <;> by_cases h3 : x.1 ∈ Ici c
    · simp only [indicator_of_mem h2, indicator_of_mem h3, le_rfl]
    · simp only [indicator_of_mem h2, indicator_of_notMem h3, zero_add, add_zero]
      exact mono hx hcI (le_of_lt (not_le.1 h3))
    · simp only [indicator_of_notMem h2, indicator_of_mem h3, zero_add, add_zero]
      exact mono hcI hx h3
    · simp only [indicator_of_notMem h2, indicator_of_notMem h3, le_rfl]
  have h := lintegral_mono_ae hpt
  have e3 : (fun x : ℝ × R => (Ici c).indicator (fun _ => gv v c) x.1)
      = {x : ℝ × R | x.1 ∈ Ici c}.indicator (fun _ => gv v c) := rfl
  have hm : MeasurableSet {x : ℝ × R | x.1 ∈ Ici c} := measurableSet_Ici.preimage measurable_fst
  rw [lintegral_add_left m1, lintegral_add_left m2, lintegral_indicator_const hB, e3,
    lintegral_indicator_const hm, ν_fst ρ measurableSet_Ici, Lam_top_of hv c hc hc1, hmass] at h
  have e1 : ∫⁻ x, (Ici c).indicator (gv v) x.1 ∂(ν ρ) = Lam v c :=
    (fstp ρ hv).lintegral_comp ((gvm hv).indicator measurableSet_Ici)
  rw [e1] at h
  refine (ENNReal.add_le_add_iff_right ?_).1 h
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

include hk

/-- The quantitative level inequality at one signal and one `y` where `Fs` is finite. -/
lemma level_R (s : S) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (htop : Fs ρ (v := v) G (s, y) ≠ ⊤) :
    (∀ j, 0 < cR G ρ v j (s,y) ∧ cR G ρ v j (s,y) ≤ 1 ∧
      Lam v (cR G ρ v j (s,y)) ≤ Ej ρ (v := v) G j (s,y)) ∧
    ∀ i, Dy v k y + ENNReal.ofReal (y^k * (cR G ρ v i (s,y) - y)^2 / 2)
      + wv v k y * ∑ j, (Ej ρ (v := v) G j (s,y) - Lam v (cR G ρ v j (s,y)))
      ≤ Fs ρ (v := v) G (s, y) := by
  have hvy := hv.pos y hy
  have hy0 := hy.1
  set κ : ℝ := y / v y with hκ
  have hκ0 : 0 < κ := div_pos hy0 hvy
  set w : ℝ := (k:ℝ) * y^(k-1) * v y with hw
  have hw0 : 0 < w := by
    have : (0:ℝ) < k := by exact_mod_cast hk
    positivity
  have hwv : wv v k y = ENNReal.ofReal w := rfl
  have hwκ : w * κ = k * y^k := by
    have : y^k = y^(k-1) * y := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [this, hw, hκ]; field_simp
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
  have hstar : ∀ i, Lam v y + ENNReal.ofReal κ * J i
      ≤ Ej ρ (v := v) G i (s, y) + ENNReal.ofReal κ * ENNReal.ofReal (-Real.log y) := by
    intro i
    rw [hE]; exact shift ρ hv _ (hAm i).compl hy
  have hEfin : ∀ i, Ej ρ (v := v) G i (s, y) ≠ ⊤ := by
    intro i h
    refine htop ?_
    have hs : ∑ i, Ej ρ (v := v) G i (s, y) = ⊤ :=
      ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ _, h⟩
    have hwv0 : wv v k y ≠ 0 := by
      rw [hwv]; exact (ENNReal.ofReal_pos.2 hw0).ne'
    unfold Fs; dsimp only
    rw [hs, ENNReal.mul_top hwv0, add_top]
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
  set c : Fin (k+1) → ℝ := fun i => cR G ρ v i (s,y) with hc
  have hcA : ∀ i, c i = (ν ρ).real (A i) := fun i => rfl
  have hcj : ∀ i, cj ρ (v := v) G i (s, y) = ENNReal.ofReal (c i) := fun i =>
    (ofReal_measureReal).symm
  have hc1 : ∀ i, c i ≤ 1 := fun i => measureReal_le_one
  have hmass : ∀ i, ν ρ (A i)ᶜ = ENNReal.ofReal (1 - c i) := fun i => by
    rw [← ofReal_measureReal, probReal_compl_eq_one_sub (hAm i)]; rfl
  have hc0 : ∀ i, 0 < c i := by
    intro i
    refine lt_of_le_of_ne measureReal_nonneg (fun h => hJfin i ?_)
    have h1 : (ν ρ).real (A i) = 0 := by rw [← hcA i]; exact h.symm
    have h0 : ν ρ (A i) = 0 := by
      rw [← ofReal_measureReal, h1, ENNReal.ofReal_zero]
    have : J i = ∫⁻ x, ENNReal.ofReal x.1⁻¹ ∂(ν ρ) := by
      refine lintegral_congr_ae ?_
      have : ∀ᵐ x ∂(ν ρ), x ∈ (A i)ᶜ := compl_mem_ae_iff.2 h0
      filter_upwards [this] with x hx
      rw [indicator_of_mem hx]
    rw [this, ← lint_inv_top]
    exact (fstp ρ hv).lintegral_comp measurable_inv.ennreal_ofReal
  have hbt : ∀ i, Lam v (c i) ≤ Ej ρ (v := v) G i (s, y) := fun i => by
    rw [hE]; exact bathtub_v ρ hv (hAm i).compl (hc0 i) (hc1 i) (hmass i)
  refine ⟨fun j => ⟨hc0 j, hc1 j, hbt j⟩, fun i0 => ?_⟩
  have hΛfin : ∀ i, Lam v (c i) ≠ ⊤ := fun i => ne_top_of_le_ne_top (hEfin i) (hbt i)
  set e : Fin (k+1) → ℝ := fun i => (Ej ρ (v := v) G i (s, y)).toReal with he
  set lm : Fin (k+1) → ℝ := fun i => (Lam v (c i)).toReal with hlm
  set l : ℝ := (Lam v y).toReal with hl
  have hlogy : 0 ≤ -Real.log y := neg_nonneg.2 (Real.log_nonpos hy0.le hy.2.le)
  have hei : ∀ i, l + κ * (Real.log y - Real.log (c i)) ≤ lm i := fun i => by
    have hm : MeasurableSet {x : ℝ × R | c i ≤ x.1} := measurableSet_le measurable_const measurable_fst
    have h := shift ρ hv _ hm hy
    have hinv : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := measurable_inv.ennreal_ofReal
    have e1 : ∫⁻ x, {x : ℝ × R | c i ≤ x.1}.indicator (fun x => ENNReal.ofReal x.1⁻¹) x ∂(ν ρ)
        = ENNReal.ofReal (-Real.log (c i)) := by
      rw [← lint_inv (hc0 i) (hc1 i)]
      exact (fstp ρ hv).lintegral_comp (hinv.indicator measurableSet_Ici)
    have e2 : ∫⁻ x, {x : ℝ × R | c i ≤ x.1}.indicator (fun x => gv v x.1) x ∂(ν ρ)
        = Lam v (c i) :=
      (fstp ρ hv).lintegral_comp ((gvm hv).indicator measurableSet_Ici)
    rw [e1, e2, ← hκ] at h
    have hlogc : 0 ≤ -Real.log (c i) := neg_nonneg.2 (Real.log_nonpos (hc0 i).le (hc1 i))
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hΛfin i, by finiteness⟩) h
    rw [ENNReal.toReal_add hL (by finiteness), ENNReal.toReal_add (hΛfin i) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ0.le,
      ENNReal.toReal_ofReal hlogc, ENNReal.toReal_ofReal hlogy] at h'
    change l + κ * -Real.log (c i) ≤ lm i + κ * -Real.log y at h'
    linear_combination h'
  set x : Fin (k+1) → ℝ := fun i => c i / y with hx
  have hx0 : ∀ i, 0 < x i := fun i => div_pos (hc0 i) hy0
  have hlog : ∀ i, Real.log (x i) = Real.log (c i) - Real.log y := fun i =>
    Real.log_div (hc0 i).ne' hy0.ne'
  set P : ℝ := ∑ i, ∏ j ∈ Finset.univ.erase i, x j with hP
  set L : ℝ := ∑ i, Real.log (x i) with hLL
  have hPL : (k+1:ℝ) + k * L + (c i0 - y)^2/2 ≤ P := by
    have h := lemmaA hk (fun i => Real.log (x i)) i0
    have e1 : ∀ j, Real.exp ((∑ m, Real.log (x m)) - Real.log (x j))
        = ∏ m ∈ Finset.univ.erase j, x m := fun j => by
      rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j), Real.exp_sum]
      exact Finset.prod_congr rfl (fun m _ => Real.exp_log (hx0 m))
    simp only [e1] at h
    rw [← hLL, ← hP] at h
    have h2 := abs_le_psi (hc0 i0) (hc1 i0) hy0 hy.2.le
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at h3
    change _ ≤ psi (Real.log (x i0)) ^ 2 at h3
    linarith
  have hprod : ∀ i, ∏ j ∈ Finset.univ.erase i, c j
      = y^k * ∏ j ∈ Finset.univ.erase i, x j := by
    intro i
    simp only [hx]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin, Nat.add_sub_cancel]
    field_simp
  have hsP : ∑ i, ∏ j ∈ Finset.univ.erase i, c j = y^k * P := by
    rw [hP, Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hprod i)
  have hse : (k+1:ℝ) * l - κ * L ≤ ∑ i, lm i := by
    have : ∑ i : Fin (k+1), (l - κ * Real.log (x i)) ≤ ∑ i, lm i :=
      Finset.sum_le_sum (fun i _ => by
        rw [hlog]; linear_combination hei i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul] at this
    push_cast at this; exact this
  have hc00 : ∀ i, 0 ≤ ∏ j ∈ Finset.univ.erase i, c j := fun i =>
    Finset.prod_nonneg (fun j _ => (hc0 j).le)
  have he0 : ∀ i, 0 ≤ e i := fun i => ENNReal.toReal_nonneg
  have hF : Fs ρ (v := v) G (s, y) = ENNReal.ofReal (y^k * P + w * ∑ i, e i) := by
    rw [← hsP, ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => hc00 i))
      (mul_nonneg hw0.le (Finset.sum_nonneg (fun i _ => he0 i))),
      ENNReal.ofReal_mul hw0.le, ENNReal.ofReal_sum_of_nonneg (fun i _ => hc00 i),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => he0 i)]
    unfold Fs; dsimp only
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => (hc0 j).le)]
      exact Finset.prod_congr rfl (fun j _ => hcj j)
    · rw [hwv]; congr 1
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
  have hKe : ∀ j, Ej ρ (v := v) G j (s,y) - Lam v (c j) = ENNReal.ofReal (e j - lm j) := by
    intro j
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hEfin j),
      ENNReal.ofReal_toReal (hΛfin j)]
  have hK0 : ∀ j, 0 ≤ e j - lm j := fun j =>
    sub_nonneg.2 (ENNReal.toReal_mono (hEfin j) (hbt j))
  have hyk : 0 < y^k := pow_pos hy0 _
  have hD0 : 0 ≤ (k+1:ℝ) * y^k + (k+1:ℝ) * (w * l) := by have := hw0.le; positivity
  have hQ0 : 0 ≤ y^k * (c i0 - y)^2/2 := by positivity
  have hS0 : 0 ≤ w * ∑ j, (e j - lm j) :=
    mul_nonneg hw0.le (Finset.sum_nonneg (fun j _ => hK0 j))
  change Dy v k y + ENNReal.ofReal (y^k * (c i0 - y)^2 / 2)
      + wv v k y * ∑ j, (Ej ρ (v := v) G j (s,y) - Lam v (c j)) ≤ _
  simp only [hKe]
  rw [hD, hF, hwv, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hK0 j), ← ENNReal.ofReal_mul hw0.le,
    ← ENNReal.ofReal_add hD0 hQ0, ← ENNReal.ofReal_add (add_nonneg hD0 hQ0) hS0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := mul_le_mul_of_nonneg_left hPL hyk.le
  have h2 := mul_le_mul_of_nonneg_left hse hw0.le
  have hwL : w * (κ * L) = k * y^k * L := by rw [← mul_assoc, hwκ]
  rw [Finset.sum_sub_distrib, mul_sub]
  nlinarith

/-! ## The master inequality -/

lemma cRm (j : Fin (k+1)) : Measurable (cR G ρ v j) :=
  (cjm ρ hv hk G j).ennreal_toReal

lemma Qm (i : Fin (k+1)) : Measurable (fun p : S × ℝ =>
    ENNReal.ofReal (p.2^k * (cR G ρ v i p - p.2)^2 / 2)) :=
  (((measurable_snd.pow_const k).mul (((cRm ρ hv hk G i).sub measurable_snd).pow_const 2)).div_const
    2).ennreal_ofReal

lemma Km (j : Fin (k+1)) : Measurable (fun p : S × ℝ =>
    wv v k p.2 * (Ej ρ (v := v) G j p - Lam v (cR G ρ v j p))) :=
  ((wvm hv).comp measurable_snd).mul
    ((Ejm ρ hv hk G j).sub ((Lam_anti hv).measurable.comp (cRm ρ hv hk G j)))

/-- The sum of the conditions with regret. -/
lemma upper_R (r : Fin (k+1) → ℝ → ℝ≥0∞) (hr : ∀ i, Measurable (r i))
    (hR : G.NoRegretR σ ρ v r) :
    ∑ i, ((∫⁻ t, G.H σ ρ i (cbeta v k t) ∂τ)
        + ∫⁻ ω, ENNReal.ofReal (G.b i ω) * gv v (ω.2 i).1 ∂(μ σ ρ k))
      ≤ 1 + (k+1 : ℕ) * Cv v k + rho v r := by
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
      ≤ (∫⁻ ω, ENNReal.ofReal (G.q i ω) ∂(μ σ ρ k)) + Cv v k + ∫⁻ t, r i t * gv v t ∂τ := by
    intro i
    have h := fubini_type σ ρ i _ (hbm i) (gv v) (gvm hv)
    have hg : Measurable (fun t => gv v t * G.Pay σ ρ i t) := (gvm hv).mul (hPm i)
    have hrg : Measurable (fun t => r i t * gv v t) := (hr i).mul (gvm hv)
    rw [h, ← hone, show (∫⁻ t, gv v t * ∫⁻ ω, ENNReal.ofReal (G.b i (upd i t ω)) ∂(μ σ ρ k) ∂τ)
      = ∫⁻ t, gv v t * G.Pay σ ρ i t ∂τ from rfl, ← lintegral_add_right _ hg, Cv,
      ← lintegral_add_left (hWm i), ← lintegral_add_right _ hrg]
    refine lintegral_mono_ae ?_
    filter_upwards [hR i, τ_ae_mem] with t ht htI
    have hvt := hv.pos t htI
    have e1 : gv v t * ENNReal.ofReal (v t) = 1 := by
      rw [gv, ← ENNReal.ofReal_mul (inv_nonneg.2 hvt.le), inv_mul_cancel₀ hvt.ne',
        ENNReal.ofReal_one]
    have h := mul_le_mul_right ht (gv v t)
    rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, e1, one_mul, one_mul,
      mul_comm (gv v t) (ENNReal.ofReal (beta v k t)), mul_comm (gv v t) (r i t)] at h
    rwa [cbeta_eq hv.toValues htI]
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  rw [← lintegral_finsetSum _ (fun i _ => hqm i)]
  refine (lintegral_mono (g := fun _ => 1) (fun ω => ?_)).trans (by simp)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => G.hq0 i ω)]
  exact ENNReal.ofReal_le_one.2 (G.hq1 ω)

/-- The payment is at least `∫ β' 1{b ≥ β(y)}` plus the part of the bid above `β(1)`. -/
lemma lower_R (i : Fin (k+1)) :
    (∫⁻ s, ∫⁻ y, wv v k y * Ej ρ (v := v) G i (s, y) ∂τ ∂σ)
      + ∫⁻ ω, ENNReal.ofReal (G.b i ω - beta v k 1) * gv v (ω.2 i).1 ∂(μ σ ρ k)
      ≤ ∫⁻ ω, ENNReal.ofReal (G.b i ω) * gv v (ω.2 i).1 ∂(μ σ ρ k) := by
  have hm : Measurable (fun p : S × (ℝ × R) =>
      ENNReal.ofReal (min (G.B i p) (beta v k 1)) * gv v p.2.1) :=
    ((G.hBm i).min measurable_const).ennreal_ofReal.mul
      ((gvm hv).comp (measurable_fst.comp measurable_snd))
  have hβ1 : 0 ≤ beta v k 1 := beta_nonneg hv.toValues hk ⟨zero_le_one, le_rfl⟩
  have h1 : (∫⁻ s, ∫⁻ y, wv v k y * Ej ρ (v := v) G i (s, y) ∂τ ∂σ)
      ≤ ∫⁻ ω, ENNReal.ofReal (min (G.b i ω) (beta v k 1)) * gv v (ω.2 i).1 ∂(μ σ ρ k) := by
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
    have hle : ∀ y, (cbeta v k y ≤ G.B i (s,x)) = (cbeta v k y ≤ min (G.B i (s,x)) (beta v k 1)) := by
      intro y
      have : cbeta v k y ≤ beta v k 1 :=
        (beta_strict hv.toValues hk).monotoneOn (clamp_mem y) ⟨zero_le_one, le_rfl⟩ (clamp_mem y).2
      rw [le_min_iff, and_iff_left this]
    have e : ∀ y, wv v k y *
          {x | cbeta v k y ≤ G.B i (s, x)}.indicator (fun x => gv v x.1) x
        = {y | cbeta v k y ≤ min (G.B i (s, x)) (beta v k 1)}.indicator (wv v k) y * gv v x.1 := by
      intro y
      simp only [indicator, mem_setOf_eq, ← hle]
      split <;> simp
    simp only [e]
    rw [lintegral_mul_const' _ _ (by unfold gv; exact ENNReal.ofReal_ne_top)]
    exact mul_le_mul_left (layer_le hv.toValues hk (le_min (G.hB0 i _) hβ1)) _
  refine (add_le_add h1 le_rfl).trans ?_
  have hm3 : Measurable (fun ω => ENNReal.ofReal (min (G.b i ω) (beta v k 1)) * gv v (ω.2 i).1) :=
    ((G.bm i).min measurable_const).ennreal_ofReal.mul
      ((gvm hv).comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))
  rw [← lintegral_add_left hm3]
  refine lintegral_mono (fun ω => ?_)
  have h0 : 0 ≤ G.b i ω := G.hB0 i _
  have e : ENNReal.ofReal (G.b i ω) = ENNReal.ofReal (min (G.b i ω) (beta v k 1))
      + ENNReal.ofReal (G.b i ω - beta v k 1) := by
    rcases le_total (G.b i ω) (beta v k 1) with h | h
    · rw [min_eq_left h, ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero]
    · rw [min_eq_right h, ← ENNReal.ofReal_add hβ1 (sub_nonneg.2 h), add_sub_cancel]
  simp only [e, add_mul, le_rfl]

/-- **The master inequality** `Δ + K + O ≤ ρ`, with `Δ` bounded below by the distance. -/
theorem master (r : Fin (k+1) → ℝ → ℝ≥0∞) (hr : ∀ i, Measurable (r i))
    (hR : G.NoRegretR σ ρ v r) (i : Fin (k+1)) :
    (∫⁻ p, ENNReal.ofReal (p.2^k * (cR G ρ v i p - p.2)^2 / 2) ∂(σ.prod τ))
      + (∑ j, ∫⁻ p, wv v k p.2 * (Ej ρ (v := v) G j p - Lam v (cR G ρ v j p)) ∂(σ.prod τ))
      + (∑ j, ∫⁻ ω, ENNReal.ofReal (G.b j ω - beta v k 1) * gv v (ω.2 j).1 ∂(μ σ ρ k))
      ≤ rho v r ∧
    (rho v r ≠ ⊤ → ∀ᵐ p ∂(σ.prod τ), Fs ρ (v := v) G p ≠ ⊤) := by
  have hFm := Fsm ρ hv hk G
  have hDint : ∫⁻ p, Dy v k p.2 ∂(σ.prod τ) = 1 + (k+1 : ℕ) * Cv v k := by
    rw [lintegral_prod (fun p => Dy v k p.2) ((Dym hv).comp measurable_snd).aemeasurable]
    simp only [lint_Dy hv hk, lintegral_const, measure_univ, mul_one]
  have hDfin : ∫⁻ p, Dy v k p.2 ∂(σ.prod τ) ≠ ⊤ := by
    rw [hDint]
    have : Cv v k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Cv_le hv hk)
    finiteness
  have hup : (∫⁻ p, Fs ρ (v := v) G p ∂(σ.prod τ))
      + (∑ j, ∫⁻ ω, ENNReal.ofReal (G.b j ω - beta v k 1) * gv v (ω.2 j).1 ∂(μ σ ρ k))
      ≤ (∫⁻ p, Dy v k p.2 ∂(σ.prod τ)) + rho v r := by
    rw [hDint]
    refine le_trans ?_ (upper_R σ ρ hv hk G r hr hR)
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
      from (hpm i).add (hem i)), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [lintegral_add_left (hpm i), add_assoc]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [lintegral_prod_symm _ (hpm i).aemeasurable]
      exact lintegral_congr (fun y => (H_eq σ ρ hv hk G i y).symm)
    · rw [lintegral_prod _ (hem i).aemeasurable]
      exact lower_R σ ρ hv hk G i
  refine ⟨?_, fun hrho => ?_⟩
  · have hlow : (∫⁻ p, Dy v k p.2 ∂(σ.prod τ))
        + (∫⁻ p, ENNReal.ofReal (p.2^k * (cR G ρ v i p - p.2)^2 / 2) ∂(σ.prod τ))
        + (∑ j, ∫⁻ p, wv v k p.2 * (Ej ρ (v := v) G j p - Lam v (cR G ρ v j p)) ∂(σ.prod τ))
        ≤ ∫⁻ p, Fs ρ (v := v) G p ∂(σ.prod τ) := by
      have hD : Measurable (fun p : S × ℝ => Dy v k p.2) := (Dym hv).comp measurable_snd
      rw [← lintegral_finsetSum _ (fun j _ => Km ρ hv hk G j), ← lintegral_add_left hD,
        ← lintegral_add_left (show Measurable (fun p : S × ℝ => Dy v k p.2
          + ENNReal.ofReal (p.2^k * (cR G ρ v i p - p.2)^2 / 2)) from hD.add (Qm ρ hv hk G i))]
      refine lintegral_mono_ae ?_
      have : ∀ᵐ p ∂(σ.prod τ), p.2 ∈ Ioo (0:ℝ) 1 :=
        (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := τ)).ae τ_ae_mem
      filter_upwards [this] with p hp
      by_cases htop : Fs ρ (v := v) G p = ⊤
      · rw [htop]; exact le_top
      have h := (level_R ρ hv hk G p.1 hp htop).2 i
      rwa [Finset.mul_sum] at h
    have h := (add_le_add_left hlow (∑ j, ∫⁻ ω, ENNReal.ofReal (G.b j ω - beta v k 1)
      * gv v (ω.2 j).1 ∂(μ σ ρ k))).trans hup
    refine (ENNReal.add_le_add_iff_left hDfin).1 ?_
    simpa only [add_assoc] using h
  · have h : ∫⁻ p, Fs ρ (v := v) G p ∂(σ.prod τ) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hDfin, hrho⟩) (le_trans (le_add_right le_rfl) hup)
    exact (ae_lt_top hFm h).mono (fun p hp => hp.ne)

/-- `E_s ∫ y^(N-1) (c_i(y,s) - y)² dy ≤ 2ρ`, with `N = k+1`. -/
theorem theorem1 (r : Fin (k+1) → ℝ → ℝ≥0∞) (hr : ∀ i, Measurable (r i))
    (hR : G.NoRegretR σ ρ v r) (i : Fin (k+1)) :
    ∫⁻ s, ∫⁻ y, ENNReal.ofReal
        (y^k * ((ν ρ).real {x | G.B i (s, x) < beta v k y} - y)^2) ∂τ ∂σ
      ≤ 2 * rho v r := by
  have h := (master σ ρ hv hk G r hr hR i).1
  have h1 : ∫⁻ p, ENNReal.ofReal (p.2^k * (cR G ρ v i p - p.2)^2 / 2) ∂(σ.prod τ) ≤ rho v r :=
    le_trans (le_trans (le_add_right le_rfl) (le_add_right le_rfl)) h
  rw [lintegral_prod _ (Qm ρ hv hk G i).aemeasurable] at h1
  have e : ∀ s, ∫⁻ y, ENNReal.ofReal
        (y^k * ((ν ρ).real {x | G.B i (s, x) < beta v k y} - y)^2) ∂τ
      = 2 * ∫⁻ y, ENNReal.ofReal (y^k * (cR G ρ v i (s,y) - y)^2 / 2) ∂τ := by
    intro s
    rw [← lintegral_const_mul' 2 _ (by norm_num)]
    refine lintegral_congr_ae ?_
    filter_upwards [τ_ae_mem] with y hy
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    unfold cR; dsimp only; rw [cbeta_eq hv.toValues hy]; ring
  simp only [e]
  rw [lintegral_const_mul' 2 _ (by norm_num)]
  exact mul_le_mul_right h1 2

end Quant

end AP

namespace AP

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-! ## the distance of single bids -/

section Dist
variable {v : ℝ → ℝ} (hv : Admissible v) (hk : 1 ≤ k) (G : Play k S R)
include hv

lemma int_tau (f : ℝ → ℝ) : ∫ t, f t ∂τ = ∫ t in (0:ℝ)..1, f t := by
  rw [τ, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

/-- `E[(t - z) 1{z ≤ t}] = (1-z)²/2`. -/
lemma int_ge {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∫ x, {x : ℝ × R | z ≤ x.1}.indicator (fun x => x.1 - z) x ∂(ν ρ) = (1-z)^2/2 := by
  have hm : Measurable ((Ici z).indicator (fun t => t - z)) :=
    (measurable_id.sub measurable_const).indicator measurableSet_Ici
  have e : ∫ x, {x : ℝ × R | z ≤ x.1}.indicator (fun x => x.1 - z) x ∂(ν ρ)
      = ∫ t, (Ici z).indicator (fun t => t - z) t ∂τ := by
    rw [← (fstp ρ hv).map_eq, integral_map measurable_fst.aemeasurable
      hm.aestronglyMeasurable]
    rfl
  rw [e, int_tau hv, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator measurableSet_Ici]
  have hset : Ioc (0:ℝ) 1 ∩ Ici z =ᵐ[volume] Ioc z 1 := by
    have h1 : ∀ᵐ y : ℝ ∂volume, y ≠ z := by simp [ae_iff]
    have h2 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by simp [ae_iff]
    filter_upwards [h1, h2] with y hy hy0
    simp only [mem_inter_iff, mem_Ioc, mem_Ici]
    constructor
    · intro h; exact ⟨lt_of_le_of_ne h.2 hy.symm, h.1.2⟩
    · intro h; exact ⟨⟨hz0.trans_lt h.1, h.2⟩, h.1.le⟩
  rw [setIntegral_congr_set hset, ← intervalIntegral.integral_of_le hz1,
    intervalIntegral.integral_comp_sub_right (fun t => t) z, integral_id]
  ring

lemma inv_gap {vb : ℝ} (hvb : ∀ t ∈ Ioo (0:ℝ) 1, v t ≤ vb) {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) 1) (hab : a ≤ b) : b - a ≤ vb * ((v a)⁻¹ - (v b)⁻¹) := by
  have hva := hv.pos a ha
  have hvb' := hv.pos b hb
  have hr := hv.ratio ha hb hab
  simp only at hr
  rw [div_le_div_iff₀ ha.1 hb.1] at hr
  have hvbb := hvb b hb
  have hvb0 : 0 < vb := hvb'.trans_le hvbb
  have e : (v a)⁻¹ - (v b)⁻¹ = (v b - v a) / (v a * v b) := by field_simp
  rw [e, ← mul_div_assoc, le_div_iff₀ (mul_pos hva hvb')]
  have h1 : (b - a) * v a ≤ (v b - v a) * a := by nlinarith
  have h2 : a * v b ≤ vb := le_trans (mul_le_of_le_one_left hvb'.le ha.2.le) hvbb
  have h3 : 0 ≤ v b - v a := sub_nonneg.2 (v_mono hv ha hb hab)
  have h4 : (b - a) * v a * v b ≤ (v b - v a) * (a * v b) := by
    have := mul_le_mul_of_nonneg_right h1 hvb'.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 h3
  nlinarith

lemma v_le_mul {vb : ℝ} (hvb : ∀ t ∈ Ioo (0:ℝ) 1, v t ≤ vb) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    v y ≤ vb * y := by
  have hvy := hv.pos y hy
  have h : ∀ z ∈ Ioo y 1, v y * z ≤ vb * y := by
    intro z hz
    have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hy.1.trans hz.1, hz.2⟩
    have hr := hv.ratio hy hz' hz.1.le
    simp only at hr
    rw [div_le_div_iff₀ hy.1 hz'.1] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right (hvb z hz') hy.1.le)
  have hcl : (1:ℝ) ∈ closure (Ioo y 1) := by
    rw [closure_Ioo hy.2.ne]; exact ⟨hy.2.le, le_rfl⟩
  have := le_on_closure h (by fun_prop) (by fun_prop) hcl
  simpa using this

/-- The mismatch between `i` bidding at least `β(y)` and having a type at least `y`,
weighted by the distance of the type from `y`. -/
lemma Gbound {vb : ℝ} (hvb : ∀ t ∈ Ioo (0:ℝ) 1, v t ≤ vb) {A : Set (ℝ × R)}
    (hA : MeasurableSet A) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hmass : (ν ρ).real A = 1 - c)
    (hfin : ∫⁻ x, A.indicator (fun x => gv v x.1) x ∂(ν ρ) ≠ ⊤) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    ∫⁻ x, {x : ℝ × R | ¬ (x ∈ A ↔ y ≤ x.1)}.indicator (fun x => ENNReal.ofReal |x.1 - y|) x ∂(ν ρ)
      ≤ ENNReal.ofReal ((c-y)^2/2)
        + ENNReal.ofReal vb * ((∫⁻ x, A.indicator (fun x => gv v x.1) x ∂(ν ρ)) - Lam v c) := by
  have hae : ∀ᵐ x ∂(ν ρ), x.1 ∈ Ioo (0:ℝ) 1 := ν_ae_fst ρ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem
  have hvb0 : 0 < vb := (hv.pos y hy).trans_le (hvb y hy)
  have hge : ∀ z : ℝ, MeasurableSet {x : ℝ × R | z ≤ x.1} := fun z =>
    measurableSet_le measurable_const measurable_fst
  have hint : ∀ {B : Set (ℝ × R)}, MeasurableSet B → ∀ z : ℝ,
      Integrable (B.indicator (fun x => x.1 - z)) (ν ρ) := by
    intro B hB z
    refine (Integrable.of_bound (C := 1 + |z|)
      (measurable_fst.sub measurable_const).aestronglyMeasurable ?_).indicator hB
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_pos hx.1]; exact hx.2.le
  -- G(z) as an integral
  have hG : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      ∫ x, ({x : ℝ × R | z ≤ x.1}.indicator (fun x => x.1 - z) x
          - A.indicator (fun x => x.1 - z) x) ∂(ν ρ)
        = (1-z)^2/2 - ((∫ x, A.indicator (fun x => x.1) x ∂(ν ρ)) - z * (1-c)) := by
    intro z hz0 hz1
    rw [integral_sub (hint (hge z) z) (hint hA z), int_ge ρ hv hz0 hz1]
    congr 1
    have i1 : Integrable (A.indicator (fun x : ℝ × R => x.1)) (ν ρ) := by
      have := hint hA 0
      simpa using this
    have i2 : Integrable (A.indicator (fun _ : ℝ × R => z)) (ν ρ) :=
      (integrable_const z).indicator hA
    have e : A.indicator (fun x : ℝ × R => x.1 - z)
        = fun x => A.indicator (fun x => x.1) x - A.indicator (fun _ => z) x := by
      funext x; by_cases h : x ∈ A <;> simp [h]
    rw [e, integral_sub i1 i2, integral_indicator_const _ hA, hmass, smul_eq_mul, mul_comm]
  -- G(y) = G(c) + (c-y)²/2
  have hGy : ∫⁻ x, {x : ℝ × R | ¬ (x ∈ A ↔ y ≤ x.1)}.indicator
        (fun x => ENNReal.ofReal |x.1 - y|) x ∂(ν ρ)
      = ENNReal.ofReal ((∫ x, ({x : ℝ × R | c ≤ x.1}.indicator (fun x => x.1 - c) x
          - A.indicator (fun x => x.1 - c) x) ∂(ν ρ)) + (c-y)^2/2) := by
    have e : ∀ x : ℝ × R, {x : ℝ × R | ¬ (x ∈ A ↔ y ≤ x.1)}.indicator
          (fun x => ENNReal.ofReal |x.1 - y|) x
        = ENNReal.ofReal ({x : ℝ × R | y ≤ x.1}.indicator (fun x => x.1 - y) x
          - A.indicator (fun x => x.1 - y) x) := by
      intro x
      by_cases h1 : x ∈ A <;> by_cases h2 : y ≤ x.1
      · simp [indicator, h1, h2]
      · have h3 : x.1 - y ≤ 0 := by linarith
        simp [indicator, h1, h2, abs_of_nonpos h3]
      · have h3 : 0 ≤ x.1 - y := by linarith
        simp [indicator, h1, h2, abs_of_nonneg h3]
      · simp [indicator, h1, h2]
    have hnn : 0 ≤ᵐ[ν ρ] fun x => {x : ℝ × R | y ≤ x.1}.indicator (fun x => x.1 - y) x
          - A.indicator (fun x => x.1 - y) x := by
      refine Eventually.of_forall (fun x => ?_)
      by_cases h1 : x ∈ A <;> by_cases h2 : y ≤ x.1 <;>
        simp [indicator, h1, h2] <;> linarith
    have i : Integrable (fun x => {x : ℝ × R | y ≤ x.1}.indicator (fun x => x.1 - y) x
          - A.indicator (fun x => x.1 - y) x) (ν ρ) := (hint (hge y) y).sub (hint hA y)
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal i hnn, hG y hy.1.le hy.2.le, hG c hc.le hc1]
    congr 1; ring
  -- G(c) ≤ vb (E[1_A/v] - Λ(c))
  set E := ∫⁻ x, A.indicator (fun x => gv v x.1) x ∂(ν ρ) with hE
  have hbt : Lam v c ≤ E := by
    refine bathtub_v ρ hv hA hc hc1 ?_
    rw [← ofReal_measureReal, hmass]
  have hΛ : Lam v c ≠ ⊤ := ne_top_of_le_ne_top hfin hbt
  have hKe : E - Lam v c = ENNReal.ofReal (E.toReal - (Lam v c).toReal) := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_toReal hΛ]
  have hK0 : 0 ≤ E.toReal - (Lam v c).toReal := sub_nonneg.2 (ENNReal.toReal_mono hfin hbt)
  have hGc : ∫ x, ({x : ℝ × R | c ≤ x.1}.indicator (fun x => x.1 - c) x
      - A.indicator (fun x => x.1 - c) x) ∂(ν ρ) ≤ vb * (E.toReal - (Lam v c).toReal) := by
    rcases eq_or_lt_of_le hc1 with h1 | h1
    · have hA0 : ν ρ A = 0 := by
        rw [← ofReal_measureReal, hmass, h1, sub_self, ENNReal.ofReal_zero]
      have : ∫ x, ({x : ℝ × R | c ≤ x.1}.indicator (fun x => x.1 - c) x
          - A.indicator (fun x => x.1 - c) x) ∂(ν ρ) = 0 := by
        refine integral_eq_zero_of_ae ?_
        have h2 : ∀ᵐ x ∂(ν ρ), x ∉ A := measure_eq_zero_iff_ae_notMem.1 hA0
        filter_upwards [h2, hae] with x hx hx1
        have h3 : ¬ c ≤ x.1 := by rw [h1]; exact not_le.2 hx1.2
        simp [indicator, hx, h3]
      rw [this]; exact mul_nonneg hvb0.le hK0
    have hcI : c ∈ Ioo (0:ℝ) 1 := ⟨hc, h1⟩
    have hgm : Measurable (fun x : ℝ × R => (v x.1)⁻¹) := (hv.meas.comp measurable_fst).inv
    have hinv : ∀ {B : Set (ℝ × R)}, MeasurableSet B →
        (∫⁻ x, B.indicator (fun x => gv v x.1) x ∂(ν ρ) ≠ ⊤) →
        Integrable (B.indicator (fun x => (v x.1)⁻¹)) (ν ρ) ∧
        ∫ x, B.indicator (fun x => (v x.1)⁻¹) x ∂(ν ρ)
          = (∫⁻ x, B.indicator (fun x => gv v x.1) x ∂(ν ρ)).toReal := by
      intro B hB hf
      have hnn : 0 ≤ᵐ[ν ρ] B.indicator (fun x => (v x.1)⁻¹) := by
        filter_upwards [hae] with x hx
        exact indicator_nonneg (fun _ _ => inv_nonneg.2 (hv.pos _ hx).le) x
      have hm : AEStronglyMeasurable (B.indicator (fun x : ℝ × R => (v x.1)⁻¹)) (ν ρ) :=
        (hgm.indicator hB).aestronglyMeasurable
      have e : ∀ x, ENNReal.ofReal (B.indicator (fun x => (v x.1)⁻¹) x)
          = B.indicator (fun x => gv v x.1) x := fun x => by
        by_cases h : x ∈ B <;> simp [indicator, h, gv]
      refine ⟨⟨hm, ?_⟩, ?_⟩
      · rw [hasFiniteIntegral_iff_ofReal hnn]
        simp only [e]; exact hf.lt_top
      · rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
        simp only [e]
    have hIci : ∫⁻ x, {x : ℝ × R | c ≤ x.1}.indicator (fun x => gv v x.1) x ∂(ν ρ) = Lam v c :=
      (fstp ρ hv).lintegral_comp ((gvm hv).indicator measurableSet_Ici)
    obtain ⟨iA, eA⟩ := hinv hA hfin
    obtain ⟨iC, eC⟩ := hinv (hge c) (by rw [hIci]; exact hΛ)
    rw [← hE] at eA
    rw [hIci] at eC
    have iA1 : Integrable (A.indicator (fun _ : ℝ × R => (v c)⁻¹)) (ν ρ) :=
      (integrable_const _).indicator hA
    have iC1 : Integrable ({x : ℝ × R | c ≤ x.1}.indicator (fun _ => (v c)⁻¹)) (ν ρ) :=
      (integrable_const _).indicator (hge c)
    have hrc : (ν ρ).real {x : ℝ × R | c ≤ x.1} = 1 - c := by
      rw [measureReal_def, show {x : ℝ × R | c ≤ x.1} = {x : ℝ × R | x.1 ∈ Ici c} from rfl,
        ν_fst ρ measurableSet_Ici, Lam_top_of hv c hc hc1,
        ENNReal.toReal_ofReal (sub_nonneg.2 hc1)]
    have hR : ∫ x, vb * ((A.indicator (fun x => (v x.1)⁻¹) x
          - {x : ℝ × R | c ≤ x.1}.indicator (fun x => (v x.1)⁻¹) x)
          - (A.indicator (fun _ => (v c)⁻¹) x
            - {x : ℝ × R | c ≤ x.1}.indicator (fun _ => (v c)⁻¹) x)) ∂(ν ρ)
        = vb * (E.toReal - (Lam v c).toReal) := by
      rw [integral_const_mul, integral_sub (iA.sub' iC) (iA1.sub' iC1), integral_sub iA iC,
        integral_sub iA1 iC1, eA, eC, integral_indicator_const _ hA,
        integral_indicator_const _ (hge c), hmass, hrc, sub_self, sub_zero]
    rw [← hR]
    refine integral_mono_ae ((hint (hge c) c).sub (hint hA c))
      (((iA.sub' iC).sub' (iA1.sub' iC1)).const_mul vb) ?_
    filter_upwards [hae] with x hx
    by_cases h2 : x ∈ A <;> by_cases h3 : c ≤ x.1
    · simp [indicator, h2, h3]
    · have := inv_gap hv hvb hx hcI (le_of_lt (not_le.1 h3))
      simp [indicator, h2, h3]; linarith
    · have := inv_gap hv hvb hcI hx h3
      simp [indicator, h2, h3]; linarith
    · simp [indicator, h2, h3]
  rw [hGy, hKe, ← ENNReal.ofReal_mul hvb0.le]
  refine le_trans (ENNReal.ofReal_le_ofReal (add_le_add_left hGc _)) ?_
  rw [add_comm]
  exact ENNReal.ofReal_add_le

include hk

/-- The squared distance of a clipped bid from `β(t)`, as an integral over the levels `y` at
which bid and type disagree. -/
lemma layer_sq {vb : ℝ} (hvb : ∀ t ∈ Ioo (0:ℝ) 1, v t ≤ vb) {b t : ℝ} (hb : 0 ≤ b)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    ENNReal.ofReal ((min b (beta v k 1) - beta v k t)^2)
      ≤ ENNReal.ofReal (2 * (k * vb)) * ∫⁻ y, {y | ¬ (cbeta v k y ≤ b ↔ y ≤ t)}.indicator
          (fun y => ENNReal.ofReal |t - y| * wv v k y) y ∂τ := by
  have hvb0 : 0 < vb := (hv.pos t ht).trans_le (hvb t ht)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hL : 0 < (k:ℝ) * vb := mul_pos hk0 hvb0
  set f : ℝ → ℝ := fun r => (k:ℝ) * r^(k-1) * v r with hf
  have hf0 : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ f r := fun r hr => by
    have := (hv.pos r hr).le
    have := hr.1.le
    positivity
  have hfL : ∀ r ∈ Ioo (0:ℝ) 1, f r ≤ k * vb := fun r hr => by
    have h1 : r^(k-1) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
    have h2 := hvb r hr
    have h3 := (hv.pos r hr).le
    have := hr.1.le
    have h4 : r^(k-1) * v r ≤ 1 * vb := mul_le_mul h1 h2 h3 zero_le_one
    rw [hf]; dsimp only
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hk0.le
  -- the type of the clipped bid
  set A : Set ℝ := Icc 0 1 ∩ cbeta v k ⁻¹' Iic b with hA
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_Iic.preimage (cbeta_cont hv.toValues))
  have h0 : (0:ℝ) ∈ A := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    change cbeta v k 0 ≤ b
    rw [cbeta, clamp_eq ⟨le_rfl, zero_le_one⟩, beta_zero hv.toValues]; exact hb
  have hm := hAc.sSup_mem ⟨0, h0⟩
  set t' := sSup A with ht'
  have h1m : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hX : beta v k t' = min b (beta v k 1) := by
    have hle : beta v k t' ≤ b := by
      have h2 : cbeta v k t' ≤ b := hm.2
      rwa [cbeta, clamp_eq hm.1] at h2
    have hle1 : beta v k t' ≤ beta v k 1 :=
      (beta_strict hv.toValues hk).monotoneOn hm.1 h1m hm.1.2
    refine le_antisymm (le_min hle hle1) ?_
    by_contra hcon
    have hlt := not_le.1 hcon
    have h1A : t' < 1 := by
      refine lt_of_le_of_ne hm.1.2 (fun h => ?_)
      rw [h] at hlt
      exact absurd hlt (not_lt.2 (min_le_right _ _))
    have ho : IsOpen (cbeta v k ⁻¹' Iio b) := isOpen_Iio.preimage (cbeta_cont hv.toValues)
    have hmem : t' ∈ cbeta v k ⁻¹' Iio b := by
      change cbeta v k t' < b
      rw [cbeta, clamp_eq hm.1]; exact hlt.trans_le (min_le_left _ _)
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 ho t' hmem
    set z := min (t' + ε/2) 1 with hz
    have hz1 : t' < z := lt_min (by linarith) h1A
    have hzA : z ∈ A := by
      refine ⟨⟨hm.1.1.trans hz1.le, min_le_right _ _⟩, ?_⟩
      have : z ∈ Metric.ball t' ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have := min_le_left (t' + ε/2) 1
        constructor <;> linarith
      have : cbeta v k z < b := hsub this
      exact this.le
    exact absurd (le_csSup hAc.bddAbove hzA) (not_le.2 hz1)
  have hiff : ∀ y ∈ Ioo (0:ℝ) 1, (cbeta v k y ≤ b ↔ y ≤ t') := by
    intro y hy
    constructor
    · intro h; exact le_csSup hAc.bddAbove ⟨Ioo_subset_Icc_self hy, h⟩
    · intro h
      exact (cbeta_mono hv.toValues hk h).trans hm.2
  have htI := Ioo_subset_Icc_self ht
  -- reduce to an interval
  have key : ∀ (a c : ℝ) (g : ℝ → ℝ), 0 ≤ a → a ≤ c → c ≤ 1 → Continuous g →
      (∀ y ∈ Ioo a c, 0 ≤ g y ∧ g y = |t - y| ∧ ¬ (cbeta v k y ≤ b ↔ y ≤ t)) →
      (min b (beta v k 1) - beta v k t)^2 ≤ 2 * (k*vb) * (∫ y in a..c, f y * g y) →
      ENNReal.ofReal ((min b (beta v k 1) - beta v k t)^2)
      ≤ ENNReal.ofReal (2 * (k * vb)) * ∫⁻ y, {y | ¬ (cbeta v k y ≤ b ↔ y ≤ t)}.indicator
          (fun y => ENNReal.ofReal |t - y| * wv v k y) y ∂τ := by
    intro a c g ha hac hc hg hprop hle
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ?_ _
    have haI : a ∈ Icc (0:ℝ) 1 := ⟨ha, hac.trans hc⟩
    have hcI : c ∈ Icc (0:ℝ) 1 := ⟨ha.trans hac, hc⟩
    have hfi : IntervalIntegrable (fun y => f y * g y) volume a c :=
      (dens_int hv.toValues (k := k) haI hcI).mul_continuousOn hg.continuousOn
    have hsub : Ioo a c ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo ha hc
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo a c)] fun y => f y * g y := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall (fun y hy => mul_nonneg (hf0 y (hsub hy)) (hprop y hy).1)
    rw [intervalIntegral.integral_of_le hac, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioo_of_le hac).1 hfi)
        hnn, ← lintegral_indicator measurableSet_Ioo, τ, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono (fun y => ?_)
    by_cases h : y ∈ Ioo a c
    swap
    · rw [indicator_of_notMem h]; exact zero_le
    have h2 := hprop y h
    rw [indicator_of_mem h, indicator_of_mem (hsub h),
      indicator_of_mem (show y ∈ {y | ¬ (cbeta v k y ≤ b ↔ y ≤ t)} from h2.2.2), wv,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← h2.2.1, mul_comm]
  rcases le_total t t' with h | h
  · refine key t t' (fun y => y - t) ht.1.le h hm.1.2 (by fun_prop) (fun y hy => ?_) ?_
    · have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hy.1, hy.2.trans_le hm.1.2⟩
      refine ⟨by linarith [hy.1], ?_, fun h' => ?_⟩
      · rw [abs_of_nonpos (by linarith [hy.1])]; ring
      · exact absurd (h'.1 ((hiff y hy').2 hy.2.le)) (not_le.2 hy.1)
    have hsub : Ioo t t' ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo ht.1.le hm.1.2
    have h3 := sq_le_moment_left h hL (dens_int hv.toValues (k := k) htI hm.1)
      (fun y hy => hf0 y (hsub hy)) (fun y hy => hfL y (hsub hy))
    rwa [← beta_sub hv.toValues htI hm.1, hX] at h3
  · refine key t' t (fun y => t - y) hm.1.1 h ht.2.le (by fun_prop) (fun y hy => ?_) ?_
    · have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hm.1.1.trans_lt hy.1, hy.2.trans ht.2⟩
      refine ⟨by linarith [hy.2], ?_, fun h' => ?_⟩
      · rw [abs_of_nonneg (by linarith [hy.2])]
      · exact absurd ((hiff y hy').1 (h'.2 hy.2.le)) (not_le.2 hy.1)
    have hsub : Ioo t' t ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hm.1.1 ht.2.le
    have h3 := sq_le_moment_right h hL (dens_int hv.toValues (k := k) hm.1 htI)
      (fun y hy => hf0 y (hsub hy)) (fun y hy => hfL y (hsub hy))
    rw [← beta_sub hv.toValues hm.1 htI, hX] at h3
    have e : (beta v k t - min b (beta v k 1))^2 = (min b (beta v k 1) - beta v k t)^2 := by ring
    rwa [e] at h3

/-- `E (min(b_i, β(1)) - β(t_i))² ≤ 2 (N-1)² v̄² ρ`, with `N = k+1`. -/
theorem theorem2 {vb : ℝ} (hvb : ∀ t ∈ Ioo (0:ℝ) 1, v t ≤ vb)
    (r : Fin (k+1) → ℝ → ℝ≥0∞) (hr : ∀ i, Measurable (r i))
    (hR : G.NoRegretR σ ρ v r) (i : Fin (k+1)) :
    ∫⁻ ω, ENNReal.ofReal ((min (G.b i ω) (beta v k 1) - beta v k (ω.2 i).1)^2) ∂(μ σ ρ k)
      ≤ ENNReal.ofReal (2 * k^2 * vb^2) * rho v r := by
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  have hvb0 : 0 < vb := (hv.pos (1/2) ⟨hhalf, by norm_num⟩).trans_le
    (hvb (1/2) ⟨hhalf, by norm_num⟩)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hC0 : (0:ℝ) < 2 * k^2 * vb^2 := by positivity
  rcases eq_or_ne (rho v r) ⊤ with htop | hrho
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC0).ne']; exact le_top
  obtain ⟨hmaster, hfin⟩ := master σ ρ hv hk G r hr hR i
  have hae := Measure.ae_ae_of_ae_prod (hfin hrho)
  set Q : S × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.2^k * (cR G ρ v i p - p.2)^2 / 2) with hQ
  set K : S × ℝ → ℝ≥0∞ := fun p =>
    wv v k p.2 * (Ej ρ (v := v) G i p - Lam v (cR G ρ v i p)) with hK
  have hQm : Measurable Q := Qm ρ hv hk G i
  have hKm : Measurable K := Km ρ hv hk G i
  have hQK : (∫⁻ p, Q p ∂(σ.prod τ)) + (∫⁻ p, K p ∂(σ.prod τ)) ≤ rho v r := by
    refine le_trans (le_trans ?_ (le_add_right le_rfl)) hmaster
    exact add_le_add le_rfl
      (Finset.single_le_sum (f := fun j => ∫⁻ p, wv v k p.2
        * (Ej ρ (v := v) G j p - Lam v (cR G ρ v j p)) ∂(σ.prod τ)) (fun _ _ => zero_le)
        (Finset.mem_univ i))
  -- one signal
  have hone : ∀ᵐ s ∂σ, ∫⁻ x, ENNReal.ofReal ((min (G.B i (s,x)) (beta v k 1)
        - beta v k x.1)^2) ∂(ν ρ)
      ≤ ENNReal.ofReal (2 * k^2 * vb^2) * ((∫⁻ y, Q (s,y) ∂τ) + ∫⁻ y, K (s,y) ∂τ) := by
    filter_upwards [hae] with s hs
    set M : Set (ℝ × (ℝ × R)) := {p | ¬ (cbeta v k p.1 ≤ G.B i (s, p.2) ↔ p.1 ≤ p.2.1)} with hM
    have hMm : MeasurableSet M := by
      have a : MeasurableSet {p : ℝ × (ℝ × R) | cbeta v k p.1 ≤ G.B i (s, p.2)} :=
        measurableSet_le ((cbeta_cont hv.toValues).measurable.comp measurable_fst)
          ((G.hBm i).comp (measurable_const.prodMk measurable_snd))
      have b : MeasurableSet {p : ℝ × (ℝ × R) | p.1 ≤ p.2.1} :=
        measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)
      exact (a.mem.iff b.mem).not.setOf
    set F : ℝ × (ℝ × R) → ℝ≥0∞ :=
      M.indicator (fun p => ENNReal.ofReal |p.2.1 - p.1| * wv v k p.1) with hF
    have hFm : Measurable F :=
      (((measurable_fst.comp measurable_snd).sub measurable_fst).norm.ennreal_ofReal.mul
        ((wvm hv).comp measurable_fst)).indicator hMm
    have h1 : ∫⁻ x, ENNReal.ofReal ((min (G.B i (s,x)) (beta v k 1) - beta v k x.1)^2) ∂(ν ρ)
        ≤ ENNReal.ofReal (2 * (k*vb)) * ∫⁻ x, ∫⁻ y, F (y,x) ∂τ ∂(ν ρ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ν_ae_fst ρ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem] with x hx
      exact layer_sq hv hk hvb (G.hB0 i _) hx
    have hsw : ∫⁻ x, ∫⁻ y, F (y,x) ∂τ ∂(ν ρ) = ∫⁻ y, ∫⁻ x, F (y,x) ∂(ν ρ) ∂τ :=
      (lintegral_lintegral_swap (f := fun y x => F (y,x)) hFm.aemeasurable).symm
    have h2 : ∀ᵐ y ∂τ, ∫⁻ x, F (y,x) ∂(ν ρ)
        ≤ ENNReal.ofReal (k*vb) * Q (s,y) + ENNReal.ofReal vb * K (s,y) := by
      filter_upwards [hs, τ_ae_mem] with y hy hyI
      obtain ⟨hc, _⟩ := level_R ρ hv hk G s hyI hy
      obtain ⟨hc0, hc1, _⟩ := hc i
      set A : Set (ℝ × R) := {x | cbeta v k y ≤ G.B i (s, x)} with hA
      have hAm : MeasurableSet A :=
        measurableSet_le measurable_const ((G.hBm i).comp measurable_prodMk_left)
      have hmass : (ν ρ).real A = 1 - cR G ρ v i (s,y) := by
        have e : A = {x | G.B i (s, x) < cbeta v k y}ᶜ := by ext x; simp [hA, not_lt]
        rw [e]
        exact probReal_compl_eq_one_sub
          (measurableSet_lt ((G.hBm i).comp measurable_prodMk_left) measurable_const)
      have hEf : ∫⁻ x, A.indicator (fun x => gv v x.1) x ∂(ν ρ) ≠ ⊤ := by
        intro h
        refine hy ?_
        have hsum : ∑ j, Ej ρ (v := v) G j (s, y) = ⊤ :=
          ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ _, h⟩
        have hwv0 : wv v k y ≠ 0 := by
          have := hv.pos y hyI
          have := hyI.1
          exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
        unfold Fs; dsimp only
        rw [hsum, ENNReal.mul_top hwv0, add_top]
      have hG := Gbound ρ hv hvb hAm hc0 hc1 hmass hEf hyI
      have eF : ∫⁻ x, F (y,x) ∂(ν ρ)
          = wv v k y * ∫⁻ x, {x : ℝ × R | ¬ (x ∈ A ↔ y ≤ x.1)}.indicator
              (fun x => ENNReal.ofReal |x.1 - y|) x ∂(ν ρ) := by
        rw [← lintegral_const_mul' _ _ (by unfold wv; exact ENNReal.ofReal_ne_top)]
        refine lintegral_congr (fun x => ?_)
        by_cases h : (y,x) ∈ M
        · have h' : x ∈ {x : ℝ × R | ¬ (x ∈ A ↔ y ≤ x.1)} := h
          rw [hF, indicator_of_mem h, indicator_of_mem h', mul_comm]
        · have h' : x ∉ {x : ℝ × R | ¬ (x ∈ A ↔ y ≤ x.1)} := h
          rw [hF, indicator_of_notMem h, indicator_of_notMem h', mul_zero]
      rw [eF]
      refine (mul_le_mul_right hG _).trans ?_
      rw [mul_add]
      refine add_le_add ?_ (le_of_eq ?_)
      · have hw : wv v k y ≤ ENNReal.ofReal (k*vb) * ENNReal.ofReal (y^k) := by
          rw [wv, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 := v_le_mul hv hvb hyI
          have h4 : (0:ℝ) ≤ k * y^(k-1) := by have := hyI.1; positivity
          have h5 := mul_le_mul_of_nonneg_left h3 h4
          have e : y^k = y^(k-1) * y := by rw [← pow_succ, Nat.sub_add_cancel hk]
          rw [e]; linear_combination h5
        refine (mul_le_mul_left hw _).trans (le_of_eq ?_)
        rw [mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hyI.1.le k)]
        simp only [hQ]
        rw [show y^k * ((cR G ρ v i (s,y) - y)^2/2) = y^k * (cR G ρ v i (s,y) - y)^2/2 by ring]
      · simp only [hK]
        have : ∫⁻ x, A.indicator (fun x => gv v x.1) x ∂(ν ρ) = Ej ρ (v := v) G i (s,y) := rfl
        rw [this]; ring
    have hQs : Measurable (fun y => Q (s,y)) := hQm.comp measurable_prodMk_left
    have hKs : Measurable (fun y => K (s,y)) := hKm.comp measurable_prodMk_left
    refine h1.trans ?_
    rw [hsw]
    refine (mul_le_mul_right (lintegral_mono_ae h2) _).trans ?_
    rw [lintegral_add_left (show Measurable (fun y => ENNReal.ofReal (k*vb) * Q (s,y))
        from hQs.const_mul _), lintegral_const_mul _ hQs,
      lintegral_const_mul _ hKs, mul_add, mul_add,
      ← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _),
      ← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))) _)
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have : (k:ℝ) ≤ k^2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right this (sq_nonneg vb)
    nlinarith
  -- integrate over the signal
  have hm : Measurable (fun p : S × (ℝ × R) =>
      ENNReal.ofReal ((min (G.B i p) (beta v k 1) - beta v k (max 0 (min p.2.1 1)))^2)) :=
    ((((G.hBm i).min measurable_const).sub ((cbeta_cont hv.toValues).measurable.comp
      (measurable_fst.comp measurable_snd))).pow_const 2).ennreal_ofReal
  have htypes : ∀ᵐ ω ∂(μ σ ρ k), (ω.2 i).1 ∈ Ioo (0:ℝ) 1 :=
    (marg σ ρ i).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_snd (μ := σ) (ν := ν ρ)).ae
        (ν_ae_fst ρ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem))
  have e1 : ∫⁻ ω, ENNReal.ofReal ((min (G.b i ω) (beta v k 1) - beta v k (ω.2 i).1)^2) ∂(μ σ ρ k)
      = ∫⁻ s, ∫⁻ x, ENNReal.ofReal ((min (G.B i (s,x)) (beta v k 1) - beta v k x.1)^2)
          ∂(ν ρ) ∂σ := by
    have e2 : ∫⁻ ω, ENNReal.ofReal ((min (G.b i ω) (beta v k 1) - beta v k (ω.2 i).1)^2)
          ∂(μ σ ρ k)
        = ∫⁻ ω, ENNReal.ofReal ((min (G.B i (ω.1, ω.2 i)) (beta v k 1)
            - beta v k (max 0 (min (ω.2 i).1 1)))^2) ∂(μ σ ρ k) := by
      refine lintegral_congr_ae ?_
      filter_upwards [htypes] with ω h
      rw [clamp_eq (Ioo_subset_Icc_self h)]; rfl
    rw [e2, lint_marg σ ρ i _ hm]
    refine lintegral_congr (fun s => lintegral_congr_ae ?_)
    filter_upwards [ν_ae_fst ρ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem] with x hx
    rw [clamp_eq (Ioo_subset_Icc_self hx)]
  rw [e1]
  refine (lintegral_mono_ae hone).trans ?_
  have hQi : Measurable (fun s => ∫⁻ y, Q (s,y) ∂τ) := hQm.lintegral_prod_right'
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hQi,
    ← lintegral_prod Q hQm.aemeasurable, ← lintegral_prod K hKm.aemeasurable]
  exact mul_le_mul_right hQK _

/-- The expected overbid above `β(1)` is at most `v̄ ρ`. -/
theorem overbid {vb : ℝ} (hvb : ∀ t ∈ Ioo (0:ℝ) 1, v t ≤ vb)
    (r : Fin (k+1) → ℝ → ℝ≥0∞) (hr : ∀ i, Measurable (r i))
    (hR : G.NoRegretR σ ρ v r) (i : Fin (k+1)) :
    ∫⁻ ω, ENNReal.ofReal (G.b i ω - beta v k 1) ∂(μ σ ρ k) ≤ ENNReal.ofReal vb * rho v r := by
  have h := (master σ ρ hv hk G r hr hR i).1
  have h1 : ∫⁻ ω, ENNReal.ofReal (G.b i ω - beta v k 1) * gv v (ω.2 i).1 ∂(μ σ ρ k)
      ≤ rho v r := by
    refine le_trans (le_trans ?_ (le_add_left le_rfl)) h
    exact Finset.single_le_sum (f := fun j => ∫⁻ ω, ENNReal.ofReal (G.b j ω - beta v k 1)
      * gv v (ω.2 j).1 ∂(μ σ ρ k)) (fun _ _ => zero_le) (Finset.mem_univ i)
  refine le_trans ?_ (mul_le_mul_right h1 (ENNReal.ofReal vb))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  have htypes : ∀ᵐ ω ∂(μ σ ρ k), (ω.2 i).1 ∈ Ioo (0:ℝ) 1 :=
    (marg σ ρ i).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_snd (μ := σ) (ν := ν ρ)).ae
        (ν_ae_fst ρ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem))
  filter_upwards [htypes] with ω ht
  have hvt := hv.pos _ ht
  have h2 : 1 ≤ ENNReal.ofReal vb * gv v (ω.2 i).1 := by
    rw [gv, ← ENNReal.ofReal_mul (hvt.le.trans (hvb _ ht)), ENNReal.one_le_ofReal,
      ← div_eq_mul_inv, one_le_div hvt]
    exact hvb _ ht
  rw [mul_left_comm]
  exact le_mul_of_one_le_right' h2

/-- The bid itself, when bids are at most `B`. -/
theorem theorem2_bid {vb B : ℝ} (hvb : ∀ t ∈ Ioo (0:ℝ) 1, v t ≤ vb)
    (r : Fin (k+1) → ℝ → ℝ≥0∞) (hr : ∀ i, Measurable (r i))
    (hR : G.NoRegretR σ ρ v r) (i : Fin (k+1)) (hB : ∀ y, G.B i y ≤ B) :
    ∫⁻ ω, ENNReal.ofReal ((G.b i ω - beta v k (ω.2 i).1)^2) ∂(μ σ ρ k)
      ≤ (ENNReal.ofReal (2 * k^2 * vb^2) + ENNReal.ofReal (2*B) * ENNReal.ofReal vb) * rho v r := by
  have htypes : ∀ᵐ ω ∂(μ σ ρ k), (ω.2 i).1 ∈ Ioo (0:ℝ) 1 :=
    (marg σ ρ i).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_snd (μ := σ) (ν := ν ρ)).ae
        (ν_ae_fst ρ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem))
  have h2 := theorem2 σ ρ hv hk G hvb r hr hR i
  have h3 := overbid σ ρ hv hk G hvb r hr hR i
  have hm : Measurable (fun ω => ENNReal.ofReal (2*B) * ENNReal.ofReal (G.b i ω - beta v k 1)) :=
    measurable_const.mul ((G.bm i).sub measurable_const).ennreal_ofReal
  have h4 : ∫⁻ ω, ENNReal.ofReal ((G.b i ω - beta v k (ω.2 i).1)^2) ∂(μ σ ρ k)
      ≤ (∫⁻ ω, ENNReal.ofReal ((min (G.b i ω) (beta v k 1) - beta v k (ω.2 i).1)^2) ∂(μ σ ρ k))
        + ∫⁻ ω, ENNReal.ofReal (2*B) * ENNReal.ofReal (G.b i ω - beta v k 1) ∂(μ σ ρ k) := by
    rw [← lintegral_add_right _ hm]
    refine lintegral_mono_ae ?_
    filter_upwards [htypes] with ω ht
    have htI := Ioo_subset_Icc_self ht
    have h1m : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hb0 : 0 ≤ G.b i ω := G.hB0 i _
    have hbB : G.b i ω ≤ B := hB _
    rcases le_total (G.b i ω) (beta v k 1) with h | h
    · rw [min_eq_left h]; exact le_add_right le_rfl
    rw [min_eq_right h, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (sq_nonneg _)
      (mul_nonneg (by linarith) (sub_nonneg.2 h))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hβt := beta_nonneg hv.toValues hk htI
    have hβ1 : beta v k (ω.2 i).1 ≤ beta v k 1 :=
      (beta_strict hv.toValues hk).monotoneOn htI h1m htI.2
    have h5 : 0 ≤ G.b i ω - beta v k 1 := sub_nonneg.2 h
    nlinarith
  refine h4.trans ?_
  rw [add_mul, mul_assoc (ENNReal.ofReal (2*B))]
  refine add_le_add h2 ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right h3 _

/-! ## Corollaries -/

/-- `ρ = 0` gives the equilibrium (no bound on `v` needed). -/
theorem rho_zero (r : Fin (k+1) → ℝ → ℝ≥0∞) (hr : ∀ i, Measurable (r i))
    (hR : G.NoRegretR σ ρ v r) (h0 : rho v r = 0) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1 := by
  refine allpay_unique σ ρ hv hk G (fun i => ?_)
  have hi : ∫⁻ t, r i t * gv v t ∂τ = 0 :=
    Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_univ i)
  have h := (lintegral_eq_zero_iff (show Measurable (fun t => r i t * gv v t)
    from (hr i).mul (gvm hv))).1 hi
  filter_upwards [hR i, h, τ_ae_mem] with t ht hz htI
  have hg : gv v t ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 (hv.pos t htI))).ne'
  have : r i t = 0 := (mul_eq_zero.1 hz).resolve_right hg
  rwa [this, add_zero] at ht

/-- Regret at most `ε` against `β(t)` and a non-negative payoff give `r ≤ min(ε, v)`. -/
lemma noRegretR_of_eps {ε : ℝ}
    (hR : ∀ i, ∀ᵐ t ∂τ, ENNReal.ofReal (v t) * G.H σ ρ i (beta v k t) + G.Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal (beta v k t) + ENNReal.ofReal ε)
    (hIR : ∀ i, ∀ᵐ t ∂τ, G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) * G.W σ ρ i t) :
    G.NoRegretR σ ρ v (fun _ t => min (ENNReal.ofReal ε) (ENNReal.ofReal (v t))) := by
  intro i
  filter_upwards [hR i, hIR i] with t h1 h2
  rw [← min_add_add_left]
  refine le_min h1 ?_
  have h3 : G.H σ ρ i (beta v k t) ≤ 1 := prob_le_one
  refine (add_le_add (mul_le_of_le_one_right' h3) h2).trans ?_
  rw [add_comm]
  exact add_le_add (le_add_right le_rfl) le_rfl

end Dist

/-! ## Uniform values -/

lemma lint_min {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∫⁻ t, min (ENNReal.ofReal ε) (ENNReal.ofReal t) * gv (fun t => t) t ∂τ
      ≤ ENNReal.ofReal (ε * (1 - Real.log ε)) := by
  have hinv : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := measurable_inv.ennreal_ofReal
  have hle : ∀ᵐ t ∂τ, min (ENNReal.ofReal ε) (ENNReal.ofReal t) * gv (fun t => t) t
      ≤ (Iio ε).indicator (fun _ => 1) t
        + ENNReal.ofReal ε * (Ici ε).indicator (fun t => ENNReal.ofReal t⁻¹) t := by
    filter_upwards [τ_ae_mem] with t ht
    rcases lt_or_ge t ε with h | h
    · rw [indicator_of_mem (show t ∈ Iio ε from h)]
      refine le_trans (le_trans (mul_le_mul_left (min_le_right _ _) _) (le_of_eq ?_))
        (le_add_right le_rfl)
      rw [gv, ← ENNReal.ofReal_mul ht.1.le, mul_inv_cancel₀ ht.1.ne', ENNReal.ofReal_one]
    · rw [indicator_of_notMem (show t ∉ Iio ε from not_lt.2 h),
        indicator_of_mem (show t ∈ Ici ε from h), zero_add]
      exact mul_le_mul_left (min_le_left _ _) _
  refine (lintegral_mono_ae hle).trans ?_
  have hlog : Real.log ε ≤ 0 := Real.log_nonpos h0.le h1
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Iio),
    lintegral_indicator_const measurableSet_Iio, τ_Iio h0.le h1, one_mul,
    lintegral_const_mul _ (hinv.indicator measurableSet_Ici), lint_inv h0 h1,
    ← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_add h0.le
      (mul_nonneg h0.le (neg_nonneg.2 hlog))]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- Uniform values, regret at most `ε`: `E (min(b_i, β(1)) - β(t_i))² ≤ 2 (N-1)² N ε (1 + ln(1/ε))`. -/
theorem uniform_eps (hk : 1 ≤ k) (G : Play k S R) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hR : ∀ i, ∀ᵐ t ∂τ, ENNReal.ofReal t * G.H σ ρ i (beta (fun t => t) k t) + G.Pay σ ρ i t
      ≤ ENNReal.ofReal t * G.W σ ρ i t + ENNReal.ofReal (beta (fun t => t) k t) + ENNReal.ofReal ε)
    (hIR : ∀ i, ∀ᵐ t ∂τ, G.Pay σ ρ i t ≤ ENNReal.ofReal t * G.W σ ρ i t) (i : Fin (k+1)) :
    ∫⁻ ω, ENNReal.ofReal ((min (G.b i ω) (k/(k+1)) - k/(k+1) * (ω.2 i).1^(k+1))^2) ∂(μ σ ρ k)
      ≤ ENNReal.ofReal (2 * k^2 * ((k+1) * (ε * (1 - Real.log ε)))) := by
  have h := theorem2 σ ρ admissible_id hk G (vb := 1) (fun t ht => ht.2.le) _
    (fun _ => measurable_const.min measurable_id.ennreal_ofReal)
    (noRegretR_of_eps σ ρ admissible_id hk G (ε := ε) hR hIR) i
  have e : ∀ t : ℝ, beta (fun t => t) k t = k/(k+1) * t^(k+1) := fun t => beta_id t hk
  simp only [e, one_pow, mul_one] at h
  refine h.trans ?_
  have hr : rho (k := k) (fun t => t) (fun _ t => min (ENNReal.ofReal ε) (ENNReal.ofReal t))
      ≤ ENNReal.ofReal ((k+1) * (ε * (1 - Real.log ε))) := by
    unfold rho
    refine (Finset.sum_le_sum (fun _ _ => lint_min h0 h1)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (k:ℝ)+1), ← ENNReal.ofReal_natCast (k+1)]
    push_cast; rfl
  rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * (k:ℝ)^2)]
  exact mul_le_mul_right hr _

/-- Two bidders, uniform values: `E (min(b_i,1/2) - t_i²/2)² ≤ 2ρ`. -/
theorem uniform_two (G : Play 1 S R) (r : Fin 2 → ℝ → ℝ≥0∞) (hr : ∀ i, Measurable (r i))
    (hR : G.NoRegretR σ ρ (fun t => t) r) (i : Fin 2) :
    ∫⁻ ω, ENNReal.ofReal ((min (G.b i ω) (1/2) - (ω.2 i).1^2/2)^2) ∂(μ σ ρ 1)
      ≤ 2 * rho (fun t => t) r := by
  have h := theorem2 σ ρ admissible_id le_rfl G (vb := 1) (fun t ht => ht.2.le) r hr hR i
  have e : ∀ t : ℝ, beta (fun t => t) 1 t = t^2/2 := fun t => by
    rw [beta_id t le_rfl]; norm_num; ring
  simp only [e] at h
  norm_num at h ⊢
  exact h

/-- Three bidders, uniform values: `E (min(b_i,2/3) - 2t_i³/3)² ≤ 8ρ`. -/
theorem uniform_three (G : Play 2 S R) (r : Fin 3 → ℝ → ℝ≥0∞) (hr : ∀ i, Measurable (r i))
    (hR : G.NoRegretR σ ρ (fun t => t) r) (i : Fin 3) :
    ∫⁻ ω, ENNReal.ofReal ((min (G.b i ω) (2/3) - 2*(ω.2 i).1^3/3)^2) ∂(μ σ ρ 2)
      ≤ 8 * rho (fun t => t) r := by
  have h := theorem2 σ ρ admissible_id (k := 2) (by norm_num) G (vb := 1)
    (fun t ht => ht.2.le) r hr hR i
  have e : ∀ t : ℝ, beta (fun t => t) 2 t = 2*t^3/3 := fun t => by
    rw [beta_id t (by norm_num)]; norm_num; ring
  simp only [e] at h
  norm_num at h ⊢
  exact h

/-! ## Non-vacuity: usual play -/

/-- The usual equilibrium satisfies the hypotheses with `r = 0`, and has non-negative payoff. -/
theorem usual_instance {v : ℝ → ℝ} (hv : Values v) (hk : 1 ≤ k) :
    (usualPlay k S R v hv hk).NoRegretR σ ρ v (fun _ _ => 0) ∧
    rho (k := k) v (fun _ _ => 0) = 0 ∧
    ∀ i, ∀ᵐ t ∂τ, (usualPlay k S R v hv hk).Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * (usualPlay k S R v hv hk).W σ ρ i t := by
  refine ⟨fun i => ?_, by simp [rho], fun i => ?_⟩
  · filter_upwards [usualPlay_weak σ ρ hv hk i] with t ht
    rwa [add_zero]
  · have h := usualPlay_usual σ ρ hv hk i 0 le_rfl _
      (devPlay_dev (usualPlay k S R v hv hk) i le_rfl)
    filter_upwards [h] with t ht
    rw [ENNReal.ofReal_zero, add_zero] at ht
    exact le_trans (le_add_left le_rfl) ht

end AP

namespace AP

/-! ## Sharpness: two bidders, uniform values, everybody bids `β((1-ε)t)` -/

noncomputable def shaded (ε : ℝ) : Play 1 Unit Unit :=
  mkPlay (fun _ z => (1-ε)^2/2 * (max 0 (min z.2.1 1))^2)
    (fun _ => (measurable_const.mul (((measurable_const.max
      ((measurable_fst.comp measurable_snd).min measurable_const))).pow_const 2)))
    (fun _ _ => by positivity)

lemma shaded_real {ε t h : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1/2) (ht : t ∈ Ioo (0:ℝ) 1)
    (hh : h ≤ 1) (hh2 : t < 1-ε → h ≤ t/(1-ε)) :
    t * h + (1-ε)^2/2 * t^2 ≤ t * t + t^2/2 + 3*ε^2*t := by
  have ht0 := ht.1
  set a := 1 - ε with ha
  have ha0 : 1/2 ≤ a := by rw [ha]; linarith
  have hε : ε = 1 - a := by rw [ha]; ring
  have ha1 : a < 1 := by rw [ha]; linarith
  rcases lt_or_ge t a with hc | hc
  · have h2 := mul_le_mul_of_nonneg_left (hh2 hc) ht0.le
    have key : t * (t/a) + a^2/2 * t^2 ≤ t * t + t^2/2 + 3*ε^2*t^2 := by
      have e : t * (t/a) = t^2 * a⁻¹ := by rw [div_eq_mul_inv]; ring
      have hinv : a⁻¹ + a^2/2 ≤ 3/2 + 3*ε^2 := by
        have ha' : 0 < a := by linarith
        rw [inv_eq_one_div, div_add_div _ _ ha'.ne' two_ne_zero,
          div_le_iff₀ (by positivity), hε]
        have h3 : 0 ≤ (1-a)^2 * (5*a - 2) := mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith
      have := mul_le_mul_of_nonneg_left hinv (sq_nonneg t)
      rw [e]; linear_combination this
    have h3 : 3*ε^2*t^2 ≤ 3*ε^2*t := by
      have : t^2 ≤ t := by rw [sq]; exact mul_le_of_le_one_left ht0.le ht.2.le
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  · have h2 := mul_le_mul_of_nonneg_left hh ht0.le
    have key : 1 + a^2/2 * t ≤ 3/2 * t + 3*ε^2 := by
      have h3 : 0 ≤ (t - a) * (3 - a^2) := by
        have : a^2 ≤ 1 := pow_le_one₀ (by linarith) ha1.le
        exact mul_nonneg (sub_nonneg.2 hc) (by linarith)
      have h4 : 0 ≤ (1-a)^2 * (4 - a) := mul_nonneg (sq_nonneg _) (by linarith)
      rw [hε]; nlinarith
    have := mul_le_mul_of_nonneg_left key ht0.le
    nlinarith

/-- The play has regret of order `ε²` and mean squared distance of order `ε²`. -/
theorem sharp {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1/2) :
    ∃ r : Fin 2 → ℝ → ℝ≥0∞, (∀ i, Measurable (r i)) ∧
      (shaded ε).NoRegretR (Measure.dirac ()) (Measure.dirac ()) (fun t => t) r ∧
      (∀ i, ∀ᵐ t ∂τ, (shaded ε).Pay (Measure.dirac ()) (Measure.dirac ()) i t
        ≤ ENNReal.ofReal t * (shaded ε).W (Measure.dirac ()) (Measure.dirac ()) i t) ∧
      rho (fun t => t) r ≤ ENNReal.ofReal (6*ε^2) ∧
      ∀ i, ENNReal.ofReal (ε^2/20) ≤ ∫⁻ ω, ENNReal.ofReal
        ((min ((shaded ε).b i ω) (beta (fun t => t) 1 1) - beta (fun t => t) 1 (ω.2 i).1)^2)
          ∂(μ (Measure.dirac ()) (Measure.dirac ()) 1) := by
  set σ : Measure Unit := Measure.dirac () with hσ
  set G := shaded ε with hG
  have hβ : ∀ t : ℝ, beta (fun t => t) 1 t = t^2/2 := fun t => by
    rw [beta_id t le_rfl]; norm_num; ring
  have hcl : ∀ {t : ℝ}, t ∈ Ioo (0:ℝ) 1 → max 0 (min t 1) = t := fun ht =>
    clamp_eq (Ioo_subset_Icc_self ht)
  have hB : ∀ j y, G.B j y = (1-ε)^2/2 * (max 0 (min y.2.1 1))^2 := fun _ _ => rfl
  have ha0 : 0 < 1 - ε := by linarith
  have hfull : ∀ ω, ∑ j, G.q j ω = 1 := fun ω =>
    evenTie_sum (k := 1) (S := Unit) (R := Unit) (fun _ z => (1-ε)^2/2 * (max 0 (min z.2.1 1))^2) ω
  have hPay : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, G.Pay σ σ i t = ENNReal.ofReal ((1-ε)^2/2 * t^2) := by
    intro i t ht
    have : ∀ ω, G.b i (upd i t ω) = (1-ε)^2/2 * t^2 := fun ω => by
      rw [Play.b, hB]; simp [upd, hcl ht]
    simp only [Play.Pay, this, lintegral_const, measure_univ, mul_one]
  have hW : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, ENNReal.ofReal t ≤ G.W σ σ i t := by
    intro i t ht
    have h : μ σ σ 1 {ω | ∀ j, j ≠ i → (ω.2 j).1 ∈ Iio t} = ENNReal.ofReal t := by
      have : {ω : Unit × (Fin 2 → ℝ × Unit) | ∀ j, j ≠ i → (ω.2 j).1 ∈ Iio t}
          = univ ×ˢ {y : Fin 2 → ℝ × Unit | ∀ j, j ≠ i → (y j).1 ∈ Iio t} := by ext ω; simp
      rw [this, μ, Measure.prod_prod, measure_univ, one_mul, π_others σ i measurableSet_Iio,
        τ_Iio ht.1.le ht.2.le, pow_one]
    have hsm : MeasurableSet {ω : Unit × (Fin 2 → ℝ × Unit) | ∀ j, j ≠ i → (ω.2 j).1 ∈ Iio t} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
        measurableSet_Iio.preimage (measurable_fst.comp ((measurable_pi_apply j).comp
          measurable_snd))))
    rw [← h, Play.W, ← lintegral_indicator_one hsm]
    refine lintegral_mono (fun ω => ?_)
    by_cases hω : ω ∈ {ω : Unit × (Fin 2 → ℝ × Unit) | ∀ j, j ≠ i → (ω.2 j).1 ∈ Iio t}
    swap
    · rw [indicator_of_notMem hω]; exact zero_le
    rw [indicator_of_mem hω, Pi.one_apply]
    have hz : ∀ j, j ≠ i → G.q j (upd i t ω) = 0 := by
      intro j hj
      by_contra hne
      have h2 := G.hqw j _ hne i
      have e1 : (upd i t ω).2 j = ω.2 j := by simp [upd, Function.update_of_ne hj]
      have e2 : ((upd i t ω).2 i).1 = t := by simp [upd]
      rw [hB, hB, e1, e2, hcl ht] at h2
      have h3 : (ω.2 j).1 < t := hω j hj
      have h4 : max 0 (min (ω.2 j).1 1) < t := max_lt ht.1 ((min_le_left _ _).trans_lt h3)
      have h5 := pow_lt_pow_left₀ h4 (le_max_left _ _) two_ne_zero
      have h6 := mul_lt_mul_of_pos_left h5 (show 0 < (1-ε)^2/2 by positivity)
      exact absurd h2 (not_le.2 h6)
    have hq : G.q i (upd i t ω) = 1 := by
      rw [← hfull (upd i t ω)]
      exact (Finset.sum_eq_single i (fun j _ hj => hz j hj)
        (fun h => absurd (Finset.mem_univ i) h)).symm
    rw [hq, ENNReal.ofReal_one]
  have hH : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, t < 1-ε →
      G.H σ σ i (t^2/2) ≤ ENNReal.ofReal (t/(1-ε)) := by
    intro i t ht hc
    have hx0 : 0 ≤ t/(1-ε) := div_nonneg ht.1.le ha0.le
    have hx1 : t/(1-ε) < 1 := (div_lt_one ha0).2 hc
    have h := others_le σ σ (k := 1) i hx0 hx1.le
    rw [pow_one] at h
    rw [← h, Play.H]
    refine measure_mono (fun ω hω j hj => ?_)
    have h2 : G.b j ω < t^2/2 := hω j hj
    rw [Play.b, hB] at h2
    change (ω.2 j).1 ≤ t/(1-ε)
    by_contra hcon
    have h3 : t/(1-ε) ≤ max 0 (min (ω.2 j).1 1) :=
      le_max_of_le_right (le_min (le_of_lt (not_le.1 hcon)) hx1.le)
    have h4 := pow_le_pow_left₀ hx0 h3 2
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (1-ε)^2/2 by positivity)
    have e : (1-ε)^2/2 * (t/(1-ε))^2 = t^2/2 := by field_simp
    rw [e] at h5
    exact absurd h2 (not_lt.2 h5)
  refine ⟨fun _ t => ENNReal.ofReal (3*ε^2*t), fun _ => (measurable_const.mul
    measurable_id).ennreal_ofReal, fun i => ?_, fun i => ?_, ?_, fun i => ?_⟩
  · filter_upwards [τ_ae_mem] with t ht
    have ht0 := ht.1.le
    set h : ℝ := (G.H σ σ i (t^2/2)).toReal with hh
    have hHfin : G.H σ σ i (t^2/2) ≠ ⊤ := measure_ne_top _ _
    have hh1 : h ≤ 1 := by
      rw [hh, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have hh2 : t < 1-ε → h ≤ t/(1-ε) := fun hc => by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hH i t ht hc)
      rwa [ENNReal.toReal_ofReal (div_nonneg ht0 ha0.le)] at this
    have key := shaded_real h0 h1 ht hh1 hh2
    have hh0 : 0 ≤ h := ENNReal.toReal_nonneg
    rw [hβ, hPay i t ht, show G.H σ σ i (t^2/2) = ENNReal.ofReal h from
      (ENNReal.ofReal_toReal hHfin).symm, ← ENNReal.ofReal_mul ht0,
      ← ENNReal.ofReal_add (mul_nonneg ht0 hh0) (by positivity)]
    refine (ENNReal.ofReal_le_ofReal key).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ht0]
    exact add_le_add (add_le_add (mul_le_mul_right (hW i t ht) _) le_rfl) le_rfl
  · filter_upwards [τ_ae_mem] with t ht
    rw [hPay i t ht]
    refine le_trans ?_ (mul_le_mul_right (hW i t ht) _)
    rw [← ENNReal.ofReal_mul ht.1.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (1-ε)^2 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
    have := mul_le_mul_of_nonneg_right this (sq_nonneg t)
    nlinarith [sq_nonneg t]
  · have e : ∀ i : Fin 2, ∫⁻ t, ENNReal.ofReal (3*ε^2*t) * gv (fun t => t) t ∂τ
        = ENNReal.ofReal (3*ε^2) := by
      intro i
      have h2 : ∀ᵐ t ∂τ, ENNReal.ofReal (3*ε^2*t) * gv (fun t => t) t = ENNReal.ofReal (3*ε^2) := by
        filter_upwards [τ_ae_mem] with t ht
        have := ht.1
        rw [gv, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
      rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one]
    unfold rho
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by push_cast; ring))
  · set q := (1-ε)^2 with hq
    have hq1 : q ≤ 1 := pow_le_one₀ ha0.le (by linarith)
    have hq0 : 0 ≤ q := sq_nonneg _
    have htypes : ∀ᵐ ω ∂(μ σ σ 1), (ω.2 i).1 ∈ Ioo (0:ℝ) 1 :=
      (marg σ σ i).quasiMeasurePreserving.ae
        ((Measure.quasiMeasurePreserving_snd (μ := σ) (ν := ν σ)).ae
          (ν_ae_fst σ (P := fun t => t ∈ Ioo (0:ℝ) 1) τ_ae_mem))
    have e1 : ∫⁻ ω, ENNReal.ofReal
          ((min (G.b i ω) (beta (fun t => t) 1 1) - beta (fun t => t) 1 (ω.2 i).1)^2) ∂(μ σ σ 1)
        = ∫⁻ ω, 1 * ENNReal.ofReal ((1-q)^2/4 * ((ω.2 i).1)^4) ∂(μ σ σ 1) := by
      refine lintegral_congr_ae ?_
      filter_upwards [htypes] with ω ht
      have hb : G.b i ω = q/2 * (ω.2 i).1^2 := by rw [Play.b, hB, hcl ht]
      have hle : q/2 * (ω.2 i).1^2 ≤ 1^2/2 := by
        have h2 : (ω.2 i).1^2 ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
        have := mul_le_mul hq1 h2 (sq_nonneg _) zero_le_one
        linarith
      rw [one_mul, hb, hβ, hβ, min_eq_left hle]
      congr 1; ring
    have hgm : Measurable (fun t : ℝ => ENNReal.ofReal ((1-q)^2/4 * t^4)) :=
      by fun_prop
    have e2 := fubini_type σ σ (k := 1) i (fun _ => (1:ℝ≥0∞)) measurable_const
      (fun t : ℝ => ENNReal.ofReal ((1-q)^2/4 * t^4)) hgm
    simp only [mul_one, lintegral_const, measure_univ] at e2
    have e3 : ∫⁻ t, ENNReal.ofReal ((1-q)^2/4 * t^4) ∂τ = ENNReal.ofReal ((1-q)^2/20) := by
      have hi : IntegrableOn (fun t : ℝ => (1-q)^2/4 * t^4) (Ioc 0 1) :=
        (Continuous.integrableOn_Ioc (by fun_prop))
      rw [τ, setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun t => by positivity)),
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_pow]
      congr 1; norm_num; ring
    rw [e1, e2, e3]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ε ≤ 1 - q := by
      have : ε^2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_left h0.le (by linarith)
      rw [hq]; nlinarith
    have := pow_le_pow_left₀ h0.le h2 2
    linarith

/-- **The control.**  The distance bound is false with `ρ²` in place of `ρ`, whatever the
constant. -/
theorem no_square_bound (C : ℝ) :
    ¬ ∀ (G : Play 1 Unit Unit) (r : Fin 2 → ℝ → ℝ≥0∞), (∀ i, Measurable (r i)) →
      G.NoRegretR (Measure.dirac ()) (Measure.dirac ()) (fun t => t) r → ∀ i,
      ∫⁻ ω, ENNReal.ofReal
        ((min (G.b i ω) (beta (fun t => t) 1 1) - beta (fun t => t) 1 (ω.2 i).1)^2)
          ∂(μ (Measure.dirac ()) (Measure.dirac ()) 1) ≤ ENNReal.ofReal C * (rho (fun t => t) r)^2 := by
  intro h
  set D := max C 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  set ε := min (1/2 : ℝ) (1/(30*(D+1))) with hε
  have h0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have h1 : ε ≤ 1/2 := min_le_left _ _
  obtain ⟨r, hr, hR, _, hrho, hdist⟩ := sharp h0 h1
  have h2 := (hdist 0).trans (h _ r hr hR 0)
  have h3 : ENNReal.ofReal C * (rho (fun t => t) r)^2 ≤ ENNReal.ofReal (D * (6*ε^2)^2) := by
    rw [ENNReal.ofReal_mul hD0, ENNReal.ofReal_pow (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      (pow_le_pow_left' hrho 2)
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2.trans h3)
  have h5 : ε * (30*(D+1)) ≤ 1 := by
    have := min_le_right (1/2 : ℝ) (1/(30*(D+1)))
    rw [← hε, le_div_iff₀ (by positivity)] at this
    exact this
  have h6 : ε^2 * (900*(D+1)) ≤ 1 := by
    have h7 := pow_le_one₀ (n := 2) (by positivity) h5
    have h8 : ε^2 * (900*(D+1)) ≤ (ε * (30*(D+1)))^2 := by
      have : 0 ≤ ε^2 * (900*(D+1)) * D := by positivity
      nlinarith
    exact h8.trans h7
  have h9 : 0 < ε^2 := pow_pos h0 2
  have h10 : 1 ≤ 720 * D * ε^2 := by
    have : ε^2 * 1 ≤ ε^2 * (720 * D * ε^2) := by nlinarith
    exact le_of_mul_le_mul_left this h9
  nlinarith

end AP
