/-
S-distortion risk measures: pooling monotonicity [S-PM] is equivalent to senior-tranche
monotonicity [S-PE], with no continuity assumption on the S-distortion function.
(Question after Theorem 5 of Guo, Wang, Xia, Yang, arXiv:2506.13435v2.)
-/
import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Definitions -/

/-- The cube `[0,1]^s`. -/
def cube (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Icc (0:ℝ) 1}

/-- Average of the first `n` losses. -/
noncomputable def pool (n : ℕ) (x : ℕ → ℝ) : ℝ := (∑ i ∈ Finset.range n, x i) / n

/-- The S-distortion risk measure of a `[0,1]`-valued loss `X` of the sequence; `μ j` is the law of
the loss sequence under scenario `j`. -/
noncomputable def rho (g : (ι → ℝ) → ℝ) (μ : ι → Measure (ℕ → ℝ)) (X : (ℕ → ℝ) → ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, g (fun j => (μ j).real {x | u < X x})

/-- The senior tranche of the pool with attachment point `K`. -/
noncomputable def tranche (K : ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ := max (pool n x - K) 0 / (1 - K)

/-- Infinite exchangeable sequence of `[0,1]`-valued losses (its law). -/
structure Exch (μ : Measure (ℕ → ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  bdd : ∀ᵐ x ∂μ, ∀ i, x i ∈ Icc (0:ℝ) 1
  perm : ∀ σ : Equiv.Perm ℕ, (∃ N, ∀ i, N ≤ i → σ i = i) → μ.map (fun x i => x (σ i)) = μ

/-- Finite mixture of iid `[0,1]`-valued sequences: a special conditionally iid sequence. -/
def FinMix (μ : Measure (ℕ → ℝ)) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℝ≥0∞) (q : Fin m → Measure ℝ), ∑ k, w k = 1 ∧
    (∀ k, IsProbabilityMeasure (q k)) ∧ (∀ k, ∀ᵐ a ∂q k, a ∈ Icc (0:ℝ) 1) ∧
    μ = ∑ k, w k • Measure.infinitePi (fun _ : ℕ => q k)

/-- [S-PM] over a class `C` of loss-sequence laws. -/
def SPM (C : Measure (ℕ → ℝ) → Prop) (g : (ι → ℝ) → ℝ) : Prop :=
  ∀ μ : ι → Measure (ℕ → ℝ), (∀ j, C (μ j)) → ∀ n n' : ℕ, 1 ≤ n → n ≤ n' →
    rho g μ (pool n') ≤ rho g μ (pool n)

/-- [S-PE] over a class `C` of loss-sequence laws. -/
def SPE (C : Measure (ℕ → ℝ) → Prop) (g : (ι → ℝ) → ℝ) : Prop :=
  ∀ μ : ι → Measure (ℕ → ℝ), (∀ j, C (μ j)) → ∀ K ∈ Ico (0:ℝ) 1, ∀ n n' : ℕ, 1 ≤ n → n ≤ n' →
    rho g μ (tranche K n') ≤ rho g μ (tranche K n)

/-- The condition on `g`: in each variable concave on `(0,1)`, and submodular there. -/
structure Cond (g : (ι → ℝ) → ℝ) : Prop where
  conc : ∀ i, ∀ z ∈ cube ι, ConcaveOn ℝ (Ioo 0 1) (fun w => g (Function.update z i w))
  sub : ∀ i, ∀ z ∈ cube ι, ∀ z' ∈ cube ι, z' ≤ z →
    AntitoneOn (fun w => g (Function.update z i w) - g (Function.update z' i w)) (Ioo 0 1)

/-! ## Elementary facts -/

lemma update_mem {z : ι → ℝ} (hz : z ∈ cube ι) (i : ι) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    Function.update z i w ∈ cube ι := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hw
  · rw [Function.update_of_ne h]; exact hz j

lemma zero_mem : (0 : ι → ℝ) ∈ cube ι := fun _ => by simp
lemma one_mem : (1 : ι → ℝ) ∈ cube ι := fun _ => by simp

lemma g_bounds {g : (ι → ℝ) → ℝ} (hg : MonotoneOn g (cube ι)) {z : ι → ℝ} (hz : z ∈ cube ι) :
    g 0 ≤ g z ∧ g z ≤ g 1 :=
  ⟨hg zero_mem hz (fun i => (hz i).1), hg hz one_mem (fun i => (hz i).2)⟩

lemma slice_mono {g : (ι → ℝ) → ℝ} (hg : MonotoneOn g (cube ι)) {z : ι → ℝ} (hz : z ∈ cube ι)
    (i : ι) : MonotoneOn (fun w => g (Function.update z i w)) (Ioo 0 1) := by
  intro a ha b hb hab
  exact hg (update_mem hz i (Ioo_subset_Icc_self ha)) (update_mem hz i (Ioo_subset_Icc_self hb))
    (update_le_update_iff.2 ⟨hab, fun _ _ => le_rfl⟩)

/-- `g` composed with a nonincreasing curve in the cube is nonincreasing. -/
lemma comp_anti {g : (ι → ℝ) → ℝ} (hg : MonotoneOn g (cube ι)) {v : ℝ → ι → ℝ}
    (hv : Antitone v) (hc : ∀ t, v t ∈ cube ι) : Antitone (fun t => g (v t)) :=
  fun _ _ h => hg (hc _) (hc _) (hv h)

lemma comp_int {g : (ι → ℝ) → ℝ} (hg : MonotoneOn g (cube ι)) {v : ℝ → ι → ℝ}
    (hv : Antitone v) (hc : ∀ t, v t ∈ cube ι) (a b : ℝ) :
    IntervalIntegrable (fun t => g (v t)) volume a b :=
  (comp_anti hg hv hc).intervalIntegrable

/-! ## Right slopes of concave functions -/

noncomputable def rslope (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  sSup ((fun y => (h y - h w) / (y - w)) '' Ioo w 1)

section rslope
variable {h : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioo 0 1) h)
include hc

lemma slope_le_left {y w v : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (h1 : y < w) (h2 : w < v) : (h v - h w) / (v - w) ≤ (h w - h y) / (w - y) :=
  hc.slope_anti_adjacent hy hv h1 h2

lemma rslope_bdd {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) :
    BddAbove ((fun y => (h y - h w) / (y - w)) '' Ioo w 1) := by
  have h2 : w / 2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.1, hw.2]⟩
  refine ⟨(h w - h (w/2)) / (w - w/2), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact slope_le_left hc h2 ⟨hw.1.trans hy.1, hy.2⟩ (by linarith [hw.1]) hy.1

lemma le_rslope {w y : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo w 1) :
    (h y - h w) / (y - w) ≤ rslope h w :=
  le_csSup (rslope_bdd hc hw) ⟨y, hy, rfl⟩

lemma rslope_le {w y : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (hyw : y < w) :
    rslope h w ≤ (h w - h y) / (w - y) := by
  refine csSup_le (Set.Nonempty.image _ (nonempty_Ioo.2 hw.2)) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact slope_le_left hc hy ⟨hw.1.trans hv.1, hv.2⟩ hyw hv.1

lemma supergrad {w y : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    h y - h w ≤ rslope h w * (y - w) := by
  rcases lt_trichotomy y w with hlt | rfl | hlt
  · have := rslope_le hc hw hy hlt
    rw [le_div_iff₀ (sub_pos.2 hlt)] at this
    nlinarith
  · simp
  · have := le_rslope hc hw ⟨hlt, hy.2⟩
    rwa [div_le_iff₀ (sub_pos.2 hlt)] at this

lemma rslope_nonneg (hm : MonotoneOn h (Ioo 0 1)) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) :
    0 ≤ rslope h w := by
  have hy : (w+1)/2 ∈ Ioo w 1 := ⟨by linarith [hw.2], by linarith [hw.2]⟩
  refine le_trans (div_nonneg ?_ (by linarith [hy.1])) (le_rslope hc hw hy)
  exact sub_nonneg.2 (hm hw ⟨hw.1.trans hy.1, hy.2⟩ hy.1.le)

lemma rslope_mul_le {w L C : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hL : ∀ y ∈ Ioo (0:ℝ) 1, L ≤ h y)
    (hC : h w - L ≤ C) : rslope h w * w ≤ C := by
  have key : ∀ y ∈ Ioo (0:ℝ) w, rslope h w * (w - y) ≤ C := by
    intro y hy
    have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1, hy.2.trans hw.2⟩
    have := rslope_le hc hw hy' hy.2
    rw [le_div_iff₀ (sub_pos.2 hy.2)] at this
    linarith [hL y hy']
  have ht : Tendsto (fun y => rslope h w * (w - y)) (𝓝[>] 0) (𝓝 (rslope h w * w)) := by
    have : Continuous (fun y => rslope h w * (w - y)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hw.1] with y hy using key y hy

lemma rslope_anti (hm : MonotoneOn h (Ioo 0 1)) {w w' : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (hw' : w' ∈ Ioo (0:ℝ) 1) (hle : w' ≤ w) : rslope h w ≤ rslope h w' := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (rslope_le hc hw hw' hlt).trans (le_rslope hc hw' ⟨hlt, hw.2⟩)

end rslope

lemma rslope_sub {h k : ℝ → ℝ} (hk : ConcaveOn ℝ (Ioo 0 1) k)
    (hsub : AntitoneOn (fun w => h w - k w) (Ioo 0 1)) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) :
    rslope h w ≤ rslope k w := by
  refine csSup_le (Set.Nonempty.image _ (nonempty_Ioo.2 hw.2)) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine le_trans ?_ (le_rslope hk hw hy)
  have := hsub hw ⟨hw.1.trans hy.1, hy.2⟩ hy.1.le
  simp only at this
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hy.1).le

/-! ## A second mean value inequality -/

/-- If `ψ ≥ 0` is nondecreasing and every upper tail `∫_e^d D` is at most `T`,
then `∫_c^d ψ D ≤ ψ(d) T`. -/
lemma tail_weight {ψ D : ℝ → ℝ} {c d T : ℝ} (hcd : c ≤ d) (hψ : Monotone ψ) (h0 : ψ c = 0)
    (hD : Measurable D) (hDb : ∀ t, |D t| ≤ 1) (hT : ∀ e ∈ Icc c d, ∫ t in e..d, D t ≤ T) :
    ∫ t in c..d, ψ t * D t ≤ ψ d * T := by
  set R := ψ d with hR
  have hR0 : 0 ≤ R := h0 ▸ hψ hcd
  have hψm : Measurable ψ := hψ.measurable
  let F : ℝ → ℝ → ℝ := fun t u => if u < ψ t then D t else 0
  have hF : Measurable (Function.uncurry F) := by
    refine Measurable.ite (measurableSet_lt measurable_snd (hψm.comp measurable_fst)) ?_
      measurable_const
    exact hD.comp measurable_fst
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc 0 R))) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, F]
    split
    · exact hDb _
    · simp
  have step1 : ∫ t in c..d, ψ t * D t = ∫ t in Ioc c d, ∫ u in Ioc 0 R, F t u := by
    rw [intervalIntegral.integral_of_le hcd]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have h1 : 0 ≤ ψ t := h0 ▸ hψ ht.1.le
    have h2 : ψ t ≤ R := hψ ht.2
    have : (fun u => F t u) = (Iio (ψ t)).indicator (fun _ => D t) := by
      funext u; simp [F, indicator_apply]
    have hset : Ioc 0 R ∩ Iio (ψ t) = Ioo 0 (ψ t) := by
      ext u
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, b.le.trans h2⟩, b⟩
    simp only [this]
    rw [setIntegral_indicator measurableSet_Iio, hset]
    simp [h1]
  have step2 : ∀ u ∈ Ioc (0:ℝ) R, ∫ t in Ioc c d, F t u ≤ T := by
    intro u hu
    have hT0 : 0 ≤ T := by simpa using hT d ⟨hcd, le_rfl⟩
    have : (fun t => F t u) = ({t | u < ψ t}).indicator D := by
      funext t; simp [F, indicator_apply]
    rw [this, setIntegral_indicator (measurableSet_lt measurable_const hψm)]
    set U := Ioc c d ∩ {t | u < ψ t} with hU
    rcases U.eq_empty_or_nonempty with he | hne
    · simp [he, hT0]
    · have hbdd : BddBelow U := ⟨c, fun t ht => ht.1.1.le⟩
      set e := sInf U with he
      have hce : c ≤ e := le_csInf hne fun t ht => ht.1.1.le
      have hed : e ≤ d := by
        obtain ⟨t, ht⟩ := hne
        exact (csInf_le hbdd ht).trans ht.1.2
      have hae : U =ᵐ[volume] Ioc e d := by
        have h1 : Ioc e d ⊆ U := by
          intro t ht
          obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne ht.1
          exact ⟨⟨hce.trans_lt ht.1, ht.2⟩, hs.2.trans_le (hψ hst.le)⟩
        have h2 : U ⊆ Icc e d := fun t ht => ⟨csInf_le hbdd ht, ht.1.2⟩
        rw [eventuallyEq_set]
        filter_upwards [Measure.ae_ne volume e] with t ht
        exact ⟨fun h => ⟨lt_of_le_of_ne (h2 h).1 (Ne.symm ht), (h2 h).2⟩, fun h => h1 h⟩
      rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hed]
      exact hT e ⟨hce, hed⟩
  rw [step1, integral_integral_swap hint]
  have hb : ∫ u in Ioc 0 R, (∫ t in Ioc c d, F t u) ≤ ∫ _u in Ioc 0 R, T :=
    setIntegral_mono_on hint.integral_prod_right (integrable_const T) measurableSet_Ioc step2
  simpa [hR0] using hb

/-! ## The one-scenario comparison -/

lemma one_step {g : (ι → ℝ) → ℝ} (hg : MonotoneOn g (cube ι)) (hC : Cond g) (i : ι)
    {z : ℝ → ι → ℝ} (hz : Antitone z) (hzc : ∀ t, z t ∈ cube ι)
    {F G : ℝ → ℝ} (hF : Antitone F) (hG : Antitone G)
    (hF01 : ∀ t, F t ∈ Icc (0:ℝ) 1) (hG01 : ∀ t, G t ∈ Icc (0:ℝ) 1)
    {a : ℝ} (ha1 : a ≤ 1)
    (h0 : ∀ t, F t = 0 ↔ G t = 0)
    (h1 : ∀ᵐ t, F t = 1 ↔ G t = 1)
    (tail : ∀ b ∈ Icc a 1, ∫ t in b..1, G t ≤ ∫ t in b..1, F t) :
    ∫ t in a..1, g (Function.update (z t) i (G t))
      ≤ ∫ t in a..1, g (Function.update (z t) i (F t)) := by
  set vF : ℝ → ι → ℝ := fun t => Function.update (z t) i (F t) with hvF
  set vG : ℝ → ι → ℝ := fun t => Function.update (z t) i (G t) with hvG
  have mF : Antitone vF := fun s t h => update_le_update_iff.2 ⟨hF h, fun j _ => hz h j⟩
  have mG : Antitone vG := fun s t h => update_le_update_iff.2 ⟨hG h, fun j _ => hz h j⟩
  have cF : ∀ t, vF t ∈ cube ι := fun t => update_mem (hzc t) i (hF01 t)
  have cG : ∀ t, vG t ∈ cube ι := fun t => update_mem (hzc t) i (hG01 t)
  have iF := comp_int hg mF cF
  have iG := comp_int hg mG cG
  set Δ : ℝ → ℝ := fun t => g (vG t) - g (vF t) with hΔ
  have iΔ : ∀ p q, IntervalIntegrable Δ volume p q := fun p q => (iG p q).sub (iF p q)
  rw [← sub_nonpos, ← intervalIntegral.integral_sub (iG _ _) (iF _ _)]
  change ∫ t in a..1, Δ t ≤ 0
  set C := g 1 - g 0 with hCdef
  have hC0 : 0 ≤ C := sub_nonneg.2 (g_bounds hg one_mem).1
  have Δb : ∀ t, ‖Δ t‖ ≤ C := by
    intro t
    have p := g_bounds hg (cG t)
    have q := g_bounds hg (cF t)
    rw [Real.norm_eq_abs, abs_le]
    simp only [hΔ, hCdef]
    constructor <;> linarith [p.1, p.2, q.1, q.2]
  set S : Set ℝ := {t | t ∈ Ioo a 1 ∧ F t ∈ Ioo (0:ℝ) 1} with hS
  -- outside `S` the integrand vanishes
  have off : ∀ᵐ t, t ∈ Ioo a 1 → t ∉ S → Δ t = 0 := by
    filter_upwards [h1] with t ht hta htS
    have : F t = G t := by
      by_cases e0 : F t = 0
      · rw [e0, (h0 t).1 e0]
      · have e1 : F t = 1 := by
          by_contra e1
          exact htS ⟨hta, lt_of_le_of_ne (hF01 t).1 (Ne.symm e0), lt_of_le_of_ne (hF01 t).2 e1⟩
        rw [e1, ht.1 e1]
    simp [hΔ, hvF, hvG, this]
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine le_of_eq (intervalIntegral.integral_zero_ae ?_)
    rw [uIoc_of_le ha1]
    filter_upwards [off, Measure.ae_ne volume (1:ℝ)] with t ht ht1 hm
    exact ht ⟨hm.1, lt_of_le_of_ne hm.2 ht1⟩ (by simp [hSe])
  have hbb : BddBelow S := ⟨a, fun t ht => ht.1.1.le⟩
  have hba : BddAbove S := ⟨1, fun t ht => ht.1.2.le⟩
  set m := sInf S with hm
  set M := sSup S with hM
  have ham : a ≤ m := le_csInf hSne fun t ht => ht.1.1.le
  have hM1 : M ≤ 1 := csSup_le hSne fun t ht => ht.1.2.le
  have hmM : m ≤ M := by
    obtain ⟨t, ht⟩ := hSne
    exact (csInf_le hbb ht).trans (le_csSup hba ht)
  have zero : ∀ p q, a ≤ p → p ≤ q → q ≤ 1 → (∀ t ∈ Ioo p q, t ∉ S) → ∫ t in p..q, Δ t = 0 := by
    intro p q hp hpq hq h
    refine intervalIntegral.integral_zero_ae ?_
    rw [uIoc_of_le hpq]
    filter_upwards [off, Measure.ae_ne volume q] with t ht htq hm'
    have htq' : t < q := lt_of_le_of_ne hm'.2 htq
    exact ht ⟨hp.trans_lt hm'.1, htq'.trans_le hq⟩ (h t ⟨hm'.1, htq'⟩)
  have split : ∫ t in a..1, Δ t = ∫ t in m..M, Δ t := by
    have e1 := zero a m le_rfl ham (hmM.trans hM1)
      (fun t ht htS => (csInf_le hbb htS).not_gt ht.2)
    have e2 := zero M 1 (ham.trans hmM) hM1 le_rfl
      (fun t ht htS => (le_csSup hba htS).not_gt ht.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals (iΔ a m) (iΔ m 1),
      ← intervalIntegral.integral_add_adjacent_intervals (iΔ m M) (iΔ M 1), e1, e2]
    ring
  rw [split]
  rcases hmM.eq_or_lt with hmM | hmM
  · rw [hmM]; simp
  have inS : ∀ t ∈ Ioo m M, t ∈ S := by
    intro t ht
    obtain ⟨p, hp, hpt⟩ := exists_lt_of_csInf_lt hSne ht.1
    obtain ⟨q, hq, htq⟩ := exists_lt_of_lt_csSup hSne ht.2
    exact ⟨⟨hp.1.1.trans hpt, htq.trans hq.1.2⟩, hq.2.1.trans_le (hF htq.le),
      (hF hpt.le).trans_lt hp.2.2⟩
  -- estimate on compact subintervals
  have compact : ∀ c d, m < c → c ≤ d → d < M → ∫ t in c..d, Δ t ≤ C * (M - d) := by
    intro c d hmc hcd hdM
    have sub : ∀ t ∈ Icc c d, t ∈ S := fun t ht => inS t ⟨hmc.trans_le ht.1, ht.2.trans_lt hdM⟩
    set cl : ℝ → ℝ := fun t => max c (min d t) with hcl
    have clm : Monotone cl := fun s t h => max_le_max le_rfl (min_le_min le_rfl h)
    have clI : ∀ t, cl t ∈ Icc c d := fun t => ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
    have clid : ∀ t ∈ Icc c d, cl t = t := by
      intro t ht; simp only [hcl]; rw [min_eq_right ht.2, max_eq_right ht.1]
    have Gmem : ∀ t ∈ Ioo m M, G t ∈ Ioo (0:ℝ) 1 := by
      intro t ht
      have htS := inS t ht
      refine ⟨lt_of_le_of_ne (hG01 t).1 fun e => htS.2.1.ne' ((h0 t).2 e.symm), ?_⟩
      have : ∃ s ∈ Ioo m t, F s = 1 ↔ G s = 1 := by
        by_contra hh
        push Not at hh
        have hsub : Ioo m t ⊆ {s | ¬ (F s = 1 ↔ G s = 1)} := fun s hs => by
          have := hh s hs
          simp only [mem_setOf]
          tauto
        have := measure_mono_null hsub (ae_iff.1 h1)
        rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
        linarith [ht.1]
      obtain ⟨s, hs, hiff⟩ := this
      have hsS := inS s ⟨hs.1, hs.2.trans ht.2⟩
      have : G s ≠ 1 := fun e => hsS.2.2.ne (hiff.2 e)
      exact (hG hs.2.le).trans_lt (lt_of_le_of_ne (hG01 s).2 this)
    set φ : ℝ → ℝ := fun t => rslope (fun w => g (Function.update (z (cl t)) i w)) (F (cl t))
      with hφ
    have φm : Monotone φ := by
      intro s t h
      have hs := sub _ (clI s)
      have ht := sub _ (clI t)
      have hle := clm h
      calc φ s ≤ rslope (fun w => g (Function.update (z (cl s)) i w)) (F (cl t)) :=
            rslope_anti (hC.conc i _ (hzc _)) (slice_mono hg (hzc _) i) hs.2 ht.2 (hF hle)
        _ ≤ φ t := rslope_sub (hC.conc i _ (hzc _))
            (hC.sub i _ (hzc _) _ (hzc _) (hz hle)) ht.2
    have φ0 : ∀ t, 0 ≤ φ t := fun t =>
      rslope_nonneg (hC.conc i _ (hzc _)) (slice_mono hg (hzc _) i) (sub _ (clI t)).2
    set D : ℝ → ℝ := fun t => G t - F t with hD
    have Dm : Measurable D := hG.measurable.sub hF.measurable
    have Db : ∀ t, |D t| ≤ 1 := by
      intro t
      rw [abs_le]
      constructor <;> simp only [hD] <;>
        linarith [(hF01 t).1, (hF01 t).2, (hG01 t).1, (hG01 t).2]
    have iD : ∀ p q, IntervalIntegrable D volume p q := fun p q =>
      (hG.intervalIntegrable).sub (hF.intervalIntegrable)
    have φb : ∀ t, ‖φ t‖ ≤ φ d := by
      intro t
      rw [Real.norm_of_nonneg (φ0 t)]
      have : φ t = φ (cl t) := by simp only [hφ, clid _ (clI t)]
      rw [this]
      exact φm (clI t).2
    have iφD : IntervalIntegrable (fun t => φ t * D t) volume c d := by
      rw [intervalIntegrable_iff]
      exact (intervalIntegrable_iff.1 (iD c d)).bdd_mul φm.measurable.aestronglyMeasurable
        (ae_of_all _ φb)
    set T := ∫ t in d..1, (F t - G t) with hTdef
    have had : d ≤ 1 := hdM.le.trans hM1
    have hac : a ≤ c := ham.trans hmc.le
    have tl : ∀ e, a ≤ e → e ≤ d → ∫ t in e..d, D t ≤ T := by
      intro e hae hed
      have h2 : ∫ t in e..1, D t ≤ 0 := by
        simp only [hD]
        rw [intervalIntegral.integral_sub hG.intervalIntegrable hF.intervalIntegrable]
        exact sub_nonpos.2 (tail e ⟨hae, hed.trans had⟩)
      have h3 : ∫ t in d..1, D t = -T := by
        rw [hTdef, ← intervalIntegral.integral_neg]
        simp [hD]
      rw [← intervalIntegral.integral_add_adjacent_intervals (iD e d) (iD d 1), h3] at h2
      linarith
    have main : ∫ t in c..d, φ t * D t ≤ φ d * T := by
      have h1' := tail_weight (ψ := fun t => φ t - φ c) (D := D) hcd
        (fun s t h => sub_le_sub_right (φm h) _) (sub_self _) Dm Db
        (T := T) (fun e he => tl e (hac.trans he.1) he.2)
      have h2 : ∫ t in c..d, (φ t - φ c) * D t
          = (∫ t in c..d, φ t * D t) - φ c * ∫ t in c..d, D t := by
        simp_rw [sub_mul]
        rw [intervalIntegral.integral_sub iφD ((iD c d).const_mul _),
          intervalIntegral.integral_const_mul]
      have h3 := mul_le_mul_of_nonneg_left (tl c hac hcd) (φ0 c)
      rw [h2] at h1'
      nlinarith
    have T0 : 0 ≤ T := by simpa using tl d (hac.trans hcd) le_rfl
    have hdS := sub d ⟨hcd, le_rfl⟩
    have Tle : T ≤ F d * (M - d) := by
      have iFF : ∀ p q, IntervalIntegrable F volume p q := fun p q => hF.intervalIntegrable
      have h1' : T ≤ ∫ t in d..1, F t := by
        refine intervalIntegral.integral_mono_on had
          ((iFF d 1).sub hG.intervalIntegrable) (iFF d 1) fun t _ => ?_
        linarith [(hG01 t).1]
      have h2 : ∫ t in M..1, F t = 0 := by
        refine intervalIntegral.integral_zero_ae ?_
        rw [uIoc_of_le hM1]
        filter_upwards [Measure.ae_ne volume (1:ℝ)] with t ht1 htM
        have ht1' : t < 1 := lt_of_le_of_ne htM.2 ht1
        by_contra e
        have htS : t ∈ S := by
          refine ⟨⟨(hac.trans_lt (lt_of_le_of_lt hcd (hdM.trans htM.1))), ht1'⟩,
            lt_of_le_of_ne (hF01 t).1 (Ne.symm e), ?_⟩
          exact (hF (hdM.trans htM.1).le).trans_lt hdS.2.2
        exact (le_csSup hba htS).not_gt htM.1
      have h3 : ∫ t in d..M, F t ≤ ∫ _t in d..M, F d :=
        intervalIntegral.integral_mono_on hdM.le (iFF d M) intervalIntegrable_const
          fun t ht => hF ht.1
      rw [← intervalIntegral.integral_add_adjacent_intervals (iFF d M) (iFF M 1), h2,
        add_zero] at h1'
      simpa [mul_comm] using h1'.trans h3
    have pt : ∀ t ∈ Icc c d, Δ t ≤ φ t * D t := by
      intro t ht
      have htS := sub t ht
      have := supergrad (hC.conc i _ (hzc t)) htS.2
        (Gmem t ⟨hmc.trans_le ht.1, ht.2.trans_lt hdM⟩)
      simp only [hφ, clid t ht]
      exact this
    have φF : φ d * F d ≤ C := by
      simp only [hφ, clid d ⟨hcd, le_rfl⟩]
      refine rslope_mul_le (L := g 0) (hC.conc i _ (hzc _)) hdS.2 (fun y hy => ?_) ?_
      · exact (g_bounds hg (update_mem (hzc _) i (Ioo_subset_Icc_self hy))).1
      · exact sub_le_sub_right (g_bounds hg (cF d)).2 _
    calc ∫ t in c..d, Δ t ≤ ∫ t in c..d, φ t * D t :=
          intervalIntegral.integral_mono_on hcd (iΔ c d) iφD pt
      _ ≤ φ d * T := main
      _ ≤ φ d * (F d * (M - d)) := mul_le_mul_of_nonneg_left Tle (φ0 d)
      _ = (φ d * F d) * (M - d) := by ring
      _ ≤ C * (M - d) := mul_le_mul_of_nonneg_right φF (by linarith)
  -- let the subinterval exhaust `(m, M)`
  have bound : ∀ ε ∈ Ioo 0 ((M - m)/2), ∫ t in m..M, Δ t ≤ (3 * C) * ε := by
    intro ε hε
    have h1' := compact (m+ε) (M-ε) (by linarith [hε.1]) (by linarith [hε.2])
      (by linarith [hε.1])
    have e : ∀ p q, p ≤ q → ∫ t in p..q, Δ t ≤ C * (q - p) := by
      intro p q hpq
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (f := Δ)
        (C := C) fun t _ => Δb t
      rw [abs_of_nonneg (sub_nonneg.2 hpq)] at this
      exact (Real.le_norm_self _).trans this
    have h2 := e m (m+ε) (by linarith [hε.1])
    have h3 := e (M-ε) M (by linarith [hε.1])
    rw [← intervalIntegral.integral_add_adjacent_intervals (iΔ m (m+ε)) (iΔ (m+ε) M),
      ← intervalIntegral.integral_add_adjacent_intervals (iΔ (m+ε) (M-ε)) (iΔ (M-ε) M)]
    have r1 : C * (m + ε - m) = C * ε := by ring
    have r2 : C * (M - (M - ε)) = C * ε := by ring
    linarith
  have ht : Tendsto (fun ε => (3 * C) * ε) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun ε : ℝ => (3 * C) * ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < (M-m)/2 by linarith)] with ε hε using bound ε hε

/-! ## Exchangeable pools -/

lemma measurable_pool (n : ℕ) : Measurable (pool n) := by unfold pool; fun_prop

lemma pool_mem {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ} (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    pool n x ∈ Icc (0:ℝ) 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hx i).1) hn'.le, ?_⟩
  rw [pool, div_le_one hn']
  simpa using Finset.sum_le_sum (s := Finset.range n) fun i _ => (hx i).2

/-- Survival function of the pool average. -/
noncomputable def surv (μ : Measure (ℕ → ℝ)) (n : ℕ) (t : ℝ) : ℝ := μ.real {x | t < pool n x}

lemma surv_anti (μ : Measure (ℕ → ℝ)) [IsFiniteMeasure μ] (n : ℕ) : Antitone (surv μ n) :=
  fun _ _ h => measureReal_mono fun _ hx => h.trans_lt hx

lemma surv_mem (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) :
    surv μ n t ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Every block of distinct indices has the law of the first `n` coordinates. -/
lemma block_map {μ : Measure (ℕ → ℝ)} (h : Exch μ) {n : ℕ} (e : Fin n → ℕ)
    (he : Function.Injective e) :
    ∃ σ : Equiv.Perm ℕ, (∀ i : Fin n, σ i = e i) ∧ μ.map (fun x i => x (σ i)) = μ := by
  classical
  set N := max n (Finset.univ.sup e + 1) with hN
  have hn : n ≤ N := le_max_left _ _
  have heN : ∀ i, e i < N := fun i =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))) (le_max_right _ _)
  let f : {k : Fin N // (k:ℕ) < n} → Fin N := fun k => ⟨e ⟨k.1, k.2⟩, heN _⟩
  have hf : Function.Injective f := by
    intro a b hab
    have := he (Fin.mk.inj_iff.1 hab)
    exact Subtype.ext (Fin.ext (Fin.mk.inj_iff.1 this))
  let τ : Equiv.Perm (Fin N) :=
    (Equiv.ofInjective f hf).extendSubtype (p := fun k : Fin N => (k:ℕ) < n)
      (q := fun k => k ∈ range f)
  let σ : Equiv.Perm ℕ := τ.extendDomain Fin.equivSubtype
  refine ⟨σ, fun i => ?_, h.perm σ ⟨N, fun i hi => ?_⟩⟩
  · have hi : (i:ℕ) < N := lt_of_lt_of_le i.2 hn
    have : σ i = τ ⟨i, hi⟩ :=
      Equiv.Perm.extendDomain_apply_subtype τ Fin.equivSubtype hi
    rw [this]
    have h2 : τ ⟨i, hi⟩ = f ⟨⟨i, hi⟩, i.2⟩ := by
      simp only [τ]
      exact Equiv.extendSubtype_apply_of_mem (Equiv.ofInjective f hf) _ i.2
    rw [h2]
  · exact Equiv.Perm.extendDomain_apply_not_subtype τ Fin.equivSubtype (by omega)

lemma block_ae {μ : Measure (ℕ → ℝ)} (h : Exch μ) {n : ℕ} (P : ℝ → Prop) (hP : MeasurableSet {a | P a})
    (hae : ∀ᵐ x ∂μ, P (pool n x)) (e : Fin n → ℕ) (he : Function.Injective e) :
    ∀ᵐ x ∂μ, P ((∑ i, x (e i)) / n) := by
  obtain ⟨σ, hσ, hm⟩ := block_map h e he
  have hmeas : Measurable (fun (x : ℕ → ℝ) i => x (σ i)) := by fun_prop
  rw [← hm] at hae
  have := (ae_map_iff hmeas.aemeasurable (hP.preimage (measurable_pool n))).1 hae
  filter_upwards [this] with x hx
  have : pool n (fun i => x (σ i)) = (∑ i, x (e i)) / n := by
    rw [pool, ← Fin.sum_univ_eq_sum_range (fun i => x (σ i))]
    simp [hσ]
  rwa [this] at hx

/-- If an exchangeable pool average is a.s. above `a`, so is a single loss. -/
lemma ge_of_pool_ge {μ : Measure (ℕ → ℝ)} (h : Exch μ) {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (hae : ∀ᵐ x ∂μ, a ≤ pool n x) : ∀ᵐ x ∂μ, a ≤ x 0 := by
  have := h.prob
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have key : ∀ b < a, μ.real {x | x 0 < b} = 0 := by
    intro b hb
    set p := μ.real {x | x 0 < b} with hp
    have hA : ∀ i : ℕ, MeasurableSet {x : ℕ → ℝ | x i < b} := fun i =>
      measurableSet_lt (measurable_pi_apply i) measurable_const
    have marg : ∀ i : ℕ, μ.real {x | x i < b} = p := by
      intro i
      obtain ⟨σ, hσ, hm⟩ := block_map h (n := 1) (fun _ => i) (fun a b _ => Subsingleton.elim a b)
      have h0 : σ 0 = i := by simpa using hσ 0
      have hmeas : Measurable (fun (x : ℕ → ℝ) i => x (σ i)) := by fun_prop
      rw [hp]
      conv_rhs => rw [← hm]
      rw [map_measureReal_apply hmeas (hA 0)]
      simp [h0]
    have bound : ∀ N : ℕ, (N:ℝ) * p ≤ n := by
      intro N
      have all : ∀ᵐ x ∂μ, ∀ e : Fin n → Fin N, Function.Injective e →
          a ≤ (∑ i, x (e i)) / n := by
        rw [ae_all_iff]
        intro e
        by_cases he : Function.Injective e
        · have := block_ae h (fun y => a ≤ y) measurableSet_Ici hae (fun i => (e i : ℕ))
            (Fin.val_injective.comp he)
          filter_upwards [this] with x hx _ using hx
        · exact ae_of_all _ fun _ h' => (he h').elim
      have count : ∀ᵐ x ∂μ,
          (∑ i ∈ Finset.range N, ({x : ℕ → ℝ | x i < b}).indicator (1 : (ℕ → ℝ) → ℝ) x) ≤ n := by
        filter_upwards [all] with x hx
        set s := (Finset.univ : Finset (Fin N)).filter (fun i : Fin N => x i.val < b) with hs
        have e1 : (∑ i ∈ Finset.range N, ({x : ℕ → ℝ | x i < b}).indicator (1:(ℕ → ℝ) → ℝ) x)
            = s.card := by
          rw [← Fin.sum_univ_eq_sum_range (fun i => ({x : ℕ → ℝ | x i < b}).indicator
            (1:(ℕ → ℝ) → ℝ) x)]
          simp only [indicator_apply, mem_setOf, Pi.one_apply, Finset.sum_boole, hs]
        rw [e1]
        have : s.card ≤ n := by
          by_contra hc
          obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (s := s) (n := n) (by omega)
          let e : Fin n → Fin N := fun i => ((t.equivFinOfCardEq htc).symm i).1
          have he : Function.Injective e := fun i j hij =>
            (t.equivFinOfCardEq htc).symm.injective (Subtype.ext hij)
          have h1 := hx e he
          have h2 : (∑ i, x (e i)) ≤ ∑ _i : Fin n, b := by
            refine Finset.sum_le_sum fun i _ => ?_
            have := hts ((t.equivFinOfCardEq htc).symm i).2
            exact (Finset.mem_filter.1 this).2.le
          rw [le_div_iff₀ hn'] at h1
          simp at h2
          nlinarith
        exact_mod_cast this
      have int : ∀ i, Integrable (({x : ℕ → ℝ | x i < b}).indicator (1 : (ℕ → ℝ) → ℝ)) μ :=
        fun i => (integrable_const (1:ℝ)).indicator (hA i)
      have := integral_mono_ae (integrable_finsetSum _ fun i _ => int i)
        (integrable_const (n:ℝ)) count
      rw [integral_finsetSum _ fun i _ => int i] at this
      simp only [integral_indicator_one (hA _), marg] at this
      simpa using this
    by_contra hne
    have hp0 : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt ((n:ℝ)/p)
    rw [div_lt_iff₀ hp0] at hN
    exact absurd (bound N) (not_le.2 hN)
  have : ∀ᵐ x ∂μ, ∀ k : ℕ, ¬ x 0 < a - 1/((k:ℝ)+1) := by
    rw [ae_all_iff]
    intro k
    have hk : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
    have := key (a - 1/((k:ℝ)+1)) (by linarith)
    rw [measureReal_eq_zero_iff] at this
    exact measure_eq_zero_iff_ae_notMem.1 this
  filter_upwards [this] with x hx
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  exact hx k (by linarith)

lemma ge_all {μ : Measure (ℕ → ℝ)} (h : Exch μ) {a : ℝ} (h0 : ∀ᵐ x ∂μ, a ≤ x 0) (n : ℕ)
    (hn : 1 ≤ n) : ∀ᵐ x ∂μ, a ≤ pool n x := by
  have : ∀ᵐ x ∂μ, ∀ i : ℕ, a ≤ x i := by
    rw [ae_all_iff]
    intro i
    have h1 : ∀ᵐ x ∂μ, a ≤ pool 1 x := by simpa [pool] using h0
    have := block_ae h (fun y => a ≤ y) measurableSet_Ici h1 (fun _ => i)
      (fun a b _ => Subsingleton.elim a b)
    simpa using this
  filter_upwards [this] with x hx
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [pool, le_div_iff₀ hn']
  have := Finset.sum_le_sum (s := Finset.range n) fun i _ => hx i
  simpa [mul_comm] using this

/-- Reflecting losses `x ↦ 1 - x` preserves exchangeability. -/
lemma exch_reflect {μ : Measure (ℕ → ℝ)} (h : Exch μ) :
    Exch (μ.map (fun x i => 1 - x i)) := by
  have := h.prob
  have hr : Measurable (fun (x : ℕ → ℝ) i => 1 - x i) := by fun_prop
  refine ⟨(Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 this, ?_, fun σ hσ => ?_⟩
  · rw [ae_map_iff hr.aemeasurable]
    · filter_upwards [h.bdd] with x hx i
      have := hx i
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · rw [show {y : ℕ → ℝ | ∀ i, y i ∈ Icc (0:ℝ) 1} = ⋂ i, (fun y => y i) ⁻¹' Icc 0 1 by
        ext; simp only [mem_setOf, mem_iInter, mem_preimage]]
      exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i)
  · have hs : Measurable (fun (x : ℕ → ℝ) i => x (σ i)) := by fun_prop
    rw [Measure.map_map hs hr]
    conv_rhs => rw [← h.perm σ hσ]
    rw [Measure.map_map hr hs]
    rfl

lemma pool_reflect {n : ℕ} (hn : 1 ≤ n) (x : ℕ → ℝ) : pool n (fun i => 1 - x i) = 1 - pool n x := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [pool, Finset.sum_sub_distrib, sub_div, hn']

lemma pool_ge_iff {μ : Measure (ℕ → ℝ)} (h : Exch μ) {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    (∀ᵐ x ∂μ, a ≤ pool n x) ↔ (∀ᵐ x ∂μ, a ≤ x 0) :=
  ⟨ge_of_pool_ge h hn, fun h0 => ge_all h h0 n hn⟩

lemma pool_le_iff {μ : Measure (ℕ → ℝ)} (h : Exch μ) {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    (∀ᵐ x ∂μ, pool n x ≤ a) ↔ (∀ᵐ x ∂μ, x 0 ≤ a) := by
  have hr : Measurable (fun (x : ℕ → ℝ) i => 1 - x i) := by fun_prop
  have key := pool_ge_iff (exch_reflect h) hn (1 - a)
  rw [ae_map_iff hr.aemeasurable, ae_map_iff hr.aemeasurable] at key
  · simpa only [pool_reflect hn, sub_le_sub_iff_left] using key
  · exact measurableSet_le measurable_const (measurable_pi_apply 0)
  · exact measurableSet_le measurable_const (measurable_pool n)

lemma surv_zero_iff {μ : Measure (ℕ → ℝ)} [IsFiniteMeasure μ] (n : ℕ) (t : ℝ) :
    surv μ n t = 0 ↔ ∀ᵐ x ∂μ, pool n x ≤ t := by
  rw [surv, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  simp only [mem_setOf, not_lt]

lemma surv_one_iff {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) :
    surv μ n t = 1 ↔ ∀ᵐ x ∂μ, t < pool n x := by
  have hm : MeasurableSet {x : ℕ → ℝ | t < pool n x} :=
    measurableSet_lt measurable_const (measurable_pool n)
  rw [surv, measureReal_def, ENNReal.toReal_eq_one_iff]
  exact (mem_ae_iff_prob_eq_one hm).symm

lemma surv_zero_eq {μ : Measure (ℕ → ℝ)} (h : Exch μ) {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (t : ℝ) : surv μ n t = 0 ↔ surv μ n' t = 0 := by
  have := h.prob
  rw [surv_zero_iff, surv_zero_iff, pool_le_iff h hn, pool_le_iff h hn']

lemma surv_one_ae {μ : Measure (ℕ → ℝ)} (h : Exch μ) {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') :
    ∀ᵐ t : ℝ, surv μ n t = 1 ↔ surv μ n' t = 1 := by
  have := h.prob
  have one : ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      Set.Subsingleton {t | surv μ p t = 1 ∧ surv μ q t ≠ 1} := by
    intro p q hp hq
    have aux : ∀ s t : ℝ, s < t → surv μ p t = 1 → surv μ q s = 1 := by
      intro s t hst ht
      rw [surv_one_iff] at ht ⊢
      have h1 : ∀ᵐ x ∂μ, t ≤ pool p x := ht.mono fun _ h => h.le
      rw [pool_ge_iff h hp, ← pool_ge_iff h hq] at h1
      exact h1.mono fun _ h => hst.trans_le h
    intro s hs t ht
    rcases lt_trichotomy s t with hlt | he | hlt
    · exact absurd (aux s t hlt ht.1) hs.2
    · exact he
    · exact absurd (aux t s hlt hs.1) ht.2
  have h1 := (one n n' hn hn').measure_zero volume
  have h2 := (one n' n hn' hn).measure_zero volume
  rw [measure_eq_zero_iff_ae_notMem] at h1 h2
  filter_upwards [h1, h2] with t a b
  simp only [mem_setOf, not_and, not_not] at a b
  exact ⟨a, b⟩

/-- `∫_b^1 P(pool > t) dt = E (pool - b)⁺`. -/
lemma integral_surv {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ]
    (hbdd : ∀ᵐ x ∂μ, ∀ i, x i ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : b ≤ 1) :
    ∫ t in b..1, surv μ n t = ∫ x, max (pool n x - b) 0 ∂μ := by
  have hm : MeasurableSet {p : ℝ × (ℕ → ℝ) | p.1 < pool n p.2} :=
    measurableSet_lt measurable_fst ((measurable_pool n).comp measurable_snd)
  have hint : Integrable (Function.uncurry fun (t : ℝ) (x : ℕ → ℝ) =>
      ({x | t < pool n x}).indicator (1 : (ℕ → ℝ) → ℝ) x) ((volume.restrict (Ioc b 1)).prod μ) := by
    have : (Function.uncurry fun (t : ℝ) (x : ℕ → ℝ) =>
        ({x | t < pool n x}).indicator (1 : (ℕ → ℝ) → ℝ) x)
        = {p : ℝ × (ℕ → ℝ) | p.1 < pool n p.2}.indicator 1 := by
      funext p; simp [Function.uncurry, indicator_apply]
    rw [this]
    exact (integrable_const (1:ℝ)).indicator hm
  have e1 : ∀ t, surv μ n t = ∫ x, ({x | t < pool n x}).indicator (1 : (ℕ → ℝ) → ℝ) x ∂μ :=
    fun t => (integral_indicator_one
      (measurableSet_lt measurable_const (measurable_pool n))).symm
  rw [intervalIntegral.integral_of_le hb]
  simp_rw [e1]
  rw [integral_integral_swap hint]
  refine integral_congr_ae ?_
  filter_upwards [hbdd] with x hx
  have hp := (pool_mem hn hx).2
  have : (fun t => ({x | t < pool n x}).indicator (1 : (ℕ → ℝ) → ℝ) x)
      = (Iio (pool n x)).indicator 1 := by
    funext t; simp [indicator_apply]
  have hset : Ioc b 1 ∩ Iio (pool n x) = Ioo b (pool n x) := by
    ext t
    constructor
    · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨a, c.le.trans hp⟩, c⟩
  simp only [this]
  rw [setIntegral_indicator measurableSet_Iio, hset]
  simp [Real.volume_real_Ioo]

/-- Pool averages decrease in increasing convex order. -/
lemma icx_pool {μ : Measure (ℕ → ℝ)} (h : Exch μ) {n n' : ℕ} (hn : 1 ≤ n) (hnn : n ≤ n') (b : ℝ) :
    ∫ x, max (pool n' x - b) 0 ∂μ ≤ ∫ x, max (pool n x - b) 0 ∂μ := by
  have := h.prob
  have hn' : 1 ≤ n' := hn.trans hnn
  have : NeZero n' := ⟨by omega⟩
  have nR : (0:ℝ) < n := by exact_mod_cast hn
  have nR' : (0:ℝ) < n' := by exact_mod_cast hn'
  -- cyclic blocks
  let e : Fin n' → Fin n → ℕ := fun k i => ((k + Fin.castLE hnn i : Fin n') : ℕ)
  have he : ∀ k, Function.Injective (e k) := fun k i j hij =>
    Fin.castLE_injective hnn (add_left_cancel (Fin.val_injective hij))
  set Y : Fin n' → (ℕ → ℝ) → ℝ := fun k x => (∑ i, x (e k i)) / n with hY
  set φ : ℝ → ℝ := fun y => max (y - b) 0 with hφ
  have φm : Measurable φ := by fun_prop
  have Ym : ∀ k, Measurable (Y k) := fun k => by fun_prop
  have law : ∀ k, ∫ x, φ (Y k x) ∂μ = ∫ x, φ (pool n x) ∂μ := by
    intro k
    obtain ⟨σ, hσ, hm⟩ := block_map h (e k) (he k)
    have hs : Measurable (fun (x : ℕ → ℝ) i => x (σ i)) := by fun_prop
    conv_rhs => rw [← hm]
    rw [integral_map (f := fun x => φ (pool n x)) hs.aemeasurable
      (φm.comp (measurable_pool n)).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hY, pool]
    rw [← Fin.sum_univ_eq_sum_range (fun i => x (σ i))]
    simp [hσ]
  have avg : ∀ x : ℕ → ℝ, pool n' x = ∑ k : Fin n', (1/(n':ℝ)) * Y k x := by
    intro x
    have h1 : ∀ i : Fin n, ∑ k : Fin n', x ((k + Fin.castLE hnn i : Fin n') : ℕ)
        = ∑ k : Fin n', x k := fun i =>
      Equiv.sum_comp (Equiv.addRight (Fin.castLE hnn i)) (fun k : Fin n' => x k)
    have h2 : ∑ k : Fin n', ∑ i : Fin n, x (e k i) = n * ∑ k : Fin n', x k := by
      rw [Finset.sum_comm]
      simp [e, h1]
    rw [← Finset.mul_sum]
    simp only [hY]
    rw [← Finset.sum_div, h2, pool, ← Fin.sum_univ_eq_sum_range x]
    field_simp
  have jensen : ∀ x, φ (pool n' x) ≤ ∑ k : Fin n', (1/(n':ℝ)) * φ (Y k x) := by
    intro x
    have w1 : ∑ _k : Fin n', (1/(n':ℝ)) = 1 := by
      simp [nR'.ne']
    refine max_le ?_ (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (le_max_right _ _))
    have : pool n' x - b = ∑ k : Fin n', (1/(n':ℝ)) * (Y k x - b) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, w1, one_mul, avg]
    rw [this]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have intg : ∀ Z : (ℕ → ℝ) → ℝ, Measurable Z → (∀ᵐ x ∂μ, Z x ∈ Icc (0:ℝ) 1) →
      Integrable (fun x => φ (Z x)) μ := by
    intro Z Zm Zb
    refine Integrable.of_bound (φm.comp Zm).aestronglyMeasurable (1 + |b|) ?_
    filter_upwards [Zb] with x hx
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have := neg_abs_le b
    linarith [hx.2]
  have Yb : ∀ k, ∀ᵐ x ∂μ, Y k x ∈ Icc (0:ℝ) 1 := by
    intro k
    filter_upwards [h.bdd] with x hx
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hx _).1) nR.le, ?_⟩
    simp only [hY]
    rw [div_le_one nR]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ => (hx (e k i)).2
  have iY : ∀ k, Integrable (fun x => (1/(n':ℝ)) * φ (Y k x)) μ := fun k =>
    (intg _ (Ym k) (Yb k)).const_mul _
  calc ∫ x, φ (pool n' x) ∂μ ≤ ∫ x, ∑ k : Fin n', (1/(n':ℝ)) * φ (Y k x) ∂μ :=
        integral_mono (intg _ (measurable_pool n') (h.bdd.mono fun x hx => pool_mem hn' hx))
          (integrable_finsetSum _ fun k _ => iY k) jensen
    _ = ∑ k : Fin n', (1/(n':ℝ)) * ∫ x, φ (pool n x) ∂μ := by
        rw [integral_finsetSum _ fun k _ => iY k]
        exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, law]
    _ = ∫ x, φ (pool n x) ∂μ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-! ## Sufficiency: `Cond g` implies [S-PE] -/

lemma tail_mono {g : (ι → ℝ) → ℝ} (hg : MonotoneOn g (cube ι)) (hC : Cond g)
    {μ : ι → Measure (ℕ → ℝ)} (hμ : ∀ j, Exch (μ j)) {n n' : ℕ} (hn : 1 ≤ n) (hnn : n ≤ n')
    {a : ℝ} (ha1 : a ≤ 1) :
    ∫ t in a..1, g (fun j => surv (μ j) n' t) ≤ ∫ t in a..1, g (fun j => surv (μ j) n t) := by
  have hn' : 1 ≤ n' := hn.trans hnn
  have prob : ∀ j, IsProbabilityMeasure (μ j) := fun j => (hμ j).prob
  set v : Finset ι → ℝ → ι → ℝ := fun T t j => if j ∈ T then surv (μ j) n' t else surv (μ j) n t
    with hv
  have va : ∀ T, Antitone (v T) := by
    intro T s t h j
    simp only [hv]
    split <;> exact surv_anti _ _ h
  have vc : ∀ T t, v T t ∈ cube ι := by
    intro T t j
    simp only [hv]
    split <;> exact surv_mem _ _ _
  have main : ∀ T : Finset ι, ∫ t in a..1, g (v T t) ≤ ∫ t in a..1, g (v ∅ t) := by
    intro T
    induction T using Finset.induction with
    | empty => exact le_rfl
    | insert i T hi ih =>
      refine le_trans ?_ ih
      have eG : ∀ t, v (insert i T) t = Function.update (v T t) i (surv (μ i) n' t) := by
        intro t; funext j
        by_cases hj : j = i
        · subst hj; simp [hv]
        · rw [Function.update_of_ne hj]; simp [hv, hj]
      have eF : ∀ t, v T t = Function.update (v T t) i (surv (μ i) n t) := by
        intro t
        have : surv (μ i) n t = v T t i := by simp [hv, hi]
        rw [this, Function.update_eq_self]
      have := one_step hg hC i (va T) (vc T) (surv_anti (μ i) n) (surv_anti (μ i) n')
        (surv_mem (μ i) n) (surv_mem (μ i) n') ha1
        (fun t => surv_zero_eq (hμ i) hn hn' t) (surv_one_ae (hμ i) hn hn')
        (fun b hb => by
          rw [integral_surv (hμ i).bdd hn' hb.2, integral_surv (hμ i).bdd hn hb.2]
          exact icx_pool (hμ i) hn hnn b)
      simp_rw [← eG, ← eF] at this
      exact this
  have h1 : (fun t => g (v Finset.univ t)) = fun t => g (fun j => surv (μ j) n' t) := by
    funext t; congr 1; funext j; simp [hv]
  have h2 : (fun t => g (v ∅ t)) = fun t => g (fun j => surv (μ j) n t) := by
    funext t; congr 1
  have := main Finset.univ
  rwa [h1, h2] at this

/-- The risk of the tranche is the normalised upper part of the pool's Choquet integral. -/
lemma rho_tranche (g : (ι → ℝ) → ℝ) (μ : ι → Measure (ℕ → ℝ)) {K : ℝ} (hK : K < 1) (n : ℕ) :
    rho g μ (tranche K n) = (1-K)⁻¹ * ∫ t in K..1, g (fun j => surv (μ j) n t) := by
  have h1 : 0 < 1 - K := sub_pos.2 hK
  have e : ∀ᵐ u : ℝ, u ∈ uIoc (0:ℝ) 1 →
      g (fun j => (μ j).real {x | u < tranche K n x})
        = (fun t => g (fun j => surv (μ j) n t)) ((1-K) * u + K) := by
    refine ae_of_all _ fun u hu => ?_
    rw [uIoc_of_le zero_le_one] at hu
    simp only [surv]
    congr 1; funext j; congr 1
    ext x
    simp only [mem_setOf, tranche]
    rw [lt_div_iff₀ h1, lt_max_iff]
    have : 0 < u * (1-K) := mul_pos hu.1 h1
    constructor
    · rintro (h | h)
      · nlinarith
      · linarith
    · intro h; left; nlinarith
  rw [rho, intervalIntegral.integral_congr_ae e,
    intervalIntegral.integral_comp_mul_add (fun t => g (fun j => surv (μ j) n t)) h1.ne']
  simp

theorem spe_of_cond {g : (ι → ℝ) → ℝ} (hg : MonotoneOn g (cube ι)) (hC : Cond g) :
    SPE Exch g := by
  intro μ hμ K hK n n' hn hnn
  rw [rho_tranche g μ hK.2, rho_tranche g μ hK.2]
  exact mul_le_mul_of_nonneg_left (tail_mono hg hC hμ hn hnn hK.2.le)
    (inv_nonneg.2 (sub_nonneg.2 hK.2.le))

lemma rho_pool (g : (ι → ℝ) → ℝ) (μ : ι → Measure (ℕ → ℝ)) (n : ℕ) :
    rho g μ (pool n) = ∫ t in (0:ℝ)..1, g (fun j => surv (μ j) n t) := rfl

/-- [S-PE] implies [S-PM] (case `K = 0`). -/
theorem spm_of_spe {C : Measure (ℕ → ℝ) → Prop} {g : (ι → ℝ) → ℝ} (h : SPE C g) : SPM C g := by
  intro μ hμ n n' hn hnn
  have := h μ hμ 0 ⟨le_rfl, one_pos⟩ n n' hn hnn
  rw [rho_tranche g μ one_pos, rho_tranche g μ one_pos] at this
  simpa [rho_pool] using this

/-! ## Necessity: [S-PM] over finite mixtures of iid sequences implies `Cond g` -/

/-- Bernoulli law on `{0,1}`. -/
noncomputable def bern (l : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-l) • Measure.dirac 0 + ENNReal.ofReal l • Measure.dirac 1

/-- Three-component mixture of iid sequences. -/
noncomputable def mix3 (w : Fin 3 → ℝ) (q : Fin 3 → Measure ℝ) : Measure (ℕ → ℝ) :=
  ∑ k, ENNReal.ofReal (w k) • Measure.infinitePi (fun _ : ℕ => q k)

lemma prob_bern {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (bern l) := by
  constructor
  simp only [bern, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [hl.2]) hl.1]
  simp

lemma bdd_bern (l : ℝ) : ∀ᵐ a ∂bern l, a ∈ Icc (0:ℝ) 1 := by
  rw [bern, ae_add_measure_iff]
  constructor <;> refine Measure.ae_smul_measure ?_ _
  · exact (ae_dirac_iff (p := fun x : ℝ => x ∈ Icc (0:ℝ) 1) measurableSet_Icc).2 (by simp)
  · exact (ae_dirac_iff (p := fun x : ℝ => x ∈ Icc (0:ℝ) 1) measurableSet_Icc).2 (by simp)

lemma bdd_dirac {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : ∀ᵐ b ∂Measure.dirac a, b ∈ Icc (0:ℝ) 1 := by
  exact (ae_dirac_iff (p := fun x : ℝ => x ∈ Icc (0:ℝ) 1) measurableSet_Icc).2 ha

lemma finMix_mix3 {w : Fin 3 → ℝ} {q : Fin 3 → Measure ℝ} (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (hq : ∀ k, IsProbabilityMeasure (q k)) (hb : ∀ k, ∀ᵐ a ∂q k, a ∈ Icc (0:ℝ) 1) :
    FinMix (mix3 w q) := by
  refine ⟨3, fun k => ENNReal.ofReal (w k), q, ?_, hq, hb, rfl⟩
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hw k, hs, ENNReal.ofReal_one]

lemma real_mix3 {w : Fin 3 → ℝ} {q : Fin 3 → Measure ℝ} (hw : ∀ k, 0 ≤ w k)
    [∀ k, IsProbabilityMeasure (q k)] (s : Set (ℕ → ℝ)) :
    (mix3 w q).real s = ∑ k, w k * (Measure.infinitePi (fun _ : ℕ => q k)).real s := by
  rw [mix3, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw k)]
    rfl
  · exact fun k _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

lemma coord_ae {q : Measure ℝ} [IsProbabilityMeasure q] (P : ℝ → Prop) (hP : MeasurableSet {a | P a})
    (h : ∀ᵐ a ∂q, P a) : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => q), ∀ i, P (x i) := by
  rw [ae_all_iff]
  intro i
  have := (measurePreserving_eval_infinitePi (fun _ : ℕ => q) i).map_eq
  rw [← this] at h
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable hP).1 h

lemma surv_dirac {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (Measure.infinitePi (fun _ : ℕ => Measure.dirac a)).real {x | t < pool n x}
      = if t < a then 1 else 0 := by
  have h : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => Measure.dirac a), ∀ i, x i = a :=
    coord_ae (fun b => b = a) (measurableSet_singleton a) (by
      rw [ae_dirac_iff]
      exact measurableSet_singleton a)
  have hp : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => Measure.dirac a), pool n x = a := by
    filter_upwards [h] with x hx
    have : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [pool, hx, this]
  split_ifs with ht
  · have : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => Measure.dirac a),
        x ∈ {x | t < pool n x} ↔ x ∈ (univ : Set (ℕ → ℝ)) := by
      filter_upwards [hp] with x hx; simp [hx, ht]
    rw [measureReal_congr (eventuallyEq_set.2 this), probReal_univ]
  · rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
    filter_upwards [hp] with x hx
    simpa [hx] using not_lt.1 ht

lemma surv_bern_one {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (Measure.infinitePi (fun _ : ℕ => bern l)).real {x | t < pool 1 x} = l := by
  have := prob_bern hl
  have e : {x : ℕ → ℝ | t < pool 1 x} = (fun x => x 0) ⁻¹' Ioi t := by
    ext x; simp [pool]
  rw [e, ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ioi,
    (measurePreserving_eval_infinitePi (fun _ : ℕ => bern l) 0).map_eq, measureReal_def, bern]
  have h0 : (0:ℝ) ∉ Ioi t := by simpa using ht.1.le
  have h1 : (1:ℝ) ∈ Ioi t := ht.2
  simp [h0, h1, hl.1]

/-- Weak law of large numbers for Bernoulli pools. -/
lemma bern_wlln {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (Measure.infinitePi (fun _ : ℕ => bern l)).real {x | c ≤ |pool n x - l|})
      atTop (𝓝 0) := by
  have := prob_bern hl
  set P := Measure.infinitePi (fun _ : ℕ => bern l) with hP
  have hb : ∀ᵐ x ∂P, ∀ i, x i ∈ Icc (0:ℝ) 1 :=
    coord_ae (fun b => b ∈ Icc (0:ℝ) 1) measurableSet_Icc (bdd_bern l)
  have mem : ∀ i : ℕ, MemLp (fun x : ℕ → ℝ => x i) 2 P := by
    intro i
    refine MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable 1 ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg (hx i).1]; exact (hx i).2
  have mean : ∀ i : ℕ, ∫ x, x i ∂P = l := by
    intro i
    have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => bern l) i).map_eq
    have : ∫ a, a ∂bern l = l := by
      rw [bern, integral_add_measure, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      · simp [hl.1]
      · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h3 := integral_map (μ := P) (φ := fun x : ℕ → ℝ => x i) (f := fun a : ℝ => a)
      (measurable_pi_apply i).aemeasurable (by fun_prop)
    rw [h, this] at h3
    exact h3.symm
  have var : ∀ i : ℕ, ProbabilityTheory.variance (fun x : ℕ → ℝ => x i) P ≤ 1 := by
    intro i
    refine le_trans (ProbabilityTheory.variance_le_sq_of_bounded (a := 0) (b := 1)
      (hb.mono fun x hx => hx i) (measurable_pi_apply i).aemeasurable) (by norm_num)
  have indep : ProbabilityTheory.iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) => x i) P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => bern l) (X := fun _ a => a)
      (fun _ => measurable_id)
  have bound : ∀ n : ℕ, 1 ≤ n → P.real {x | c ≤ |pool n x - l|} ≤ (1/c^2) * (1/(n:ℝ)) := by
    intro n hn
    have nR : (0:ℝ) < n := by exact_mod_cast hn
    have epool : pool n = fun x => (n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, fun x : ℕ → ℝ => x i) x := by
      funext x; simp [pool, div_eq_inv_mul]
    have pm : MemLp (pool n) 2 P := by
      rw [epool]
      exact (memLp_finsetSum' _ fun i _ => mem i).const_mul _
    have pmean : ∫ x, pool n x ∂P = l := by
      simp only [pool]
      rw [integral_div, integral_finsetSum _ fun i _ => (mem i).integrable one_le_two]
      simp only [mean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have pvar : ProbabilityTheory.variance (pool n) P ≤ 1/(n:ℝ) := by
      rw [epool, ProbabilityTheory.variance_const_mul,
        ProbabilityTheory.IndepFun.variance_sum (fun i _ => mem i)
          (fun i _ j _ hij => indep.indepFun hij)]
      have : ∑ i ∈ Finset.range n, ProbabilityTheory.variance (fun x : ℕ → ℝ => x i) P ≤ n := by
        simpa using Finset.sum_le_sum (s := Finset.range n) fun i _ => var i
      refine le_trans (mul_le_mul_of_nonneg_left this (sq_nonneg _)) (le_of_eq ?_)
      field_simp
    have := ProbabilityTheory.meas_ge_le_variance_div_sq pm hc
    rw [pmean] at this
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (this.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right pvar (sq_nonneg c)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/c^2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [one_div] using bound n hn

lemma bern_surv_low {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) {t : ℝ} (ht : t < l) :
    Tendsto (fun n => (Measure.infinitePi (fun _ : ℕ => bern l)).real {x | t < pool n x})
      atTop (𝓝 1) := by
  have := prob_bern hl
  have h := (bern_wlln hl (sub_pos.2 ht)).const_sub 1
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun n => ?_)
    (fun _ => measureReal_le_one)
  have m : MeasurableSet {x : ℕ → ℝ | t < pool n x} :=
    measurableSet_lt measurable_const (measurable_pool n)
  have : {x : ℕ → ℝ | t < pool n x}ᶜ ⊆ {x | l - t ≤ |pool n x - l|} := by
    intro x hx
    simp only [mem_compl_iff, mem_setOf, not_lt] at hx ⊢
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have h2 := measureReal_mono (μ := Measure.infinitePi (fun _ : ℕ => bern l)) this
  rw [probReal_compl_eq_one_sub m] at h2
  dsimp only
  linarith

lemma bern_surv_high {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) {t : ℝ} (ht : l < t) :
    Tendsto (fun n => (Measure.infinitePi (fun _ : ℕ => bern l)).real {x | t < pool n x})
      atTop (𝓝 0) := by
  have := prob_bern hl
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) (bern_wlln hl (sub_pos.2 ht))
  refine measureReal_mono fun x hx => ?_
  simp only [mem_setOf] at hx ⊢
  exact le_trans (by linarith) (le_abs_self _)

/-- Two-step integral. -/
lemma integral_step {l : ℝ} (hl : l ∈ Ioo (0:ℝ) 1) (A B : ℝ) {f : ℝ → ℝ}
    (hf : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → f t = if t < l then A else B) :
    ∫ t in (0:ℝ)..1, f t = l * A + (1-l) * B := by
  have e1 : ∀ᵐ t : ℝ, t ∈ uIoc 0 l → f t = A := by
    rw [uIoc_of_le hl.1.le]
    filter_upwards [hf, Measure.ae_ne volume l] with t h ne ht
    have htl : t < l := lt_of_le_of_ne ht.2 ne
    rw [h ⟨ht.1, htl.trans hl.2⟩, if_pos htl]
  have e2 : ∀ᵐ t : ℝ, t ∈ uIoc l 1 → f t = B := by
    rw [uIoc_of_le hl.2.le]
    filter_upwards [hf, Measure.ae_ne volume (1:ℝ)] with t h ne ht
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 ne
    rw [h ⟨hl.1.trans ht.1, ht1⟩, if_neg (not_lt.2 ht.1.le)]
  have i1 : IntervalIntegrable f volume 0 l :=
    (intervalIntegrable_const (c := A)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (e1.mono fun t h ht => (h ht).symm))
  have i2 : IntervalIntegrable f volume l 1 :=
    (intervalIntegrable_const (c := B)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (e2.mono fun t h ht => (h ht).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_ae e1, intervalIntegral.integral_congr_ae e2]
  simp

/-- The inequality that [S-PM] yields from the three-point mixtures. -/
lemma key {g : (ι → ℝ) → ℝ} (hg : MonotoneOn g (cube ι)) (h : SPM FinMix g) (i : ι)
    {z1 z2 : ι → ℝ} (h1 : z1 ∈ cube ι) (h2 : z2 ∈ cube ι) (h12 : z2 ≤ z1)
    {x y y' l : ℝ} (hx : 0 < x) (hxy' : x < y') (hy' : y' < y) (hy : y < 1)
    (hl : l ∈ Ioo (0:ℝ) 1) :
    l * g (Function.update z1 i y') + (1-l) * g (Function.update z2 i x)
      ≤ l * g (Function.update z1 i (x + l*(y-x)))
        + (1-l) * g (Function.update z2 i (x + l*(y-x))) := by
  have hlI : l ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hl
  have hxy : x < y := hxy'.trans hy'
  have pb := prob_bern hlI
  set wi : Fin 3 → ℝ := ![1-y, y-x, x] with hwi
  set qi : Fin 3 → Measure ℝ := ![Measure.dirac 0, bern l, Measure.dirac 1] with hqi
  set wo : ι → Fin 3 → ℝ := fun j => ![1 - z1 j, z1 j - z2 j, z2 j] with hwo
  set qo : Fin 3 → Measure ℝ := ![Measure.dirac 0, Measure.dirac l, Measure.dirac 1] with hqo
  set μ : ι → Measure (ℕ → ℝ) := fun j => if j = i then mix3 wi qi else mix3 (wo j) qo with hμ
  have wi0 : ∀ k, 0 ≤ wi k := by
    intro k; fin_cases k <;> simp [hwi] <;> linarith
  have wo0 : ∀ j k, 0 ≤ wo j k := by
    intro j k
    have := h12 j
    fin_cases k <;> simp [hwo] <;> linarith [(h1 j).2, (h2 j).1]
  have qip : ∀ k, IsProbabilityMeasure (qi k) := by
    intro k; fin_cases k <;> simp only [hqi] <;> first
      | exact (inferInstance : IsProbabilityMeasure (Measure.dirac (0:ℝ)))
      | exact pb
      | exact (inferInstance : IsProbabilityMeasure (Measure.dirac (1:ℝ)))
  have qop : ∀ k, IsProbabilityMeasure (qo k) := by
    intro k; fin_cases k <;> simp only [hqo] <;>
      exact Measure.dirac.isProbabilityMeasure
  have qib : ∀ k, ∀ᵐ a ∂qi k, a ∈ Icc (0:ℝ) 1 := by
    intro k; fin_cases k
    · exact bdd_dirac (by simp)
    · exact bdd_bern l
    · exact bdd_dirac (by simp)
  have qob : ∀ k, ∀ᵐ a ∂qo k, a ∈ Icc (0:ℝ) 1 := by
    intro k; fin_cases k
    · exact bdd_dirac (by simp)
    · exact bdd_dirac hlI
    · exact bdd_dirac (by simp)
  have fm : ∀ j, FinMix (μ j) := by
    intro j
    simp only [hμ]
    split
    · exact finMix_mix3 wi0 (by simp [hwi, Fin.sum_univ_three]) qip qib
    · exact finMix_mix3 (wo0 j) (by simp [hwo, Fin.sum_univ_three]) qop qob
  have prob : ∀ j, IsProbabilityMeasure (μ j) := by
    intro j
    obtain ⟨m, w, q, hw, hq, -, e⟩ := fm j
    constructor
    rw [e, Measure.finsetSum_apply]
    have : ∀ k, IsProbabilityMeasure (q k) := hq
    simpa using hw
  set B : ℕ → ℝ → ℝ := fun n t =>
    (Measure.infinitePi (fun _ : ℕ => bern l)).real {x | t < pool n x} with hB
  have si : ∀ n, 1 ≤ n → ∀ t ∈ Ioo (0:ℝ) 1, surv (μ i) n t = x + (y-x) * B n t := by
    intro n hn t ht
    have e : μ i = mix3 wi qi := by simp [hμ]
    rw [surv, e, real_mix3 wi0, Fin.sum_univ_three]
    change (1-y) * (Measure.infinitePi (fun _ : ℕ => Measure.dirac 0)).real _
      + (y-x) * B n t + x * (Measure.infinitePi (fun _ : ℕ => Measure.dirac 1)).real _ = _
    rw [surv_dirac hn, surv_dirac hn, if_neg (not_lt.2 ht.1.le), if_pos ht.2]
    ring
  have so : ∀ j, j ≠ i → ∀ n, 1 ≤ n → ∀ t ∈ Ioo (0:ℝ) 1,
      surv (μ j) n t = if t < l then z1 j else z2 j := by
    intro j hj n hn t ht
    have e : μ j = mix3 (wo j) qo := by simp [hμ, hj]
    rw [surv, e, real_mix3 (wo0 j), Fin.sum_univ_three]
    change (1 - z1 j) * (Measure.infinitePi (fun _ : ℕ => Measure.dirac 0)).real _
      + (z1 j - z2 j) * (Measure.infinitePi (fun _ : ℕ => Measure.dirac l)).real _
      + z2 j * (Measure.infinitePi (fun _ : ℕ => Measure.dirac 1)).real _ = _
    rw [surv_dirac hn, surv_dirac hn, surv_dirac hn, if_neg (not_lt.2 ht.1.le), if_pos ht.2]
    split_ifs <;> ring
  have vec : ∀ n, 1 ≤ n → ∀ t ∈ Ioo (0:ℝ) 1, (fun j => surv (μ j) n t)
      = Function.update (if t < l then z1 else z2) i (x + (y-x) * B n t) := by
    intro n hn t ht
    funext j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact si n hn t ht
    · rw [Function.update_of_ne hj, so j hj n hn t ht]; split_ifs <;> rfl
  set p := x + l*(y-x) with hp
  have one : rho g μ (pool 1)
      = l * g (Function.update z1 i p) + (1-l) * g (Function.update z2 i p) := by
    rw [rho_pool]
    refine integral_step hl _ _ (ae_of_all _ fun t ht => ?_)
    have : B 1 t = l := surv_bern_one hlI ht
    rw [vec 1 le_rfl t ht, this, show x + (y-x) * l = p by rw [hp]; ring]
    split_ifs <;> rfl
  rw [← one]
  set f : ℕ → ℝ → ℝ := fun n t => g (fun j => surv (μ j) n t) with hf
  set L : ℝ → ℝ := fun t =>
    if t < l then g (Function.update z1 i y') else g (Function.update z2 i x) with hL
  have sv : ∀ n t, (fun j => surv (μ j) n t) ∈ cube ι := fun n t j => surv_mem _ _ _
  have sa : ∀ n, Antitone (fun t j => surv (μ j) n t) := fun n _ _ hst j => surv_anti _ _ hst
  have fa : ∀ n, Antitone (f n) := fun n => comp_anti hg (sa n) (sv n)
  have Lm : Measurable L := Measurable.ite measurableSet_Iio measurable_const measurable_const
  set C := |g 0| + |g 1| with hC
  have bd : ∀ z ∈ cube ι, |g z| ≤ C := by
    intro z hz
    have := g_bounds hg hz
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (g 0), le_abs_self (g 1), abs_nonneg (g 0),
      abs_nonneg (g 1), this.1, this.2]
  have x1 : x ∈ Icc (0:ℝ) 1 := ⟨hx.le, by linarith⟩
  have y1 : y' ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have Lb : ∀ t, |L t| ≤ C := by
    intro t
    simp only [hL]
    split
    · exact bd _ (update_mem h1 i y1)
    · exact bd _ (update_mem h2 i x1)
  have mb : ∀ n t, ‖min (f n t) (L t)‖ ≤ C := by
    intro n t
    rw [Real.norm_eq_abs]
    have a := abs_le.1 (bd _ (sv n t))
    have b := abs_le.1 (Lb t)
    exact abs_le.2 ⟨le_min a.1 b.1, (min_le_left _ _).trans a.2⟩
  have lim : Tendsto (fun n => ∫ t in (0:ℝ)..1, min (f n t) (L t)) atTop
      (𝓝 (∫ t in (0:ℝ)..1, L t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun n => ((fa n).measurable.min Lm).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun t _ => mb n t)
      intervalIntegrable_const ?_
    filter_upwards [Measure.ae_ne volume l, Measure.ae_ne volume (1:ℝ)] with t tl t1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 t1⟩
    refine tendsto_const_nhds.congr' ?_
    have ev : ∀ᶠ n in atTop, L t ≤ f n t := by
      rcases lt_or_gt_of_ne tl with hlt | hgt
      · have : Tendsto (fun n => x + (y-x) * B n t) atTop (𝓝 (x + (y-x) * 1)) :=
          ((bern_surv_low hlI hlt).const_mul _).const_add _
        have hy'' : y' < x + (y-x) * 1 := by linarith
        filter_upwards [this.eventually (lt_mem_nhds hy''), eventually_ge_atTop 1] with n hn hn1
        have m := sv n t
        simp only [hf, hL, if_pos hlt]
        rw [vec n hn1 t ht'] at m ⊢
        rw [if_pos hlt] at m ⊢
        refine hg (update_mem h1 i y1) m (update_le_update_iff.2 ⟨hn.le, fun _ _ => le_rfl⟩)
      · filter_upwards [eventually_ge_atTop 1] with n hn1
        have m := sv n t
        have nl : ¬ t < l := not_lt.2 hgt.le
        simp only [hf, hL, if_neg nl]
        rw [vec n hn1 t ht'] at m ⊢
        rw [if_neg nl] at m ⊢
        refine hg (update_mem h2 i x1) m (update_le_update_iff.2 ⟨?_, fun _ _ => le_rfl⟩)
        have : 0 ≤ B n t := measureReal_nonneg
        nlinarith
    filter_upwards [ev] with n hn
    exact (min_eq_right hn).symm
  have iL : ∫ t in (0:ℝ)..1, L t
      = l * g (Function.update z1 i y') + (1-l) * g (Function.update z2 i x) :=
    integral_step hl _ _ (ae_of_all _ fun t _ => rfl)
  rw [← iL]
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have i1 : IntervalIntegrable (fun t => min (f n t) (L t)) volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact IntegrableOn.of_bound measure_Ioc_lt_top
      ((fa n).measurable.min Lm).aestronglyMeasurable C (ae_of_all _ (mb n))
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one i1 (fa n).intervalIntegrable
    fun t _ => min_le_left _ _) ?_
  exact h μ fm 1 n le_rfl hn

lemma slice_cont {g : (ι → ℝ) → ℝ} (hg : MonotoneOn g (cube ι)) (h : SPM FinMix g) (i : ι)
    {z : ι → ℝ} (hz : z ∈ cube ι) {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun w => g (Function.update z i w)) c := by
  set f := fun w => g (Function.update z i w) with hf
  set C := g 1 - g 0 with hC
  have hC0 : 0 ≤ C := sub_nonneg.2 (g_bounds hg one_mem).1
  rw [Metric.continuousAt_iff]
  intro ε hε
  set r := min (min (c/2) ((1-c)/2)) (min (1/2) (ε / (2*C+1))) with hr
  have r0 : 0 < r := by
    refine lt_min (lt_min (by linarith [hc.1]) (by linarith [hc.2])) (lt_min (by norm_num) ?_)
    positivity
  have r1 : r ≤ c/2 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r ≤ (1-c)/2 := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : r ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have r4 : r ≤ ε / (2*C+1) := (min_le_right _ _).trans (min_le_right _ _)
  have rr : r^2 ≤ r/2 := by nlinarith
  have r20 : 0 < r^2 := by positivity
  set l := (1-r)/(1+r) with hl
  have hlI : l ∈ Ioo (0:ℝ) 1 := by
    constructor
    · exact div_pos (by linarith) (by linarith)
    · rw [hl, div_lt_one (by linarith)]; linarith
  have k := key hg h i hz hz le_rfl (x := c - r) (y := c + r^2) (y' := c + r^2/2) (l := l)
    (by linarith [hc.1]) (by linarith) (by linarith) (by linarith [hc.2]) hlI
  have ep : c - r + l * (c + r^2 - (c-r)) = c - r^2 := by
    have : (1+r) ≠ 0 := by linarith
    rw [hl]; field_simp; ring
  rw [ep] at k
  change l * f (c + r^2/2) + (1-l) * f (c-r) ≤ l * f (c-r^2) + (1-l) * f (c-r^2) at k
  have memI : ∀ w, c - r ≤ w → w ≤ c + r → w ∈ Ioo (0:ℝ) 1 := fun w a b =>
    ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have mono := slice_mono hg hz i
  have bnd : f (c + r^2/2) - f (c - r) ≤ C := by
    have a := (g_bounds hg (update_mem hz i
      (Ioo_subset_Icc_self (memI (c+r^2/2) (by linarith) (by linarith))))).2
    have b := (g_bounds hg (update_mem hz i
      (Ioo_subset_Icc_self (memI (c-r) le_rfl (by linarith))))).1
    exact sub_le_sub a b
  have l1 : 1 - l ≤ 2*r := by
    have : 1 - l = 2*r/(1+r) := by
      have : (1+r) ≠ 0 := by linarith
      rw [hl]; field_simp; ring
    rw [this, div_le_iff₀ (by linarith)]; nlinarith
  have osc : f (c + r^2/2) - f (c - r^2) ≤ 2*r*C := by
    have e : f (c + r^2/2) - f (c - r^2) ≤ (1-l) * (f (c+r^2/2) - f (c-r)) := by nlinarith
    refine e.trans (le_trans (mul_le_mul_of_nonneg_left bnd (by linarith [hlI.2])) ?_)
    exact mul_le_mul_of_nonneg_right l1 hC0
  have small : 2*r*C < ε := by
    rw [le_div_iff₀ (by linarith)] at r4
    nlinarith
  refine ⟨r^2/2, by positivity, fun {w} hw => ?_⟩
  rw [Real.dist_eq, abs_lt] at hw
  have lo : c - r^2 ∈ Ioo (0:ℝ) 1 := memI _ (by linarith) (by linarith)
  have hi : c + r^2/2 ∈ Ioo (0:ℝ) 1 := memI _ (by linarith) (by linarith)
  have wI : w ∈ Ioo (0:ℝ) 1 := memI _ (by linarith) (by linarith)
  have a1 : f (c-r^2) ≤ f w := mono lo wI (by linarith)
  have a2 : f w ≤ f (c+r^2/2) := mono wI hi (by linarith)
  have a3 : f (c-r^2) ≤ f c := mono lo hc (by linarith)
  have a4 : f c ≤ f (c+r^2/2) := mono hc hi (by linarith)
  change dist (f w) (f c) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma key_lim {g : (ι → ℝ) → ℝ} (hg : MonotoneOn g (cube ι)) (h : SPM FinMix g) (i : ι)
    {z1 z2 : ι → ℝ} (h1 : z1 ∈ cube ι) (h2 : z2 ∈ cube ι) (h12 : z2 ≤ z1)
    {x y l : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) (hl : l ∈ Ioo (0:ℝ) 1) :
    l * g (Function.update z1 i y) + (1-l) * g (Function.update z2 i x)
      ≤ l * g (Function.update z1 i (x + l*(y-x)))
        + (1-l) * g (Function.update z2 i (x + l*(y-x))) := by
  have c := (slice_cont hg h i h1 (c := y) ⟨hx.trans hxy, hy⟩).tendsto
  have ht := ((c.mono_left (nhdsWithin_le_nhds (s := Iio y))).const_mul l).add_const
    ((1-l) * g (Function.update z2 i x))
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hxy] with y' hy'
  exact key hg h i h1 h2 h12 hx hy'.1 hy'.2 hy hl

theorem cond_of_spm {g : (ι → ℝ) → ℝ} (hg : MonotoneOn g (cube ι)) (h : SPM FinMix g) :
    Cond g where
  conc i z hz := by
    refine LinearOrder.concaveOn_of_lt (convex_Ioo _ _) fun x hx y hy hxy a b ha hb hab => ?_
    have k := key_lim hg h i hz hz le_rfl (l := b) hx.1 hxy hy.2 ⟨hb, by linarith⟩
    have e : x + b * (y - x) = a • x + b • y := by
      rw [show a = 1 - b by linarith, smul_eq_mul, smul_eq_mul]; ring
    rw [e, show 1 - b = a by linarith] at k
    have e3 : ∀ F : ℝ, b * F + a * F = F := fun F => by linear_combination F * hab
    rw [e3] at k
    change a * _ + b * _ ≤ _
    linarith
  sub i z hz z' hz' hle u hu v hv huv := by
    set A := fun w => g (Function.update z i w) with hA
    set B := fun w => g (Function.update z' i w) with hB
    change A v - B v ≤ A u - B u
    have step : ∀ p s : ℝ, 0 < s → 0 < p - s → p + s < 1 → A (p+s) - A p ≤ B p - B (p-s) := by
      intro p s s0 h0 h1
      have k := key_lim hg h i hz hz' hle (x := p - s) (y := p + s) (l := 1/2) h0
        (by linarith) h1 ⟨by norm_num, by norm_num⟩
      rw [show p - s + 1/2 * (p + s - (p - s)) = p by ring] at k
      change 1/2 * A (p+s) + (1 - 1/2) * B (p-s) ≤ 1/2 * A p + (1-1/2) * B p at k
      linarith
    set s : ℕ → ℝ := fun N => (v-u)/((N:ℝ)+1) with hs
    have s0 : Tendsto s atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (v-u)
      simpa [hs, div_eq_mul_inv] using this
    have lim : Tendsto (fun N => B (v - s N) - B (u - s N)) atTop (𝓝 (B v - B u)) := by
      have cv := (slice_cont hg h i hz' hv).tendsto
      have cu := (slice_cont hg h i hz' hu).tendsto
      refine (cv.comp ?_).sub (cu.comp ?_)
      · simpa using s0.const_sub v
      · simpa using s0.const_sub u
    have : A v - A u ≤ B v - B u := by
      rcases huv.eq_or_lt with rfl | huv
      · simp
      refine ge_of_tendsto lim ?_
      filter_upwards [s0.eventually (gt_mem_nhds hu.1)] with N hN
      have sp : 0 < s N := div_pos (sub_pos.2 huv) (by positivity)
      have tot : ((N+1 : ℕ) : ℝ) * s N = v - u := by
        have : (N:ℝ)+1 ≠ 0 := by positivity
        simp only [hs]; push_cast; field_simp
      have sum : ∑ k ∈ Finset.range (N+1), (A (u + ((k+1 : ℕ):ℝ) * s N) - A (u + (k:ℝ) * s N))
          ≤ ∑ k ∈ Finset.range (N+1),
            (B (u + ((k+1 : ℕ):ℝ) * s N - s N) - B (u + (k:ℝ) * s N - s N)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : ((k+1 : ℕ):ℝ) ≤ ((N+1 : ℕ):ℝ) := by
          exact_mod_cast Finset.mem_range.1 hk
        have hks : ((k+1 : ℕ):ℝ) * s N ≤ v - u := tot ▸ mul_le_mul_of_nonneg_right hk' sp.le
        have e1 : u + ((k+1 : ℕ):ℝ) * s N = (u + (k:ℝ) * s N) + s N := by push_cast; ring
        have knn : 0 ≤ (k:ℝ) * s N := mul_nonneg (Nat.cast_nonneg _) sp.le
        have := step (u + (k:ℝ) * s N) (s N) sp (by linarith) (by linarith [hv.2])
        rw [e1, add_sub_cancel_right]
        exact this
      rw [Finset.sum_range_sub (fun k : ℕ => A (u + (k:ℝ) * s N)),
        Finset.sum_range_sub (fun k : ℕ => B (u + (k:ℝ) * s N - s N))] at sum
      have ev : u + ((N+1 : ℕ):ℝ) * s N = v := by rw [tot]; ring
      simpa only [ev, Nat.cast_zero, zero_mul, add_zero] using sum
    linarith

/-! ## The equivalence -/

lemma finMix_exch {μ : Measure (ℕ → ℝ)} (h : FinMix μ) : Exch μ := by
  obtain ⟨m, w, q, hw, hq, hb, rfl⟩ := h
  have := hq
  refine ⟨⟨?_⟩, ?_, fun σ _ => ?_⟩
  · simpa [Measure.finsetSum_apply] using hw
  · rw [← Measure.sum_fintype, Measure.ae_sum_iff]
    intro k
    exact Measure.ae_smul_measure
      (coord_ae (fun a => a ∈ Icc (0:ℝ) 1) measurableSet_Icc (hb k)) _
  · have hs : Measurable (fun (x : ℕ → ℝ) i => x (σ i)) := by fun_prop
    have inv : ∀ k, (Measure.infinitePi (fun _ : ℕ => q k)).map (fun x i => x (σ i))
        = Measure.infinitePi (fun _ : ℕ => q k) := by
      intro k
      have := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℕ => q k) σ.symm
      convert this using 2
      funext x i
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      simp
    rw [← Measure.sum_fintype, Measure.map_sum hs.aemeasurable]
    congr 1; funext k
    rw [Measure.map_smul, inv]
    exact hs.aemeasurable

/-- **Main theorem.** For every S-distortion function `g` (nondecreasing on the cube, no continuity
assumed) and every class `C` of loss sequences lying between finite mixtures of iid sequences and
exchangeable sequences (e.g. all conditionally iid sequences): [S-PE], [S-PM] and `Cond g` are
equivalent. -/
theorem spe_iff_spm_iff_cond {g : (ι → ℝ) → ℝ} (hg : MonotoneOn g (cube ι))
    (C : Measure (ℕ → ℝ) → Prop) (h1 : ∀ μ, FinMix μ → C μ) (h2 : ∀ μ, C μ → Exch μ) :
    (SPE C g ↔ SPM C g) ∧ (SPM C g ↔ Cond g) := by
  have a : SPE C g → SPM C g := spm_of_spe
  have b : SPM C g → Cond g := fun h => cond_of_spm hg
    fun μ hμ n n' hn hnn => h μ (fun j => h1 _ (hμ j)) n n' hn hnn
  have c : Cond g → SPE C g := fun h μ hμ => spe_of_cond hg h μ fun j => h2 _ (hμ j)
  exact ⟨⟨a, fun h => c (b h)⟩, ⟨b, fun h => a (c h)⟩⟩

/-! ## Non-vacuity: a discontinuous example that has the properties, and one that does not -/

/-- A discontinuous, non-concave two-scenario S-distortion function. -/
noncomputable def gEx (x : Fin 2 → ℝ) : ℝ :=
  (x 0 + x 1 - x 0 * x 1) / 2 + (if x 0 = 1 ∧ x 1 = 1 then 1/2 else 0)

lemma gEx_mono : MonotoneOn gEx (cube (Fin 2)) := by
  intro a ha b hb hab
  have h0 := hab 0; have h1 := hab 1
  unfold gEx
  refine add_le_add ?_ ?_
  · nlinarith [(ha 0).2, (ha 1).2, (hb 0).2, (hb 1).2, (ha 0).1, (ha 1).1,
      mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 (ha 1).2),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (hb 0).2)]
  · by_cases h : a 0 = 1 ∧ a 1 = 1
    · have b0 : b 0 = 1 := le_antisymm (hb 0).2 (h.1 ▸ h0)
      have b1 : b 1 = 1 := le_antisymm (hb 1).2 (h.2 ▸ h1)
      rw [if_pos h, if_pos ⟨b0, b1⟩]
    · rw [if_neg h]; split <;> norm_num

lemma gEx_cond : Cond gEx := by
  have conc_aff : ∀ a b : ℝ, ConcaveOn ℝ (Ioo (0:ℝ) 1) (fun w => a * w + b) := by
    intro a b
    refine ⟨convex_Ioo _ _, fun x _ y _ s t _ _ hst => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination b * hst
  have sl0 : ∀ z : Fin 2 → ℝ, EqOn (fun w => gEx (Function.update z 0 w))
      (fun w => ((1 - z 1)/2) * w + z 1 / 2) (Ioo 0 1) := by
    intro z w hw
    have : w ≠ 1 := hw.2.ne
    simp [gEx, this]; ring
  have sl1 : ∀ z : Fin 2 → ℝ, EqOn (fun w => gEx (Function.update z 1 w))
      (fun w => ((1 - z 0)/2) * w + z 0 / 2) (Ioo 0 1) := by
    intro z w hw
    have : w ≠ 1 := hw.2.ne
    simp [gEx, this]; ring
  constructor
  · intro i z _
    fin_cases i
    · exact (conc_aff _ _).congr (sl0 z).symm
    · exact (conc_aff _ _).congr (sl1 z).symm
  · intro i z _ z' _ hle u hu v hv huv
    fin_cases i
    · change gEx (Function.update z 0 v) - gEx (Function.update z' 0 v)
        ≤ gEx (Function.update z 0 u) - gEx (Function.update z' 0 u)
      rw [show gEx (Function.update z 0 v) = _ from sl0 z hv,
        show gEx (Function.update z' 0 v) = _ from sl0 z' hv,
        show gEx (Function.update z 0 u) = _ from sl0 z hu,
        show gEx (Function.update z' 0 u) = _ from sl0 z' hu]
      nlinarith [mul_nonneg (sub_nonneg.2 (hle 1)) (sub_nonneg.2 huv)]
    · change gEx (Function.update z 1 v) - gEx (Function.update z' 1 v)
        ≤ gEx (Function.update z 1 u) - gEx (Function.update z' 1 u)
      rw [show gEx (Function.update z 1 v) = _ from sl1 z hv,
        show gEx (Function.update z' 1 v) = _ from sl1 z' hv,
        show gEx (Function.update z 1 u) = _ from sl1 z hu,
        show gEx (Function.update z' 1 u) = _ from sl1 z' hu]
      nlinarith [mul_nonneg (sub_nonneg.2 (hle 0)) (sub_nonneg.2 huv)]

theorem gEx_spe : SPE Exch gEx := spe_of_cond gEx_mono gEx_cond

/-- The product `x₀ x₁` (supermodular) has neither property. -/
theorem prod_not_spm : ¬ SPM FinMix (fun x : Fin 2 → ℝ => x 0 * x 1) := by
  intro h
  have hg : MonotoneOn (fun x : Fin 2 → ℝ => x 0 * x 1) (cube (Fin 2)) :=
    fun a ha b hb hab => mul_le_mul (hab 0) (hab 1) (ha 1).1 (hb 0).1
  have := (cond_of_spm hg h).sub 0 1 one_mem 0 zero_mem (fun j => zero_le_one)
    (a := 1/3) (by constructor <;> norm_num) (b := 2/3) (by constructor <;> norm_num) (by norm_num)
  simp at this
  norm_num at this

end SDist

#print axioms SDist.spe_iff_spm_iff_cond
#print axioms SDist.gEx_spe
#print axioms SDist.prod_not_spm
