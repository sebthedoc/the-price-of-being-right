/-
Graewe–Horst liquidation model (arXiv:1611.03435), x = 1, y = 0, deterministic coefficients.
The unique optimal strategy buys shares on a set of positive measure.
-/
import Mathlib

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace RoundTrip

/-- Model data: horizon, impact factors, resilience `ρ` and risk penalty `lam`. -/
structure Model where
  T : ℝ
  η : ℝ
  γ : ℝ
  ρ : ℝ → ℝ
  lam : ℝ → ℝ
  C : ℝ
  hT : 0 < T
  hη : 0 < η
  hγ : 0 < γ
  ρ_meas : Measurable ρ
  lam_meas : Measurable lam
  ρ_nonneg : ∀ t, 0 ≤ ρ t
  lam_nonneg : ∀ t, 0 ≤ lam t
  ρ_le : ∀ t, ρ t ≤ C
  lam_le : ∀ t, lam t ≤ C

variable (m : Model)

/-- Lebesgue measure on the trading period. -/
def μ : Measure ℝ := volume.restrict (Ioc 0 m.T)

instance : IsFiniteMeasure (μ m) := by unfold μ; infer_instance

/-- Position: `X t = 1 - ∫₀ᵗ f`. -/
def X (f : ℝ → ℝ) (t : ℝ) : ℝ := 1 - ∫ s in (0:ℝ)..t, f s

/-- Cumulated resilience `∫₀ᵗ ρ`. -/
def P (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, m.ρ s

/-- Persistent impact: the solution of `dY = (-ρ Y + γ f) dt`, `Y 0 = 0`. -/
def Y (f : ℝ → ℝ) (t : ℝ) : ℝ := m.γ * ∫ s in (0:ℝ)..t, exp (-(P m t - P m s)) * f s

/-- The cost functional (1.1) of the paper. -/
def J (f : ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..m.T, (m.η / 2 * f t ^ 2 + f t * Y m f t + m.lam t / 2 * X f t ^ 2)

/-- Admissible strategies: square integrable rates with `X T = 0`. -/
def Adm (f : ℝ → ℝ) : Prop := MemLp f 2 (μ m) ∧ ∫ t, f t ∂μ m = 1

/-! ### Basic facts -/

lemma ρ_int (a b : ℝ) : IntervalIntegrable m.ρ volume a b := by
  refine (intervalIntegrable_const (c := m.C)).mono_fun' m.ρ_meas.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    simp [abs_of_nonneg (m.ρ_nonneg t), m.ρ_le t]

lemma P_cont : Continuous (P m) :=
  intervalIntegral.continuous_primitive (fun a b => ρ_int m a b) 0

lemma P_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P m t :=
  intervalIntegral.integral_nonneg ht fun s _ => m.ρ_nonneg s

lemma P_mono : Monotone (P m) := fun s t h => by
  have := intervalIntegral.integral_add_adjacent_intervals (ρ_int m 0 s) (ρ_int m s t)
  have h2 : 0 ≤ ∫ u in s..t, m.ρ u := intervalIntegral.integral_nonneg h fun u _ => m.ρ_nonneg u
  unfold P; linarith

lemma ii (a b : ℝ) (ha : a ∈ Icc (0:ℝ) m.T) (hb : b ∈ Icc (0:ℝ) m.T) {f : ℝ → ℝ}
    (hf : Integrable f (μ m)) : IntervalIntegrable f volume a b := by
  have h : IntervalIntegrable f volume 0 m.T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le m.hT.le).2 hf
  apply h.mono_set
  rw [uIcc_of_le m.hT.le]
  exact uIcc_subset_Icc ha hb

lemma T_mem : m.T ∈ Icc (0:ℝ) m.T := ⟨m.hT.le, le_rfl⟩
lemma zero_mem : (0:ℝ) ∈ Icc (0:ℝ) m.T := ⟨le_rfl, m.hT.le⟩

lemma int_μ (g : ℝ → ℝ) : ∫ t in (0:ℝ)..m.T, g t = ∫ t, g t ∂μ m :=
  intervalIntegral.integral_of_le m.hT.le

lemma ae_mem : ∀ᵐ t ∂μ m, t ∈ Ioc 0 m.T := ae_restrict_mem measurableSet_Ioc

/-- Truncated primitive as an integral over the whole period. -/
lemma prim_eq {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) m.T) :
    ∫ s in (0:ℝ)..t, f s = ∫ s, (Iic t).indicator f s ∂μ m := by
  rw [intervalIntegral.integral_of_le ht.1, integral_indicator measurableSet_Iic, μ,
    Measure.restrict_restrict measurableSet_Iic]
  congr 2
  ext s; constructor
  · intro h; exact ⟨h.2, h.1, h.2.trans ht.2⟩
  · intro h; exact ⟨h.2.1, h.1⟩

lemma prim_cont {f : ℝ → ℝ} (hf : Integrable f (μ m)) :
    ContinuousOn (fun t => ∫ s in (0:ℝ)..t, f s) (Icc 0 m.T) := by
  have := intervalIntegral.continuousOn_primitive_interval
    (μ := volume) (f := f) (a := 0) (b := m.T) (by
      rw [uIcc_of_le m.hT.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hf)
  rwa [uIcc_of_le m.hT.le] at this

lemma prim_bound {f : ℝ → ℝ} (hf : Integrable f (μ m)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) m.T) :
    |∫ s in (0:ℝ)..t, f s| ≤ ∫ s, |f s| ∂μ m := by
  rw [prim_eq m ht]
  refine abs_integral_le_integral_abs.trans (integral_mono ?_ hf.abs fun s => ?_)
  · exact (hf.indicator measurableSet_Iic).abs
  · by_cases h : s ∈ Iic t <;> simp [h]

/-- A measurable, essentially bounded factor preserves integrability. -/
lemma bdd_int {α : Type*} [MeasurableSpace α] {ν : Measure α} {g h : α → ℝ} (hg : Integrable g ν)
    (hh : AEStronglyMeasurable h ν) (c : ℝ) (hc : ∀ᵐ x ∂ν, |h x| ≤ c) :
    Integrable (fun x => h x * g x) ν :=
  hg.bdd_mul hh (c := c) (by simpa only [Real.norm_eq_abs] using hc)

lemma lamX_int {f g : ℝ → ℝ} (hf : Integrable f (μ m)) (hg : Integrable g (μ m)) :
    Integrable (fun t => m.lam t * ((∫ s in (0:ℝ)..t, f s) * ∫ s in (0:ℝ)..t, g s)) (μ m) := by
  have h1 : AEStronglyMeasurable (fun t => ∫ s in (0:ℝ)..t, f s) (μ m) :=
    ((prim_cont m hf).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h2 : AEStronglyMeasurable (fun t => ∫ s in (0:ℝ)..t, g s) (μ m) :=
    ((prim_cont m hg).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine Integrable.of_bound (m.lam_meas.aestronglyMeasurable.mul (h1.mul h2))
    (m.C * ((∫ s, |f s| ∂μ m) * ∫ s, |g s| ∂μ m)) ?_
  filter_upwards [ae_mem m] with t ht
  have ht' := Ioc_subset_Icc_self ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (m.lam_nonneg t)]
  have hC : 0 ≤ m.C := (m.lam_nonneg 0).trans (m.lam_le 0)
  gcongr
  · exact m.lam_le t
  · exact prim_bound m hf ht'
  · exact prim_bound m hg ht'

/-! ### The impact kernel -/

/-- `exp (-|∫ₛᵗ ρ|)`. -/
def K (t s : ℝ) : ℝ := exp (-|P m t - P m s|)

lemma K_meas : Measurable (fun z : ℝ × ℝ => K m z.1 z.2) := by
  have := P_cont m
  unfold K; fun_prop

lemma K_le (t s : ℝ) : |K m t s| ≤ 1 := by
  rw [K, abs_of_pos (exp_pos _), exp_le_one_iff]; simp

lemma K_symm (t s : ℝ) : K m t s = K m s t := by rw [K, K, abs_sub_comm]

def Z (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s, K m t s * f s ∂μ m

def B (f g : ℝ → ℝ) : ℝ := ∫ t, f t * Z m g t ∂μ m

lemma Kf_int {f : ℝ → ℝ} (hf : Integrable f (μ m)) (t : ℝ) :
    Integrable (fun s => K m t s * f s) (μ m) :=
  bdd_int hf ((K_meas m).comp measurable_prodMk_left).aestronglyMeasurable 1
    (Eventually.of_forall fun s => K_le m t s)

lemma Z_bound {f : ℝ → ℝ} (hf : Integrable f (μ m)) (t : ℝ) : |Z m f t| ≤ ∫ s, |f s| ∂μ m := by
  refine abs_integral_le_integral_abs.trans (integral_mono (Kf_int m hf t).abs hf.abs fun s => ?_)
  simp only [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (K_le m t s)

lemma Z_meas {f : ℝ → ℝ} (hf : Integrable f (μ m)) : AEStronglyMeasurable (Z m f) (μ m) := by
  have : AEStronglyMeasurable (fun z : ℝ × ℝ => K m z.1 z.2 * f z.2) ((μ m).prod (μ m)) :=
    (K_meas m).aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  exact this.integral_prod_right'

lemma fZ_int {f g : ℝ → ℝ} (hf : Integrable f (μ m)) (hg : Integrable g (μ m)) :
    Integrable (fun t => f t * Z m g t) (μ m) := by
  have := bdd_int hf (Z_meas m hg) _ (Eventually.of_forall fun t => Z_bound m hg t)
  simpa only [mul_comm] using this

lemma prodK_int {f g : ℝ → ℝ} (hf : Integrable f (μ m)) (hg : Integrable g (μ m)) :
    Integrable (fun z : ℝ × ℝ => K m z.1 z.2 * (f z.1 * g z.2)) ((μ m).prod (μ m)) :=
  bdd_int (hf.mul_prod hg) (K_meas m).aestronglyMeasurable 1
    (Eventually.of_forall fun z => K_le m _ _)

lemma B_prod {f g : ℝ → ℝ} (hf : Integrable f (μ m)) (hg : Integrable g (μ m)) :
    B m f g = ∫ z, K m z.1 z.2 * (f z.1 * g z.2) ∂(μ m).prod (μ m) := by
  rw [integral_prod _ (prodK_int m hf hg)]
  unfold B Z
  congr 1; funext t
  rw [← integral_const_mul]
  congr 1; funext s; ring

lemma B_symm {f g : ℝ → ℝ} (hf : Integrable f (μ m)) (hg : Integrable g (μ m)) :
    B m f g = B m g f := by
  rw [B_prod m hf hg, B_prod m hg hf, ← integral_prod_swap]
  congr 1; funext z
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [K_symm]; ring

/-- The exponential kernel is positive semidefinite. -/
lemma B_nonneg {f : ℝ → ℝ} (hf : Integrable f (μ m)) : 0 ≤ B m f f := by
  have hP := (P_cont m).measurable
  set w : ℝ → ℝ → ℝ := fun r t => if P m t ≤ r then exp (P m t) else 0 with hw
  have wmeas : Measurable (fun z : ℝ × ℝ => w z.1 z.2) := by
    refine Measurable.ite (measurableSet_le (hP.comp measurable_snd) measurable_fst) ?_
      measurable_const
    fun_prop
  have wle : ∀ r, ∀ᵐ t ∂μ m, |w r t| ≤ exp (P m m.T) := by
    intro r
    filter_upwards [ae_mem m] with t ht
    simp only [hw]
    split_ifs
    · rw [abs_of_pos (exp_pos _), exp_le_exp]; exact P_mono m ht.2
    · simp [(exp_pos _).le]
  -- pointwise representation of the kernel
  have key : ∀ t s : ℝ, 0 < t → 0 < s →
      ∫ r in Ioi (0:ℝ), 2 * exp (-(2 * r)) * (w r t * w r s) = K m t s := by
    intro t s ht hs
    set M := max (P m t) (P m s) with hM
    have M0 : 0 ≤ M := le_trans (P_nonneg m ht.le) (le_max_left _ _)
    have : (fun r => 2 * exp (-(2 * r)) * (w r t * w r s)) =
        (Ici M).indicator (fun r => 2 * exp (P m t + P m s) * exp (-2 * r)) := by
      funext r
      by_cases h : M ≤ r
      · have h1 : P m t ≤ r := (le_max_left _ _).trans h
        have h2 : P m s ≤ r := (le_max_right _ _).trans h
        rw [indicator_of_mem (mem_Ici.2 h)]
        simp only [hw, if_pos h1, if_pos h2]
        rw [exp_add, show -(2*r) = -2*r by ring]; ring
      · rw [indicator_of_notMem (by simpa using h)]
        rcases not_and_or.1 (fun hh : P m t ≤ r ∧ P m s ≤ r => h (max_le hh.1 hh.2)) with h1 | h1
        all_goals simp [hw, h1]
    rw [this, setIntegral_indicator measurableSet_Ici]
    have e : ∫ r in Ioi (0:ℝ) ∩ Ici M, 2 * exp (P m t + P m s) * exp (-2 * r)
        = ∫ r in Ioi M, 2 * exp (P m t + P m s) * exp (-2 * r) := by
      apply setIntegral_congr_set
      rw [Filter.eventuallyEq_set]
      have h0 : ∀ᵐ r : ℝ, r ≠ M := by
        simp [ae_iff, measure_singleton]
      filter_upwards [h0] with r hr
      change (0 < r ∧ M ≤ r) ↔ M < r
      constructor
      · intro h; exact lt_of_le_of_ne h.2 (Ne.symm hr)
      · intro h; exact ⟨M0.trans_lt h, h.le⟩
    rw [e, integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
    have hab : |P m t - P m s| = 2 * M - (P m t + P m s) := by
      rcases le_total (P m t) (P m s) with h | h
      · rw [hM, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [hM, max_eq_left h, abs_of_nonneg (by linarith)]; ring
    rw [K, hab, show -(2 * M - (P m t + P m s)) = P m t + P m s + -2 * M by ring, exp_add]
    rw [exp_add, exp_add]
    ring
  set ν : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  set F : ℝ → ℝ × ℝ → ℝ := fun r z => 2 * exp (-(2 * r)) * (w r z.1 * w r z.2) * (f z.1 * f z.2)
    with hF
  have eint : Integrable (fun r => 2 * exp (-(2 * r))) ν := by
    have h := exp_neg_integrableOn_Ioi (0:ℝ) (b := 2) (by norm_num)
    have := h.const_mul 2
    simpa only [neg_mul] using this
  have Fint : Integrable (Function.uncurry F) (ν.prod ((μ m).prod (μ m))) := by
    have base : Integrable (fun q : ℝ × (ℝ × ℝ) => 2 * exp (-(2 * q.1)) * (f q.2.1 * f q.2.2))
        (ν.prod ((μ m).prod (μ m))) := eint.mul_prod (hf.mul_prod hf)
    have hm : Measurable (fun q : ℝ × (ℝ × ℝ) => w q.1 q.2.1 * w q.1 q.2.2) :=
      (wmeas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (wmeas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    have hb : ∀ᵐ q ∂ν.prod ((μ m).prod (μ m)),
        |w q.1 q.2.1 * w q.1 q.2.2| ≤ exp (P m m.T) * exp (P m m.T) := by
      have h2 : ∀ᵐ z ∂(μ m).prod (μ m), z.1 ∈ Ioc 0 m.T ∧ z.2 ∈ Ioc 0 m.T := by
        rw [μ, Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      have h3 := Measure.quasiMeasurePreserving_snd (μ := ν) (ν := (μ m).prod (μ m)) |>.ae h2
      filter_upwards [h3] with q hq
      have : ∀ t ∈ Ioc 0 m.T, |w q.1 t| ≤ exp (P m m.T) := by
        intro t ht
        simp only [hw]
        split_ifs
        · rw [abs_of_pos (exp_pos _), exp_le_exp]; exact P_mono m ht.2
        · simp [(exp_pos _).le]
      rw [abs_mul]
      exact mul_le_mul (this _ hq.1) (this _ hq.2) (abs_nonneg _) (exp_pos _).le
    refine (bdd_int base hm.aestronglyMeasurable _ hb).congr (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry, hF]; ring
  have e1 : B m f f = ∫ z, (∫ r, F r z ∂ν) ∂(μ m).prod (μ m) := by
    rw [B_prod m hf hf]
    refine integral_congr_ae ?_
    have h2 : ∀ᵐ z ∂(μ m).prod (μ m), z.1 ∈ Ioc 0 m.T ∧ z.2 ∈ Ioc 0 m.T := by
      rw [μ, Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [h2] with z hz
    rw [← key z.1 z.2 hz.1.1 hz.2.1, ← integral_mul_const]
  rw [e1, ← integral_integral_swap Fint]
  refine integral_nonneg fun r => ?_
  have : ∫ z, F r z ∂(μ m).prod (μ m)
      = 2 * exp (-(2 * r)) * ((∫ t, w r t * f t ∂μ m) * ∫ t, w r t * f t ∂μ m) := by
    rw [← integral_prod_mul, ← integral_const_mul]
    congr 1; funext z; simp only [hF]; ring
  change 0 ≤ ∫ z, F r z ∂(μ m).prod (μ m)
  rw [this]
  exact mul_nonneg (by positivity) (mul_self_nonneg _)

/-! ### The cost in symmetric form -/

lemma fY_eq {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioc 0 m.T) :
    f t * Y m f t = m.γ * ∫ s, (Iic t).indicator (fun s => K m t s * (f t * f s)) s ∂μ m := by
  have ht' := Ioc_subset_Icc_self ht
  rw [← prim_eq m ht', Y]
  have : ∫ s in (0:ℝ)..t, K m t s * (f t * f s)
      = ∫ s in (0:ℝ)..t, f t * (exp (-(P m t - P m s)) * f s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1.le] at hs
    have : P m s ≤ P m t := P_mono m hs.2
    simp only [K]
    rw [abs_of_nonneg (by linarith)]; ring
  rw [this, intervalIntegral.integral_const_mul]; ring

lemma fY_int_eq {f : ℝ → ℝ} (hf : Integrable f (μ m)) :
    Integrable (fun t => f t * Y m f t) (μ m) ∧ ∫ t, f t * Y m f t ∂μ m = m.γ / 2 * B m f f := by
  set S : Set (ℝ × ℝ) := {z | z.2 ≤ z.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  set g : ℝ × ℝ → ℝ := fun z => K m z.1 z.2 * (f z.1 * f z.2) with hg
  have gint : Integrable g ((μ m).prod (μ m)) := prodK_int m hf hf
  have Sint := gint.indicator hS
  have e1 : (fun t => f t * Y m f t) =ᵐ[μ m] fun t => m.γ * ∫ s, S.indicator g (t, s) ∂μ m := by
    filter_upwards [ae_mem m] with t ht
    rw [fY_eq m ht]
    congr 2
  have I1 : Integrable (fun t => m.γ * ∫ s, S.indicator g (t, s) ∂μ m) (μ m) :=
    Sint.integral_prod_left.const_mul _
  refine ⟨I1.congr e1.symm, ?_⟩
  rw [integral_congr_ae e1, integral_const_mul, ← integral_prod _ Sint]
  -- the two triangles are equal and fill the square
  have hswap : ∫ z, S.indicator g z ∂(μ m).prod (μ m)
      = ∫ z, S.indicator g z.swap ∂(μ m).prod (μ m) := (integral_prod_swap _).symm
  have diag : ∀ᵐ z ∂(μ m).prod (μ m), z.1 ≠ z.2 := by
    have hD : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [Measure.ae_prod_iff_ae_ae hD]
    refine Eventually.of_forall fun x => ?_
    have : ∀ᵐ y : ℝ, x ≠ y := by
      simp [ae_iff, measure_singleton]
    exact ae_restrict_of_ae this
  have esum : (fun z => S.indicator g z + S.indicator g z.swap) =ᵐ[(μ m).prod (μ m)] g := by
    filter_upwards [diag] with z hz
    have gs : g z.swap = g z := by
      simp only [hg, Prod.fst_swap, Prod.snd_swap]; rw [K_symm]; ring
    rcases lt_or_gt_of_ne hz with h | h
    · have h1 : z ∉ S := by simpa [S] using h
      have h2 : z.swap ∈ S := by simpa [S] using h.le
      simp [h1, h2, gs]
    · have h1 : z ∈ S := by simpa [S] using h.le
      have h2 : z.swap ∉ S := by simpa [S] using h
      simp [h1, h2]
  have := integral_congr_ae esum
  have Sint' : Integrable (fun z => S.indicator g z.swap) ((μ m).prod (μ m)) := Sint.swap
  rw [integral_add Sint Sint', ← hswap] at this
  rw [B_prod m hf hf, ← this]; ring

/-- The quadratic part of the cost. -/
def Q (h : ℝ → ℝ) : ℝ :=
  m.η / 2 * (∫ t, h t ^ 2 ∂μ m) + m.γ / 2 * B m h h
    + 1 / 2 * ∫ t, m.lam t * ((∫ s in (0:ℝ)..t, h s) * ∫ s in (0:ℝ)..t, h s) ∂μ m

lemma X_eq (f : ℝ → ℝ) (t : ℝ) : X f t = 1 - ∫ s in (0:ℝ)..t, f s := rfl

lemma lamXX_int {f : ℝ → ℝ} (hf : Integrable f (μ m)) :
    Integrable (fun t => m.lam t * X f t ^ 2) (μ m) := by
  have h1 : Integrable m.lam (μ m) := Integrable.of_bound m.lam_meas.aestronglyMeasurable m.C
    (Eventually.of_forall fun t => by simp [abs_of_nonneg (m.lam_nonneg t), m.lam_le t])
  have h2 := bdd_int h1 (h := fun t => X f t ^ 2)
    ((((continuousOn_const.sub (prim_cont m hf)).pow 2).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((1 + ∫ s, |f s| ∂μ m) ^ 2) (by
      filter_upwards [ae_mem m] with t ht
      have := prim_bound m hf (Ioc_subset_Icc_self ht)
      rw [abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact (abs_sub _ _).trans (by simpa using this))
  simpa only [mul_comm] using h2

lemma J_eq {f : ℝ → ℝ} (hf : MemLp f 2 (μ m)) :
    J m f = m.η / 2 * (∫ t, f t ^ 2 ∂μ m) + m.γ / 2 * B m f f
      + 1 / 2 * ∫ t, m.lam t * X f t ^ 2 ∂μ m := by
  have hf1 := hf.integrable one_le_two
  have a1 : Integrable (fun t => m.η / 2 * f t ^ 2) (μ m) := hf.integrable_sq.const_mul _
  obtain ⟨a2, e2⟩ := fY_int_eq m hf1
  have a3 : Integrable (fun t => m.lam t / 2 * X f t ^ 2) (μ m) :=
    ((lamXX_int m hf1).const_mul (1/2)).congr (Eventually.of_forall fun t => by simp only; ring)
  have a12 : Integrable (fun t => m.η / 2 * f t ^ 2 + f t * Y m f t) (μ m) := a1.add a2
  rw [J, int_μ, integral_add a12 a3, integral_add a1 a2, e2, integral_const_mul,
    ← integral_const_mul (1/2 : ℝ)]
  congr 2; funext t; ring

lemma Q_lower {h : ℝ → ℝ} (hh : MemLp h 2 (μ m)) : m.η / 2 * (∫ t, h t ^ 2 ∂μ m) ≤ Q m h := by
  have h1 := mul_nonneg (half_pos m.hγ).le (B_nonneg m (hh.integrable one_le_two))
  have h2 : 0 ≤ ∫ t, m.lam t * ((∫ s in (0:ℝ)..t, h s) * ∫ s in (0:ℝ)..t, h s) ∂μ m :=
    integral_nonneg fun t => mul_nonneg (m.lam_nonneg t) (mul_self_nonneg _)
  unfold Q; linarith

lemma J_nonneg {f : ℝ → ℝ} (hf : MemLp f 2 (μ m)) : 0 ≤ J m f := by
  rw [J_eq m hf]
  have h0 : 0 ≤ ∫ t, f t ^ 2 ∂μ m := integral_nonneg fun t => sq_nonneg _
  have h1 := mul_nonneg (half_pos m.hγ).le (B_nonneg m (hf.integrable one_le_two))
  have h2 : 0 ≤ ∫ t, m.lam t * X f t ^ 2 ∂μ m :=
    integral_nonneg fun t => mul_nonneg (m.lam_nonneg t) (sq_nonneg _)
  have := mul_nonneg (half_pos m.hη).le h0
  linarith

/-! ### First variation -/

/-- `∫₀ᵗ lam X`. -/
def Λint (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, m.lam s * X f s

/-- The gradient of the cost. -/
def G (f : ℝ → ℝ) (t : ℝ) : ℝ := m.η * f t + m.γ * Z m f t + Λint m f t

lemma lamX1_int {f : ℝ → ℝ} (hf : Integrable f (μ m)) :
    Integrable (fun t => m.lam t * X f t) (μ m) := by
  have h1 : Integrable m.lam (μ m) := Integrable.of_bound m.lam_meas.aestronglyMeasurable m.C
    (Eventually.of_forall fun t => by simp [abs_of_nonneg (m.lam_nonneg t), m.lam_le t])
  have h2 := bdd_int h1 (h := X f)
    (((continuousOn_const.sub (prim_cont m hf)).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (1 + ∫ s, |f s| ∂μ m) (by
      filter_upwards [ae_mem m] with t ht
      have := prim_bound m hf (Ioc_subset_Icc_self ht)
      exact (abs_sub _ _).trans (by simpa using this))
  simpa only [mul_comm] using h2

lemma Λ_cont {f : ℝ → ℝ} (hf : Integrable f (μ m)) : ContinuousOn (Λint m f) (Icc 0 m.T) :=
  prim_cont m (lamX1_int m hf)

lemma G_memLp {f : ℝ → ℝ} (hf : MemLp f 2 (μ m)) : MemLp (G m f) 2 (μ m) := by
  have hf1 := hf.integrable one_le_two
  have h2 : MemLp (Z m f) 2 (μ m) := MemLp.of_bound (Z_meas m hf1) _
    (Eventually.of_forall fun t => by simpa using Z_bound m hf1 t)
  have h3 : MemLp (Λint m f) 2 (μ m) := by
    refine MemLp.of_bound (((Λ_cont m hf1).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc) (∫ s, |m.lam s * X f s| ∂μ m) ?_
    filter_upwards [ae_mem m] with t ht
    exact prim_bound m (lamX1_int m hf1) (Ioc_subset_Icc_self ht)
  exact ((hf.const_mul m.η).add (h2.const_mul m.γ)).add h3

/-- Integration by parts for the risk term, for a perturbation with total mass zero. -/
lemma parts {f h : ℝ → ℝ} (hf : Integrable f (μ m)) (hh : Integrable h (μ m))
    (h0 : ∫ t, h t ∂μ m = 0) :
    ∫ t, (m.lam t * X f t) * (∫ s in (0:ℝ)..t, h s) ∂μ m = -∫ s, h s * Λint m f s ∂μ m := by
  have gint := lamX1_int m hf
  set g := fun t => m.lam t * X f t with hg
  set S : Set (ℝ × ℝ) := {z | z.2 ≤ z.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  set F : ℝ → ℝ → ℝ := fun t s => S.indicator (fun z => g z.1 * h z.2) (t, s)
  have Fint : Integrable (Function.uncurry F) ((μ m).prod (μ m)) := (gint.mul_prod hh).indicator hS
  have e1 : (fun t => g t * ∫ s in (0:ℝ)..t, h s) =ᵐ[μ m] fun t => ∫ s, F t s ∂μ m := by
    filter_upwards [ae_mem m] with t ht
    rw [prim_eq m (Ioc_subset_Icc_self ht), ← integral_const_mul]
    congr 1; funext s
    by_cases c : s ≤ t <;> simp [F, S, c]
  have e2 : (fun s => ∫ t, F t s ∂μ m) =ᵐ[μ m]
      fun s => h s * (∫ t, g t ∂μ m) - h s * Λint m f s := by
    filter_upwards [ae_mem m] with s hs
    have hs' := Ioc_subset_Icc_self hs
    have a : Λint m f s = ∫ t, (Iic s).indicator g t ∂μ m := prim_eq m hs'
    have ne : ∀ᵐ t ∂μ m, t ≠ s := by
      have : ∀ᵐ t : ℝ, t ≠ s := by
        simp [ae_iff, measure_singleton]
      exact ae_restrict_of_ae this
    have b : (fun t => F t s) =ᵐ[μ m] fun t => h s * g t - h s * (Iic s).indicator g t := by
      filter_upwards [ne] with t hts
      rcases lt_or_gt_of_ne hts with c | c
      · have c1 : ¬ s ≤ t := not_le.2 c
        have c2 : t ∈ Iic s := c.le
        simp [F, S, c1, c2]
      · have c1 : s ≤ t := c.le
        have c2 : t ∉ Iic s := not_le.2 c
        simp [F, S, c1, c2, mul_comm]
    have i1 : Integrable (fun t => h s * g t) (μ m) := gint.const_mul _
    have i2 : Integrable (fun t => h s * (Iic s).indicator g t) (μ m) :=
      (gint.indicator measurableSet_Iic).const_mul _
    rw [integral_congr_ae b, integral_sub i1 i2, integral_const_mul, integral_const_mul, a]
  have j1 : Integrable (fun s => h s * (∫ t, g t ∂μ m)) (μ m) := hh.mul_const _
  have j2 : Integrable (fun s => h s * Λint m f s) (μ m) := by
    have := bdd_int hh (h := Λint m f) (((Λ_cont m hf).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) (∫ s, |g s| ∂μ m) (by
        filter_upwards [ae_mem m] with t ht
        exact prim_bound m gint (Ioc_subset_Icc_self ht))
    simpa only [mul_comm] using this
  change ∫ t, g t * (∫ s in (0:ℝ)..t, h s) ∂μ m = _
  rw [integral_congr_ae e1, integral_integral_swap Fint, integral_congr_ae e2,
    integral_sub j1 j2, integral_mul_const, h0]
  ring

lemma hG_int {f h : ℝ → ℝ} (hf : MemLp f 2 (μ m)) (hh : MemLp h 2 (μ m)) :
    Integrable (fun t => h t * G m f t) (μ m) := hh.integrable_mul (G_memLp m hf)

/-- Exact second order expansion of the cost along mass zero perturbations. -/
lemma expand {f h : ℝ → ℝ} (hf : MemLp f 2 (μ m)) (hh : MemLp h 2 (μ m))
    (h0 : ∫ t, h t ∂μ m = 0) :
    J m (fun t => f t + h t) = J m f + (∫ t, h t * G m f t ∂μ m) + Q m h := by
  have hf1 := hf.integrable one_le_two
  have hh1 := hh.integrable one_le_two
  have hfh : MemLp (fun t => f t + h t) 2 (μ m) := hf.add hh
  have sq : ∫ t, (f t + h t) ^ 2 ∂μ m
      = (∫ t, f t ^ 2 ∂μ m) + 2 * (∫ t, h t * f t ∂μ m) + ∫ t, h t ^ 2 ∂μ m := by
    have i2 : Integrable (fun t => 2 * (h t * f t)) (μ m) := (hh.integrable_mul hf).const_mul 2
    have i12 : Integrable (fun t => f t ^ 2 + 2 * (h t * f t)) (μ m) := hf.integrable_sq.add i2
    rw [← integral_const_mul, ← integral_add hf.integrable_sq i2,
      ← integral_add i12 hh.integrable_sq]
    congr 1; funext t; ring
  have Zadd : ∀ t, Z m (fun t => f t + h t) t = Z m f t + Z m h t := by
    intro t
    unfold Z
    rw [← integral_add (Kf_int m hf1 t) (Kf_int m hh1 t)]
    congr 1; funext s; ring
  have Badd : B m (fun t => f t + h t) (fun t => f t + h t)
      = B m f f + 2 * B m h f + B m h h := by
    have s := B_symm m hf1 hh1
    have i1 := fZ_int m hf1 hf1
    have i2 := fZ_int m hf1 hh1
    have i3 := fZ_int m hh1 hf1
    have i4 := fZ_int m hh1 hh1
    have e : B m (fun t => f t + h t) (fun t => f t + h t)
        = B m f f + B m f h + B m h f + B m h h := by
      unfold B
      have i12 : Integrable (fun t => f t * Z m f t + f t * Z m h t) (μ m) := i1.add i2
      have i123 : Integrable (fun t => f t * Z m f t + f t * Z m h t + h t * Z m f t) (μ m) :=
        i12.add i3
      rw [← integral_add i1 i2, ← integral_add i12 i3, ← integral_add i123 i4]
      congr 1; funext t; rw [Zadd]; ring
    rw [e, s]; ring
  have Ladd : ∫ t, m.lam t * X (fun t => f t + h t) t ^ 2 ∂μ m
      = (∫ t, m.lam t * X f t ^ 2 ∂μ m)
        - 2 * (∫ t, (m.lam t * X f t) * (∫ s in (0:ℝ)..t, h s) ∂μ m)
        + ∫ t, m.lam t * ((∫ s in (0:ℝ)..t, h s) * ∫ s in (0:ℝ)..t, h s) ∂μ m := by
    have i1 := lamXX_int m hf1
    have i2 : Integrable (fun t => (m.lam t * X f t) * (∫ s in (0:ℝ)..t, h s)) (μ m) := by
      have := bdd_int (lamX1_int m hf1) (h := fun t => ∫ s in (0:ℝ)..t, h s)
        (((prim_cont m hh1).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (∫ s, |h s| ∂μ m) (by
          filter_upwards [ae_mem m] with t ht
          exact prim_bound m hh1 (Ioc_subset_Icc_self ht))
      simpa only [mul_comm] using this
    have i3 := lamX_int m hh1 hh1
    have i2' : Integrable (fun t => 2 * ((m.lam t * X f t) * (∫ s in (0:ℝ)..t, h s))) (μ m) :=
      i2.const_mul 2
    have i12 : Integrable (fun t => m.lam t * X f t ^ 2
        - 2 * ((m.lam t * X f t) * (∫ s in (0:ℝ)..t, h s))) (μ m) := i1.sub i2'
    rw [← integral_const_mul, ← integral_sub i1 i2', ← integral_add i12 i3]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem m] with t ht
    have ht' := Ioc_subset_Icc_self ht
    have : X (fun t => f t + h t) t = X f t - ∫ s in (0:ℝ)..t, h s := by
      rw [X_eq, X_eq, intervalIntegral.integral_add (ii m 0 t (zero_mem m) ht' hf1)
        (ii m 0 t (zero_mem m) ht' hh1)]
      ring
    rw [this]; ring
  have Gsplit : ∫ t, h t * G m f t ∂μ m
      = m.η * (∫ t, h t * f t ∂μ m) + m.γ * B m h f + ∫ t, h t * Λint m f t ∂μ m := by
    have i1 : Integrable (fun t => m.η * (h t * f t)) (μ m) := (hh.integrable_mul hf).const_mul _
    have i2 : Integrable (fun t => m.γ * (h t * Z m f t)) (μ m) := (fZ_int m hh1 hf1).const_mul _
    have i3 : Integrable (fun t => h t * Λint m f t) (μ m) := by
      have := bdd_int hh1 (h := Λint m f) (((Λ_cont m hf1).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (∫ s, |m.lam s * X f s| ∂μ m) (by
          filter_upwards [ae_mem m] with t ht
          exact prim_bound m (lamX1_int m hf1) (Ioc_subset_Icc_self ht))
      simpa only [mul_comm] using this
    have i12 : Integrable (fun t => m.η * (h t * f t) + m.γ * (h t * Z m f t)) (μ m) := i1.add i2
    unfold B
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 i3]
    congr 1; funext t; unfold G; ring
  rw [J_eq m hfh, J_eq m hf, Gsplit, sq, Badd, Ladd, parts m hf1 hh1 h0]
  unfold Q; ring

/-! ### Existence, first order condition, uniqueness -/

lemma sq_le_mass {h : ℝ → ℝ} (hh : MemLp h 2 (μ m)) :
    (∫ t, |h t| ∂μ m) ^ 2 ≤ m.T * ∫ t, h t ^ 2 ∂μ m := by
  have hh1 := hh.integrable one_le_two
  set A := ∫ t, |h t| ∂μ m with hA
  have mass : (μ m).real univ = m.T := by
    simp [μ, Measure.real, ENNReal.toReal_ofReal m.hT.le]
  have key : 0 ≤ ∫ t, (m.T * |h t| - A) ^ 2 ∂μ m := integral_nonneg fun t => sq_nonneg _
  have e : ∫ t, (m.T * |h t| - A) ^ 2 ∂μ m
      = m.T ^ 2 * (∫ t, h t ^ 2 ∂μ m) - 2 * m.T * A * A + m.T * A ^ 2 := by
    have i1 : Integrable (fun t => m.T ^ 2 * h t ^ 2) (μ m) := hh.integrable_sq.const_mul _
    have i2 : Integrable (fun t => 2 * m.T * A * |h t|) (μ m) := hh1.abs.const_mul _
    have i12 : Integrable (fun t => m.T ^ 2 * h t ^ 2 - 2 * m.T * A * |h t|) (μ m) := i1.sub i2
    have : (fun t => (m.T * |h t| - A) ^ 2)
        = fun t => (m.T ^ 2 * h t ^ 2 - 2 * m.T * A * |h t|) + A ^ 2 := by
      funext t; rw [← sq_abs (h t)]; ring
    rw [this, integral_add i12 (integrable_const _), integral_sub i1 i2, integral_const_mul,
      integral_const_mul, integral_const, mass, smul_eq_mul]
  rw [e] at key
  have : 0 ≤ m.T * (m.T * (∫ t, h t ^ 2 ∂μ m) - A ^ 2) := by linarith
  have := nonneg_of_mul_nonneg_right this m.hT
  linarith

lemma Q_upper : ∃ c, 0 ≤ c ∧ ∀ h, MemLp h 2 (μ m) → Q m h ≤ c * ∫ t, h t ^ 2 ∂μ m := by
  have hC : 0 ≤ m.C := (m.lam_nonneg 0).trans (m.lam_le 0)
  have hT := m.hT.le
  have hγ := m.hγ.le
  refine ⟨m.η / 2 + m.γ / 2 * m.T + 1 / 2 * (m.C * m.T * m.T), ?_, ?_⟩
  · have := m.hη.le
    positivity
  intro h hh
  have hh1 := hh.integrable one_le_two
  have A2 := sq_le_mass m hh
  set A := ∫ t, |h t| ∂μ m with hA
  set S := ∫ t, h t ^ 2 ∂μ m with hS
  have hB : B m h h ≤ A ^ 2 := by
    unfold B
    have : ∫ t, h t * Z m h t ∂μ m ≤ ∫ t, |h t| * A ∂μ m := by
      refine integral_mono (fZ_int m hh1 hh1) (hh1.abs.mul_const _) fun t => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Z_bound m hh1 t) (abs_nonneg _)
    rw [integral_mul_const, ← hA] at this
    rw [sq]; exact this
  have hL : ∫ t, m.lam t * ((∫ s in (0:ℝ)..t, h s) * ∫ s in (0:ℝ)..t, h s) ∂μ m
      ≤ m.C * A ^ 2 * m.T := by
    have : ∫ t, m.lam t * ((∫ s in (0:ℝ)..t, h s) * ∫ s in (0:ℝ)..t, h s) ∂μ m
        ≤ ∫ _, m.C * A ^ 2 ∂μ m := by
      refine integral_mono_ae (lamX_int m hh1 hh1) (integrable_const _) ?_
      filter_upwards [ae_mem m] with t ht
      have b := prim_bound m hh1 (Ioc_subset_Icc_self ht)
      refine mul_le_mul (m.lam_le t) ?_ (mul_self_nonneg _) hC
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) b 2
    have mass : (μ m).real univ = m.T := by
      simp [μ, Measure.real, ENNReal.toReal_ofReal hT]
    rw [integral_const, mass, smul_eq_mul] at this
    linarith
  have h1 : m.γ / 2 * B m h h ≤ m.γ / 2 * (m.T * S) :=
    mul_le_mul_of_nonneg_left (hB.trans A2) (by linarith)
  have h2 : m.C * A ^ 2 * m.T ≤ m.C * (m.T * S) * m.T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left A2 hC) hT
  unfold Q
  rw [← hS]
  nlinarith [hL, h1, h2]

lemma Lp_sq (F : Lp ℝ 2 (μ m)) : ∫ t, (F : ℝ → ℝ) t ^ 2 ∂μ m = ‖F‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1; funext t; simp [sq]

lemma adm_nonempty : Adm m (fun _ => m.T⁻¹) := by
  refine ⟨memLp_const _, ?_⟩
  have mass : (μ m).real univ = m.T := by
    simp [μ, Measure.real, ENNReal.toReal_ofReal m.hT.le]
  rw [integral_const, mass, smul_eq_mul, mul_inv_cancel₀ m.hT.ne']

/-- There is an optimal strategy. -/
theorem exists_opt : ∃ f, Adm m f ∧ ∀ g, Adm m g → J m f ≤ J m g := by
  set V : Set ℝ := J m '' {f | Adm m f}
  have Vne : V.Nonempty := ⟨_, _, adm_nonempty m, rfl⟩
  have Vbdd : BddBelow V := ⟨0, by
    rintro _ ⟨f, hf, rfl⟩; exact J_nonneg m hf.1⟩
  set I := sInf V with hI
  have low : ∀ g, Adm m g → I ≤ J m g := fun g hg => csInf_le Vbdd ⟨g, hg, rfl⟩
  have seq : ∀ n : ℕ, ∃ f, Adm m f ∧ J m f < I + 1 / ((n:ℝ) + 1) := by
    intro n
    obtain ⟨_, ⟨f, hf, rfl⟩, h⟩ := exists_lt_of_csInf_lt Vne
      (show sInf V < I + 1 / ((n:ℝ) + 1) by rw [← hI]; exact lt_add_of_pos_right _ (by positivity))
    exact ⟨f, hf, h⟩
  choose u hu hJ using seq
  set U : ℕ → Lp ℝ 2 (μ m) := fun n => (hu n).1.toLp (u n)
  -- the minimising sequence is Cauchy, by strict convexity
  have dist_bound : ∀ n k, m.η / 8 * ‖U n - U k‖ ^ 2 ≤ (1 / ((n:ℝ) + 1) + 1 / ((k:ℝ) + 1)) / 2 := by
    intro n k
    set c : ℝ → ℝ := fun t => (u n t + u k t) / 2 with hc
    set h : ℝ → ℝ := fun t => (u n t - u k t) / 2 with hh
    have cm : MemLp c 2 (μ m) := by
      have := ((hu n).1.add (hu k).1).const_mul (1/2 : ℝ)
      refine this.ae_eq (Eventually.of_forall fun t => ?_)
      simp [hc]; ring
    have hm : MemLp h 2 (μ m) := by
      have := ((hu n).1.sub (hu k).1).const_mul (1/2 : ℝ)
      refine this.ae_eq (Eventually.of_forall fun t => ?_)
      simp [hh]; ring
    have in1 := (hu n).1.integrable one_le_two
    have ik1 := (hu k).1.integrable one_le_two
    have cadm : Adm m c := by
      refine ⟨cm, ?_⟩
      simp only [hc]
      rw [integral_div, integral_add in1 ik1, (hu n).2, (hu k).2]; norm_num
    have h0 : ∫ t, h t ∂μ m = 0 := by
      simp only [hh]
      rw [integral_div, integral_sub in1 ik1, (hu n).2, (hu k).2]; norm_num
    have h0' : ∫ t, (-h t) ∂μ m = 0 := by rw [integral_neg, h0, neg_zero]
    have e1 := expand m cm hm h0
    have e2 := expand m (h := fun t => -h t) cm hm.neg h0'
    have a1 : (fun t => c t + h t) = u n := by funext t; simp only [hc, hh]; ring
    have a2 : (fun t => c t + -h t) = u k := by funext t; simp only [hc, hh]; ring
    rw [a1] at e1; rw [a2] at e2
    have cross : ∫ t, (-h t) * G m c t ∂μ m = -∫ t, h t * G m c t ∂μ m := by
      rw [← integral_neg]; congr 1; funext t; ring
    have Qneg : Q m (fun t => -h t) = Q m h := by
      have z : ∀ t, Z m (fun t => -h t) t = -Z m h t := fun t => by
        unfold Z; rw [← integral_neg]; congr 1; funext s; ring
      unfold Q B
      simp only [z, neg_mul_neg, intervalIntegral.integral_neg, neg_sq]
    rw [cross, Qneg] at e2
    have hQ := Q_lower m hm
    have normeq : ∫ t, h t ^ 2 ∂μ m = ‖U n - U k‖ ^ 2 / 4 := by
      rw [← Lp_sq, ← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (U n) (U k), (hu n).1.coeFn_toLp, (hu k).1.coeFn_toLp]
        with t a b d
      rw [a, Pi.sub_apply, b, d]; simp only [hh]; ring
    rw [normeq] at hQ
    have := low c cadm
    have := hJ n
    have := hJ k
    linarith
  have cauchy : CauchySeq U := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hη := m.hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < m.η / 8 * ε ^ 2 by positivity)
    refine ⟨N, fun n hn k hk => ?_⟩
    have b1 : 1 / ((n:ℝ) + 1) ≤ 1 / ((N:ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.succ_le_succ hn
    have b2 : 1 / ((k:ℝ) + 1) ≤ 1 / ((N:ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.succ_le_succ hk
    have := dist_bound n k
    have lt : m.η / 8 * ‖U n - U k‖ ^ 2 < m.η / 8 * ε ^ 2 := by linarith
    have := lt_of_mul_lt_mul_left lt (by positivity)
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le this
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete cauchy
  set f : ℝ → ℝ := (F : ℝ → ℝ) with hf
  have fm : MemLp f 2 (μ m) := Lp.memLp F
  have dm : ∀ n, MemLp (fun t => u n t - f t) 2 (μ m) := fun n => (hu n).1.sub fm
  have nd : Tendsto (fun n => ‖U n - F‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hF
  have dsq : ∀ n, ∫ t, (u n t - f t) ^ 2 ∂μ m = ‖U n - F‖ ^ 2 := by
    intro n
    rw [← Lp_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (U n) F, (hu n).1.coeFn_toLp] with t a b
    rw [a, Pi.sub_apply, b]
  -- the limit keeps the liquidation constraint
  have mass1 : ∫ t, f t ∂μ m = 1 := by
    have le : ∀ n, |1 - ∫ t, f t ∂μ m| ≤ Real.sqrt m.T * ‖U n - F‖ := by
      intro n
      have i1 := (hu n).1.integrable one_le_two
      have i2 := fm.integrable one_le_two
      have : 1 - ∫ t, f t ∂μ m = ∫ t, (u n t - f t) ∂μ m := by
        rw [integral_sub i1 i2, (hu n).2]
      rw [this]
      refine abs_integral_le_integral_abs.trans ?_
      have := sq_le_mass m (dm n)
      rw [dsq] at this
      have s := Real.le_sqrt_of_sq_le this
      rwa [Real.sqrt_mul m.hT.le, Real.sqrt_sq (norm_nonneg _)] at s
    have t0 : Tendsto (fun n => Real.sqrt m.T * ‖U n - F‖) atTop (𝓝 0) := by
      simpa using nd.const_mul (Real.sqrt m.T)
    have := ge_of_tendsto' t0 le
    have := abs_nonpos_iff.1 this
    linarith
  have fadm : Adm m f := ⟨fm, mass1⟩
  refine ⟨f, fadm, fun g hg => le_trans ?_ (low g hg)⟩
  obtain ⟨c, c0, hc⟩ := Q_upper m
  set W := (G_memLp m fm).toLp (G m f)
  have le : ∀ n : ℕ, J m f ≤ (I + 1 / ((n:ℝ) + 1)) + ‖U n - F‖ * ‖W‖ := by
    intro n
    have h0 : ∫ t, (u n t - f t) ∂μ m = 0 := by
      rw [integral_sub ((hu n).1.integrable one_le_two) (fm.integrable one_le_two), (hu n).2,
        mass1, sub_self]
    have e := expand m fm (dm n) h0
    have a : (fun t => f t + (u n t - f t)) = u n := by funext t; ring
    rw [a] at e
    have q : 0 ≤ Q m (fun t => u n t - f t) :=
      le_trans (mul_nonneg (half_pos m.hη).le (integral_nonneg fun t => sq_nonneg _))
        (Q_lower m (dm n))
    have inner_eq : inner ℝ (U n - F) W = ∫ t, (u n t - f t) * G m f t ∂μ m := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (U n) F, (hu n).1.coeFn_toLp, (G_memLp m fm).coeFn_toLp]
        with t x y z
      have z' : (W : ℝ → ℝ) t = G m f t := z
      rw [x, Pi.sub_apply, y, z']
      simp [mul_comm, hf]
    have cs := neg_le_of_abs_le (abs_real_inner_le_norm (U n - F) W)
    rw [inner_eq] at cs
    have := hJ n
    linarith
  have t1 : Tendsto (fun n : ℕ => (I + 1 / ((n:ℝ) + 1)) + ‖U n - F‖ * ‖W‖) atTop (𝓝 I) := by
    have := (tendsto_const_nhds (x := I)).add ((tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ) / ((n:ℝ) + 1)) atTop (𝓝 0)))
    have := this.add (nd.mul_const ‖W‖)
    simpa using this
  exact ge_of_tendsto' t1 le

/-- The gradient of an optimal strategy is constant. -/
theorem first_order {f : ℝ → ℝ} (hf : Adm m f) (opt : ∀ g, Adm m g → J m f ≤ J m g) :
    ∃ c, ∀ᵐ t ∂μ m, G m f t = c := by
  have crit : ∀ h, MemLp h 2 (μ m) → ∫ t, h t ∂μ m = 0 → ∫ t, h t * G m f t ∂μ m = 0 := by
    intro h hh h0
    obtain ⟨c, c0, hc⟩ := Q_upper m
    set D := ∫ t, h t * G m f t ∂μ m with hD
    set S := ∫ t, h t ^ 2 ∂μ m
    have S0 : 0 ≤ S := integral_nonneg fun t => sq_nonneg _
    have key : ∀ s : ℝ, 0 ≤ s * D + s ^ 2 * (c * S) := by
      intro s
      have sm : MemLp (fun t => s * h t) 2 (μ m) := hh.const_mul s
      have s0 : ∫ t, s * h t ∂μ m = 0 := by rw [integral_const_mul, h0, mul_zero]
      have adm : Adm m (fun t => f t + s * h t) := by
        refine ⟨hf.1.add sm, ?_⟩
        rw [integral_add (hf.1.integrable one_le_two) (sm.integrable one_le_two), hf.2, s0, add_zero]
      have e := expand m hf.1 sm s0
      have d : ∫ t, (s * h t) * G m f t ∂μ m = s * D := by
        rw [hD, ← integral_const_mul]; congr 1; funext t; ring
      have q : Q m (fun t => s * h t) ≤ c * (s ^ 2 * S) := by
        refine (hc _ sm).trans (le_of_eq ?_)
        congr 1
        rw [← integral_const_mul]; congr 1; funext t; ring
      have := opt _ adm
      rw [e, d] at this
      nlinarith [q]
    have cS : 0 ≤ c * S := mul_nonneg c0 S0
    by_contra hne
    have pos : 0 < c * S + 1 := by linarith
    have := key (-D / (c * S + 1))
    have e : -D / (c * S + 1) * D + (-D / (c * S + 1)) ^ 2 * (c * S)
        = -(D ^ 2) / (c * S + 1) ^ 2 := by field_simp; ring
    rw [e] at this
    have : -(D ^ 2) / (c * S + 1) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos
      · have := pow_two_pos_of_ne_zero hne; linarith
      · positivity
    linarith
  have Gm := G_memLp m hf.1
  have G1 := Gm.integrable one_le_two
  set c := (∫ t, G m f t ∂μ m) / m.T with hc
  set h : ℝ → ℝ := fun t => G m f t - c
  have hm : MemLp h 2 (μ m) := Gm.sub (memLp_const _)
  have mass : (μ m).real univ = m.T := by
    simp [μ, Measure.real, ENNReal.toReal_ofReal m.hT.le]
  have h0 : ∫ t, h t ∂μ m = 0 := by
    rw [integral_sub G1 (integrable_const _), integral_const, mass, smul_eq_mul, hc,
      mul_div_cancel₀ _ m.hT.ne', sub_self]
  have z := crit h hm h0
  have sq0 : ∫ t, h t ^ 2 ∂μ m = 0 := by
    have i1 : Integrable (fun t => h t * G m f t) (μ m) := hG_int m hf.1 hm
    have i2 : Integrable (fun t => h t * c) (μ m) := (hm.integrable one_le_two).mul_const _
    have : (fun t => h t ^ 2) = fun t => h t * G m f t - h t * c := by
      funext t; simp only [h]; ring
    rw [this, integral_sub i1 i2, z, integral_mul_const, h0, zero_mul, sub_zero]
  have := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg (h t)) hm.integrable_sq).1 sq0
  refine ⟨c, this.mono fun t ht => ?_⟩
  have : h t = 0 := pow_eq_zero_iff two_ne_zero |>.1 ht
  exact sub_eq_zero.1 this

/-- Strong optimality: the optimal strategy is unique. -/
theorem strong_opt {f : ℝ → ℝ} (hf : Adm m f) (opt : ∀ g, Adm m g → J m f ≤ J m g)
    {g : ℝ → ℝ} (hg : Adm m g) :
    J m f + m.η / 2 * (∫ t, (g t - f t) ^ 2 ∂μ m) ≤ J m g := by
  obtain ⟨c, hc⟩ := first_order m hf opt
  have dm : MemLp (fun t => g t - f t) 2 (μ m) := hg.1.sub hf.1
  have h0 : ∫ t, (g t - f t) ∂μ m = 0 := by
    rw [integral_sub (hg.1.integrable one_le_two) (hf.1.integrable one_le_two), hg.2, hf.2, sub_self]
  have e := expand m hf.1 dm h0
  have a : (fun t => f t + (g t - f t)) = g := by funext t; ring
  have z : ∫ t, (g t - f t) * G m f t ∂μ m = 0 := by
    have : (fun t => (g t - f t) * G m f t) =ᵐ[μ m] fun t => (g t - f t) * c :=
      hc.mono fun t ht => by simp only [ht]
    rw [integral_congr_ae this, integral_mul_const, h0, zero_mul]
  rw [a, z, add_zero] at e
  rw [e]
  linarith [Q_lower m dm]

/-! ### The round trip -/

/-- `∫ₐᵀ (1 - exp(-∫₀ᵗ ρ))`, positive as soon as there is resilience after `a`. -/
def R (a : ℝ) : ℝ := ∫ t in a..m.T, (1 - exp (-P m t))

lemma const_shoot {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) {x φ : ℝ → ℝ}
    (hx : ∀ t ∈ Icc 0 a, HasDerivWithinAt x (-φ t) (Icc 0 a) t)
    (hφ : ∀ t ∈ Icc 0 a, HasDerivWithinAt φ (-(κ ^ 2 * x t)) (Icc 0 a) t)
    (x0 : x 0 = 1) (φa : 0 ≤ φ a) : x a * cosh (κ * a) ≤ 1 := by
  set W : ℝ → ℝ := fun t => -φ t * cosh (κ * (a - t)) + κ * x t * sinh (κ * (a - t))
  set V : ℝ → ℝ := fun t => x t * cosh (κ * (a - t)) - φ t * sinh (κ * (a - t)) / κ
  have arg : ∀ t, HasDerivAt (fun t => κ * (a - t)) (-κ) t := fun t => by
    simpa using ((hasDerivAt_id t).const_sub a).const_mul κ
  have dW : ∀ t ∈ Icc 0 a, HasDerivWithinAt W 0 (Icc 0 a) t := fun t ht => by
    have c := (arg t).cosh.hasDerivWithinAt (s := Icc 0 a)
    have s := (arg t).sinh.hasDerivWithinAt (s := Icc 0 a)
    have := ((hφ t ht).neg.mul c).add (((hx t ht).const_mul κ).mul s)
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  have dV : ∀ t ∈ Icc 0 a, HasDerivWithinAt V 0 (Icc 0 a) t := fun t ht => by
    have c := (arg t).cosh.hasDerivWithinAt (s := Icc 0 a)
    have s := (arg t).sinh.hasDerivWithinAt (s := Icc 0 a)
    have := ((hx t ht).mul c).sub (((hφ t ht).mul s).div_const κ)
    refine this.congr_deriv ?_
    field_simp
    ring
  have const : ∀ F : ℝ → ℝ, (∀ t ∈ Icc 0 a, HasDerivWithinAt F 0 (Icc 0 a) t) → F a = F 0 := by
    intro F dF
    refine constant_of_has_deriv_right_zero (fun t ht => (dF t ht).continuousWithinAt)
      (fun t ht => ?_) a ⟨ha.le, le_rfl⟩
    exact (dF t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have w := const W dW
  have v := const V dV
  simp only [W, V, sub_self, mul_zero, cosh_zero, sinh_zero, mul_one, add_zero, zero_div,
    sub_zero, x0, one_mul] at w v
  have C0 := cosh_pos (κ * a)
  have S0 : 0 ≤ sinh (κ * a) := by
    rw [← sinh_zero]; exact sinh_le_sinh.2 (mul_pos hκ ha).le
  have p0 : κ * sinh (κ * a) ≤ φ 0 * cosh (κ * a) := by linarith
  have e : x a * cosh (κ * a)
      = cosh (κ * a) ^ 2 - (φ 0 * cosh (κ * a)) * sinh (κ * a) / κ := by rw [v]; ring
  have : κ * sinh (κ * a) * sinh (κ * a) / κ ≤ (φ 0 * cosh (κ * a)) * sinh (κ * a) / κ := by
    gcongr
  have s2 : κ * sinh (κ * a) * sinh (κ * a) / κ = sinh (κ * a) ^ 2 := by field_simp
  have := cosh_sq_sub_sinh_sq (κ * a)
  linarith

/-- **Main theorem.** If there is no resilience and a constant risk penalty `L` on `(0,a]`,
and the penalty is at most `M` afterwards, then no optimal strategy is nonnegative
as soon as the inequality `big` holds. -/
theorem round_trip {a L M : ℝ} (ha : 0 < a) (haT : a < m.T) (hL : 0 < L) (hM : 0 ≤ M)
    (hρ : ∀ t ∈ Ioc 0 a, m.ρ t = 0) (hlam : ∀ t ∈ Ioc 0 a, m.lam t = L)
    (hlam' : ∀ t ∈ Ioc a m.T, m.lam t ≤ M)
    (big : m.η + m.γ * (R m a + (m.T - a)) + M * (m.T - a) ^ 2 / 2
      < m.γ * R m a * cosh (Real.sqrt (L / m.η) * a))
    {f : ℝ → ℝ} (hf : Adm m f) (opt : ∀ g, Adm m g → J m f ≤ J m g) :
    ¬ (∀ᵐ t ∂μ m, 0 ≤ f t) := by
  intro pos
  have hη := m.hη
  have hγ := m.hγ
  have f1 := hf.1.integrable one_le_two
  have aI : a ∈ Icc (0:ℝ) m.T := ⟨ha.le, haT.le⟩
  obtain ⟨c, hc⟩ := first_order m hf opt
  -- the position is nonincreasing and ends at zero
  have XT : X f m.T = 0 := by rw [X_eq, int_μ, hf.2, sub_self]
  have Xdiff : ∀ s ∈ Icc (0:ℝ) m.T, ∀ t ∈ Icc (0:ℝ) m.T,
      X f s - X f t = ∫ u in s..t, f u := by
    intro s hs t ht
    have := intervalIntegral.integral_add_adjacent_intervals (ii m 0 s (zero_mem m) hs f1)
      (ii m s t hs ht f1)
    rw [X_eq, X_eq]; linarith
  have Xanti : ∀ s ∈ Icc (0:ℝ) m.T, ∀ t ∈ Icc (0:ℝ) m.T, s ≤ t → X f t ≤ X f s := by
    intro s hs t ht h
    have h1 : 0 ≤ ∫ u in s..t, f u := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict h ?_
      have : ∀ᵐ u ∂volume.restrict (Ioc 0 m.T), u ∈ Ioc s t → 0 ≤ f u :=
        pos.mono fun u hu _ => hu
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs.1 ht.2) pos
    have := Xdiff s hs t ht
    linarith
  have Xnn : ∀ t ∈ Icc (0:ℝ) m.T, 0 ≤ X f t := fun t ht => by
    have := Xanti t ht m.T (T_mem m) ht.2; linarith
  -- resilience vanishes up to time `a`
  have P0 : ∀ t ∈ Icc (0:ℝ) a, P m t = 0 := by
    intro t ht
    unfold P
    rw [intervalIntegral.integral_of_le ht.1,
      setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℝ))
        (fun u hu => hρ u ⟨hu.1, hu.2.trans ht.2⟩)]
    simp
  set Z0 := ∫ s, exp (-P m s) * f s ∂μ m with hZ0
  have Zearly : ∀ t ∈ Ioc (0:ℝ) a, Z m f t = Z0 := by
    intro t ht
    refine integral_congr_ae ?_
    filter_upwards [ae_mem m] with s hs
    simp only [K, P0 t (Ioc_subset_Icc_self ht), zero_sub, abs_neg,
      abs_of_nonneg (P_nonneg m hs.1.le)]
  set φ : ℝ → ℝ := fun t => (c - m.γ * Z0 - Λint m f t) / m.η with hφ
  have sub1 : Ioc 0 a ⊆ Ioc 0 m.T := Ioc_subset_Ioc_right haT.le
  have feq : ∀ᵐ t ∂volume.restrict (Ioc 0 a), f t = φ t := by
    have h1 := ae_restrict_of_ae_restrict_of_subset sub1 hc
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with t ht hta
    rw [G, Zearly t hta] at ht
    simp only [hφ]
    rw [eq_div_iff hη.ne']; linarith
  have subI : Icc (0:ℝ) a ⊆ Icc 0 m.T := Icc_subset_Icc_right haT.le
  have φcont : ContinuousOn φ (Icc 0 a) :=
    (continuousOn_const.sub ((Λ_cont m f1).mono subI)).div_const _
  have Xcont : ContinuousOn (X f) (Icc 0 m.T) := continuousOn_const.sub (prim_cont m f1)
  -- `X' = -φ` on `[0,a]`
  have Xrep : ∀ t ∈ Icc (0:ℝ) a, X f t = 1 - ∫ u in (0:ℝ)..t, φ u := by
    intro t ht
    rw [X_eq]
    congr 1
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le ht.1]
    exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) feq
  have prim_deriv : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc 0 a) → ∀ t ∈ Icc (0:ℝ) a,
      HasDerivWithinAt (fun t => ∫ u in (0:ℝ)..t, g u) (g t) (Icc 0 a) t := by
    intro g hg t ht
    have : Fact (t ∈ Icc (0:ℝ) a) := ⟨ht⟩
    refine intervalIntegral.integral_hasDerivWithinAt_right ?_
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)
    exact (hg.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have dX : ∀ t ∈ Icc (0:ℝ) a, HasDerivWithinAt (X f) (-φ t) (Icc 0 a) t := fun t ht =>
    ((prim_deriv φ φcont t ht).const_sub 1).congr Xrep (Xrep t ht)
  -- `φ' = -(L/η) X`
  have Λrep : ∀ t ∈ Icc (0:ℝ) a, Λint m f t = ∫ u in (0:ℝ)..t, L * X f u := by
    intro t ht
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le ht.1] at hu
    rw [hlam u ⟨hu.1, hu.2.trans ht.2⟩]
  set κ := Real.sqrt (L / m.η) with hκ
  have κ0 : 0 < κ := Real.sqrt_pos.2 (div_pos hL hη)
  have κ2 : κ ^ 2 = L / m.η := Real.sq_sqrt (div_pos hL hη).le
  have dφ : ∀ t ∈ Icc (0:ℝ) a, HasDerivWithinAt φ (-(κ ^ 2 * X f t)) (Icc 0 a) t := by
    intro t ht
    have d := prim_deriv (fun u => L * X f u) ((Xcont.mono subI).const_smul L) t ht
    have := ((d.congr Λrep (Λrep t ht)).const_sub (c - m.γ * Z0)).div_const m.η
    refine this.congr_deriv ?_
    rw [κ2]; ring
  have φnn : ∀ t ∈ Icc (0:ℝ) a, 0 ≤ φ t := by
    have h1 : ∀ᵐ t ∂volume.restrict (Icc 0 a), min (φ t) 0 = 0 := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [feq, ae_restrict_of_ae_restrict_of_subset sub1 pos] with t h1 h2
      rw [← h1]; exact min_eq_right h2
    have := Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt ha) h1
      (φcont.inf continuousOn_const) continuousOn_const
    intro t ht
    have := this ht
    simp only at this
    exact this ▸ min_le_left _ _
  have X0 : X f 0 = 1 := by rw [X_eq]; simp
  have shoot := const_shoot ha κ0 dX dφ X0 (φnn a ⟨ha.le, le_rfl⟩)
  set ε := X f a with hε
  have ε0 : 0 ≤ ε := Xnn a aI
  have ε1 : ε ≤ 1 := by
    have := Xanti 0 (zero_mem m) a aI ha.le
    rwa [X0] at this
  -- mass bounds
  have ind : ∀ s, (Iic a).indicator f s = if s ≤ a then f s else 0 := fun s => by
    by_cases h : s ≤ a <;> simp [h]
  have early : ∫ s, (Iic a).indicator f s ∂μ m = 1 - ε := by
    rw [← prim_eq m aI, hε, X_eq]; ring
  have Z0low : 1 - ε ≤ Z0 := by
    rw [← early, hZ0]
    refine integral_mono_ae (f1.indicator measurableSet_Iic)
      (bdd_int f1 (((P_cont m).neg.rexp).aestronglyMeasurable) 1 ?_) ?_
    · filter_upwards [ae_mem m] with s hs
      rw [abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
      exact P_nonneg m hs.1.le
    · filter_upwards [pos, ae_mem m] with s h0 hs
      rw [ind]
      split_ifs with h
      · rw [P0 s ⟨hs.1.le, h⟩]; simp
      · exact mul_nonneg (exp_pos _).le h0
  have Zlate : ∀ t ∈ Ioc a m.T, Z m f t ≤ exp (-P m t) * (1 - ε) + ε := by
    intro t ht
    have i1 : Integrable (fun s => exp (-P m t) * (Iic a).indicator f s) (μ m) :=
      (f1.indicator measurableSet_Iic).const_mul _
    have i2 : Integrable (fun s => f s - (Iic a).indicator f s) (μ m) :=
      f1.sub (f1.indicator measurableSet_Iic)
    have : Z m f t ≤ ∫ s, (exp (-P m t) * (Iic a).indicator f s
        + (f s - (Iic a).indicator f s)) ∂μ m := by
      refine integral_mono_ae (Kf_int m f1 t) (i1.add i2) ?_
      filter_upwards [pos, ae_mem m] with s h0 hs
      rw [ind]
      split_ifs with h
      · have : K m t s = exp (-P m t) := by
          rw [K, P0 s ⟨hs.1.le, h⟩, sub_zero,
            abs_of_nonneg (P_nonneg m (ha.le.trans ht.1.le))]
        simp [this]
      · have := (le_abs_self _).trans (K_le m t s)
        simpa using mul_le_of_le_one_left h0 this
    rw [integral_add i1 i2, integral_const_mul, integral_sub f1 (f1.indicator measurableSet_Iic),
      early, hf.2] at this
    linarith
  -- the gradient at time `a`, seen from the left
  have atA : m.η * φ a + m.γ * Z0 + Λint m f a = c := by
    simp only [hφ]; field_simp; ring
  have late : ∀ᵐ t ∂volume.restrict (Ioc a m.T),
      m.γ * ((1 - ε) * (1 - exp (-P m t)) - ε) - M * ε * (t - a) ≤ m.η * f t := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left ha.le) hc
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with t ht hta
    have tI : t ∈ Icc (0:ℝ) m.T := ⟨ha.le.trans hta.1.le, hta.2⟩
    have gx := lamX1_int m f1
    have split : Λint m f t = Λint m f a + ∫ u in a..t, m.lam u * X f u := by
      have := intervalIntegral.integral_add_adjacent_intervals
        (ii m 0 a (zero_mem m) aI gx) (ii m a t aI tI gx)
      exact this.symm
    have bnd : ∫ u in a..t, m.lam u * X f u ≤ M * ε * (t - a) := by
      have : ∫ u in a..t, m.lam u * X f u ≤ ∫ _ in a..t, M * ε := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hta.1.le (ii m a t aI tI gx)
          intervalIntegrable_const fun u hu => ?_
        have uI : u ∈ Icc (0:ℝ) m.T := ⟨ha.le.trans hu.1.le, hu.2.le.trans hta.2⟩
        exact mul_le_mul (hlam' u ⟨hu.1, uI.2⟩) (Xanti a aI u uI hu.1.le) (Xnn u uI) hM
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    have z := Zlate t hta
    rw [G, split] at ht
    have p := φnn a ⟨ha.le, le_rfl⟩
    have h2 : m.γ * ((1 - ε) * (1 - exp (-P m t)) - ε) ≤ m.γ * (Z0 - Z m f t) := by
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      nlinarith [z, Z0low]
    have := mul_nonneg hη.le p
    linarith
  -- integrate over `(a,T)`
  have expP : Continuous fun t => 1 - exp (-P m t) := continuous_const.sub (P_cont m).neg.rexp
  have c1 : Continuous fun t => m.γ * ((1 - ε) * (1 - exp (-P m t)) - ε) :=
    continuous_const.mul ((continuous_const.mul expP).sub continuous_const)
  have c2 : Continuous fun t => M * ε * (t - a) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have integ : ∫ t in a..m.T, (m.γ * ((1 - ε) * (1 - exp (-P m t)) - ε) - M * ε * (t - a))
      ≤ ∫ t in a..m.T, m.η * f t := by
    refine intervalIntegral.integral_mono_ae_restrict haT.le
      ((c1.sub c2).intervalIntegrable _ _)
      ((ii m a m.T aI (T_mem m) f1).const_mul _) ?_
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact late
  have lhs : ∫ t in a..m.T, (m.γ * ((1 - ε) * (1 - exp (-P m t)) - ε) - M * ε * (t - a))
      = m.γ * ((1 - ε) * R m a - ε * (m.T - a)) - M * ε * ((m.T - a) ^ 2 / 2) := by
    have c3 : Continuous fun t => (1 - ε) * (1 - exp (-P m t)) := continuous_const.mul expP
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (c3.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x), integral_id, R]
    simp only [sub_self, smul_eq_mul]; ring
  have rhs : ∫ t in a..m.T, m.η * f t = m.η * ε := by
    rw [intervalIntegral.integral_const_mul, ← Xdiff a aI m.T (T_mem m), XT, sub_zero]
  rw [lhs, rhs] at integ
  -- contradiction with `big`
  have R0 : 0 ≤ R m a := by
    refine intervalIntegral.integral_nonneg haT.le fun t ht => ?_
    have := P_nonneg m (ha.le.trans ht.1)
    have : exp (-P m t) ≤ 1 := exp_le_one_iff.2 (by linarith)
    linarith
  set N := m.η + m.γ * (R m a + (m.T - a)) + M * (m.T - a) ^ 2 / 2 with hN
  have key : m.γ * R m a ≤ ε * N := by rw [hN]; nlinarith [integ]
  have N0 : 0 ≤ N := by
    have : 0 ≤ m.T - a := by linarith
    have := hγ.le
    have := hη.le
    positivity
  have C0 := cosh_pos (κ * a)
  have h3 : m.γ * R m a * cosh (κ * a) ≤ N := by
    calc m.γ * R m a * cosh (κ * a) ≤ ε * N * cosh (κ * a) :=
          mul_le_mul_of_nonneg_right key C0.le
      _ = (ε * cosh (κ * a)) * N := by ring
      _ ≤ 1 * N := mul_le_mul_of_nonneg_right shoot N0
      _ = N := one_mul N
  exact absurd big (not_lt.2 h3)

/-- Conclusion in the form of the question: the optimal strategy exists, is unique, sells on
a set of positive measure and buys on a set of positive measure. -/
def HasRoundTrip : Prop :=
  ∃ f, Adm m f ∧ (∀ g, Adm m g → J m f + m.η / 2 * (∫ t, (g t - f t) ^ 2 ∂μ m) ≤ J m g) ∧
    0 < μ m {t | f t < 0} ∧ 0 < μ m {t | 0 < f t}

theorem hasRoundTrip_of {a L M : ℝ} (ha : 0 < a) (haT : a < m.T) (hL : 0 < L) (hM : 0 ≤ M)
    (hρ : ∀ t ∈ Ioc 0 a, m.ρ t = 0) (hlam : ∀ t ∈ Ioc 0 a, m.lam t = L)
    (hlam' : ∀ t ∈ Ioc a m.T, m.lam t ≤ M)
    (big : m.η + m.γ * (R m a + (m.T - a)) + M * (m.T - a) ^ 2 / 2
      < m.γ * R m a * cosh (Real.sqrt (L / m.η) * a)) : HasRoundTrip m := by
  obtain ⟨f, hf, opt⟩ := exists_opt m
  refine ⟨f, hf, fun g hg => strong_opt m hf opt hg, ?_, ?_⟩
  · have := round_trip m ha haT hL hM hρ hlam hlam' big hf opt
    rw [pos_iff_ne_zero]
    intro h0
    apply this
    rw [ae_iff]
    simpa only [not_le] using h0
  · rw [pos_iff_ne_zero]
    intro h0
    have : ∀ᵐ t ∂μ m, f t ≤ 0 := by
      rw [ae_iff]; simpa only [not_le] using h0
    have := integral_nonpos_of_ae this
    rw [hf.2] at this
    linarith

/-- Resilience after `a` makes `R` positive. -/
lemma R_pos {a t0 : ℝ} (ha : 0 ≤ a) (h1 : a ≤ t0) (h2 : t0 < m.T) (hP : 0 < P m t0) :
    (m.T - t0) * (1 - exp (-P m t0)) ≤ R m a ∧ 0 < R m a := by
  have c : Continuous fun t => 1 - exp (-P m t) := continuous_const.sub (P_cont m).neg.rexp
  have nn : ∀ t, 0 ≤ t → 0 ≤ 1 - exp (-P m t) := fun t ht => by
    have : exp (-P m t) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (P_nonneg m ht))
    linarith
  have split := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ := volume) a t0) (c.intervalIntegrable t0 m.T)
  have first : 0 ≤ ∫ t in a..t0, (1 - exp (-P m t)) :=
    intervalIntegral.integral_nonneg h1 fun t ht => nn t (ha.trans ht.1)
  have second : ∫ _ in t0..m.T, (1 - exp (-P m t0)) ≤ ∫ t in t0..m.T, (1 - exp (-P m t)) := by
    refine intervalIntegral.integral_mono_on h2.le intervalIntegrable_const
      (c.intervalIntegrable _ _) fun t ht => ?_
    have := exp_le_exp.2 (neg_le_neg (P_mono m ht.1))
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at second
  have le : (m.T - t0) * (1 - exp (-P m t0)) ≤ R m a := by unfold R; linarith
  refine ⟨le, lt_of_lt_of_le (mul_pos (by linarith) ?_) le⟩
  have : exp (-P m t0) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hP)
  linarith

/-- **General condition.** For any resilience after `a` that is not identically zero and any
bounded penalty after `a`, every large enough constant penalty on `(0,a]` forces a round trip. -/
theorem large_penalty {T η γ a M t0 : ℝ} {ρ l : ℝ → ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (ha : 0 < a) (haT : a < T) (hρm : Measurable ρ) (hlm : Measurable l)
    (hρ0 : ∀ t, 0 ≤ ρ t) (hρM : ∀ t, ρ t ≤ M) (hl0 : ∀ t, 0 ≤ l t) (hlM : ∀ t, l t ≤ M)
    (hρa : ∀ t ∈ Ioc 0 a, ρ t = 0) (ht0 : a ≤ t0) (ht0T : t0 < T)
    (hres : 0 < ∫ s in (0:ℝ)..t0, ρ s) :
    ∃ L0 : ℝ, ∀ L, L0 ≤ L → ∀ m : Model, m.T = T → m.η = η → m.γ = γ → m.ρ = ρ →
      m.lam = (fun t => if t ≤ a then L else l t) → HasRoundTrip m := by
  have hM : 0 ≤ M := (hρ0 0).trans (hρM 0)
  set p := ∫ s in (0:ℝ)..t0, ρ s with hp
  set r := (T - t0) * (1 - exp (-p)) with hr
  have r0 : 0 < r := by
    have : exp (-p) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hres)
    exact mul_pos (by linarith) (by linarith)
  set N := η + γ * (T - a) + M * (T - a) ^ 2 / 2 with hN
  have N0 : 0 < N := by
    have : 0 ≤ T - a := by linarith
    have := hγ.le
    positivity
  -- it suffices that `cosh` exceeds this number
  set c := 1 + N / (γ * r) with hc
  refine ⟨max 1 (η * (4 * c / a ^ 2)), fun L hL m e1 e2 e3 e4 e5 => ?_⟩
  have L0 : 0 < L := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hL)
  have Pm : P m t0 = p := by unfold P; rw [e4]
  obtain ⟨le, Rp⟩ := R_pos m ha.le ht0 (e1 ▸ ht0T) (Pm ▸ hres)
  rw [Pm, e1] at le
  refine hasRoundTrip_of m ha (e1 ▸ haT) L0 hM (by rw [e4]; exact hρa)
    (fun t ht => by rw [e5]; simp [ht.2]) (fun t ht => by rw [e5]; simp [not_le.2 ht.1, hlM]) ?_
  have C1 : c < cosh (Real.sqrt (L / m.η) * a) := by
    have h1 : 4 * c / a ^ 2 ≤ L / η := by
      rw [le_div_iff₀ hη]
      have := (le_max_right _ _).trans hL
      linarith
    have c0 : 0 < c := by
      have : 0 ≤ N / (γ * r) := by positivity
      linarith
    have h2 : (Real.sqrt (L / m.η) * a) ^ 2 = L / η * a ^ 2 := by
      rw [mul_pow, e2, Real.sq_sqrt (div_pos L0 hη).le]
    have h3 : 4 * c ≤ (Real.sqrt (L / m.η) * a) ^ 2 := by
      rw [h2]
      rw [div_le_iff₀ (by positivity)] at h1
      exact h1
    have x0 : 0 ≤ Real.sqrt (L / m.η) * a := mul_nonneg (Real.sqrt_nonneg _) ha.le
    have h4 := Real.quadratic_le_exp_of_nonneg x0
    rw [cosh_eq]
    have h5 := exp_pos (-(Real.sqrt (L / m.η) * a))
    linarith
  rw [e1, e2, e3] at *
  have RN : γ * r * (N / (γ * r)) = N := by field_simp
  have h6 : γ * r ≤ γ * R m a := mul_le_mul_of_nonneg_left le hγ.le
  have h7 : N + γ * R m a ≤ γ * R m a * c := by
    have : N ≤ γ * R m a * (N / (γ * r)) := by
      calc N = γ * r * (N / (γ * r)) := RN.symm
        _ ≤ γ * R m a * (N / (γ * r)) := mul_le_mul_of_nonneg_right h6 (by positivity)
    rw [hc]; linarith
  have h8 := mul_lt_mul_of_pos_left C1 (mul_pos hγ Rp)
  rw [hN] at h7
  linarith

/-! ### An explicit parameter set -/

/-- `T = 1`, `η = 1/10`, `γ = 20`; penalty `10` then `0`; resilience `0` then `10`. -/
def example1 : Model where
  T := 1
  η := 1 / 10
  γ := 20
  ρ := fun t => if t ≤ 1 / 2 then 0 else 10
  lam := fun t => if t ≤ 1 / 2 then 10 else 0
  C := 10
  hT := by norm_num
  hη := by norm_num
  hγ := by norm_num
  ρ_meas := Measurable.ite measurableSet_Iic measurable_const measurable_const
  lam_meas := Measurable.ite measurableSet_Iic measurable_const measurable_const
  ρ_nonneg := fun t => by split_ifs <;> norm_num
  lam_nonneg := fun t => by split_ifs <;> norm_num
  ρ_le := fun t => by split_ifs <;> norm_num
  lam_le := fun t => by split_ifs <;> norm_num

theorem example1_round_trip : HasRoundTrip example1 := by
  have hP : 1 ≤ P example1 (3/5) := by
    have s := intervalIntegral.integral_add_adjacent_intervals
      (ρ_int example1 0 (1/2)) (ρ_int example1 (1/2) (3/5))
    have a : 0 ≤ ∫ u in (0:ℝ)..(1/2), example1.ρ u :=
      intervalIntegral.integral_nonneg (by norm_num) fun u _ => example1.ρ_nonneg u
    have b : ∫ u in (1/2:ℝ)..(3/5), example1.ρ u = 1 := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (10:ℝ)) (fun u hu => by
          simp only [example1]; rw [if_neg (not_le.2 hu.1)])]
      rw [setIntegral_const]
      norm_num [Measure.real]
    unfold P; linarith
  obtain ⟨le, Rp⟩ := R_pos example1 (a := 1/2) (t0 := 3/5) (by norm_num) (by norm_num)
    (by norm_num [example1]) (lt_of_lt_of_le one_pos hP)
  have R2 : 1/5 ≤ R example1 (1/2) := by
    have e : exp (-P example1 (3/5)) ≤ 1/2 := by
      have h1 : exp (-P example1 (3/5)) ≤ exp (-1) := exp_le_exp.2 (by linarith)
      have h2 : exp (-1) ≤ 1/2 := by
        rw [exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
      linarith
    have T1 : example1.T = 1 := rfl
    rw [T1] at le
    nlinarith
  refine hasRoundTrip_of example1 (a := 1/2) (L := 10) (M := 0) (by norm_num)
    (by norm_num [example1]) (by norm_num) le_rfl
    (fun t ht => by simp only [example1]; rw [if_pos ht.2])
    (fun t ht => by simp only [example1]; rw [if_pos ht.2])
    (fun t ht => by simp only [example1]; rw [if_neg (not_le.2 ht.1)]) ?_
  have k : Real.sqrt (10 / example1.η) = 10 := by
    have : (10:ℝ) / example1.η = 10 ^ 2 := by norm_num [example1]
    rw [this, Real.sqrt_sq (by norm_num)]
  have C : 9 ≤ cosh (Real.sqrt (10 / example1.η) * (1/2)) := by
    rw [k, cosh_eq]
    have h1 := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 10 * (1/2) by norm_num)
    have h2 := exp_pos (-(10 * (1/2) : ℝ))
    linarith
  have e1 : example1.T = 1 := rfl
  have e2 : example1.η = 1/10 := rfl
  have e3 : example1.γ = 20 := rfl
  rw [e1, e3]
  have prod : (1/5) * 8 ≤ R example1 (1/2) * (cosh (Real.sqrt (10 / example1.η) * (1/2)) - 1) :=
    mul_le_mul R2 (by linarith) (by norm_num) Rp.le
  rw [e2] at prod ⊢
  nlinarith

/-! ### The four-segment example found numerically -/

/-- `T = 1`, `η = 1/10`, `γ = 20`; `(end, lam, ρ)` = (.38,10,0), (.6,10,1), (.93,100,0), (1,1,50). -/
def example2 : Model where
  T := 1
  η := 1 / 10
  γ := 20
  ρ := fun t => if t ≤ 38/100 then 0 else if t ≤ 60/100 then 1 else if t ≤ 93/100 then 0 else 50
  lam := fun t => if t ≤ 60/100 then 10 else if t ≤ 93/100 then 100 else 1
  C := 100
  hT := by norm_num
  hη := by norm_num
  hγ := by norm_num
  ρ_meas := Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const))
  lam_meas := Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  ρ_nonneg := fun t => by split_ifs <;> norm_num
  lam_nonneg := fun t => by split_ifs <;> norm_num
  ρ_le := fun t => by split_ifs <;> norm_num
  lam_le := fun t => by split_ifs <;> norm_num

theorem example2_round_trip : HasRoundTrip example2 := by
  have hP : 22/100 ≤ P example2 (3/5) := by
    have s := intervalIntegral.integral_add_adjacent_intervals
      (ρ_int example2 0 (38/100)) (ρ_int example2 (38/100) (3/5))
    have a : 0 ≤ ∫ u in (0:ℝ)..(38/100), example2.ρ u :=
      intervalIntegral.integral_nonneg (by norm_num) fun u _ => example2.ρ_nonneg u
    have b : ∫ u in (38/100:ℝ)..(3/5), example2.ρ u = 22/100 := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1:ℝ)) (fun u hu => by
          have h1 : ¬ u ≤ 38/100 := not_le.2 hu.1
          have h2 : u ≤ 60/100 := hu.2.trans (by norm_num)
          simp only [example2, if_neg h1, if_pos h2])]
      rw [setIntegral_const]
      norm_num [Measure.real]
    unfold P; linarith
  have e1 : example2.T = 1 := rfl
  have e2 : example2.η = 1/10 := rfl
  have e3 : example2.γ = 20 := rfl
  obtain ⟨le, Rp⟩ := R_pos example2 (a := 38/100) (t0 := 3/5) (by norm_num) (by norm_num)
    (by rw [e1]; norm_num) (lt_of_lt_of_le (by norm_num) hP)
  have R2 : 78/1000 ≤ R example2 (38/100) := by
    have e : exp (-P example2 (3/5)) ≤ 804/1000 := by
      have h1 : exp (-P example2 (3/5)) ≤ exp (-(22/100)) := exp_le_exp.2 (by linarith)
      have h2 : exp (-(22/100 : ℝ)) ≤ 804/1000 := by
        rw [exp_neg]
        have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 22/100 by norm_num)
        exact (inv_anti₀ (by norm_num) this).trans (by norm_num)
      linarith
    rw [e1] at le
    nlinarith
  refine hasRoundTrip_of example2 (a := 38/100) (L := 10) (M := 100) (by norm_num)
    (by rw [e1]; norm_num) (by norm_num) (by norm_num)
    (fun t ht => by simp only [example2, if_pos ht.2])
    (fun t ht => by
      have : t ≤ 60/100 := ht.2.trans (by norm_num)
      simp only [example2, if_pos this])
    (fun t _ => by simp only [example2]; split_ifs <;> norm_num) ?_
  have k : Real.sqrt (10 / example2.η) = 10 := by
    have : (10:ℝ) / example2.η = 10 ^ 2 := by rw [e2]; norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have C : 22 ≤ cosh (Real.sqrt (10 / example2.η) * (38/100)) := by
    rw [k, cosh_eq]
    have h3 : (20:ℝ) ≤ exp 3 := by
      have : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      have := Real.exp_one_gt_d9
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) this.le 3)
    have h8 : (22/10:ℝ) ≤ exp (8/10) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h38 : (44:ℝ) ≤ exp (10 * (38/100)) := by
      rw [show (10:ℝ) * (38/100) = 3 + 8/10 by norm_num, exp_add]
      exact le_trans (by norm_num) (mul_le_mul h3 h8 (by norm_num) (exp_pos _).le)
    have := exp_pos (-(10 * (38/100) : ℝ))
    linarith
  have prod : (78/1000) * 21 ≤ R example2 (38/100) *
      (cosh (Real.sqrt (10 / example2.η) * (38/100)) - 1) :=
    mul_le_mul R2 (by linarith) (by norm_num) Rp.le
  rw [e1, e3]
  rw [e2] at prod ⊢
  nlinarith

/-- Random strategies do not help: any strategy, on any probability space, whose expected cost
does not exceed the optimum equals the deterministic optimiser almost surely. -/
theorem random_controls {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {f : ℝ → ℝ} (hf : Adm m f) (opt : ∀ g, Adm m g → J m f ≤ J m g)
    (ξ : Ω → ℝ → ℝ) (hξ : ∀ᵐ ω ∂ℙ, Adm m (ξ ω))
    (hJ : Integrable (fun ω => J m (ξ ω)) ℙ) (le : ∫ ω, J m (ξ ω) ∂ℙ ≤ J m f) :
    ∀ᵐ ω ∂ℙ, ξ ω =ᵐ[μ m] f := by
  have hi : Integrable (fun ω => J m (ξ ω) - J m f) ℙ := hJ.sub (integrable_const _)
  have nn : 0 ≤ᵐ[ℙ] fun ω => J m (ξ ω) - J m f :=
    hξ.mono fun ω h => sub_nonneg.2 (opt _ h)
  have z : ∫ ω, (J m (ξ ω) - J m f) ∂ℙ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae nn)
    rw [integral_sub hJ (integrable_const _), integral_const]
    simpa using le
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nn hi).1 z, hξ] with ω h0 ha
  have s := strong_opt m hf opt ha
  have d : MemLp (fun t => ξ ω t - f t) 2 (μ m) := ha.1.sub hf.1
  have i0 : ∫ t, (ξ ω t - f t) ^ 2 ∂μ m = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun t => sq_nonneg _)
    have h0' : J m (ξ ω) - J m f = 0 := h0
    have : m.η / 2 * ∫ t, (ξ ω t - f t) ^ 2 ∂μ m ≤ m.η / 2 * 0 := by linarith
    exact le_of_mul_le_mul_left this (half_pos m.hη)
  have := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) d.integrable_sq).1 i0
  exact this.mono fun t ht => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ht)


/-! ### Stability: the round trip survives smoothing of the coefficients -/

/-- If coefficients converge a.e. and boundedly, a round trip of the limit model is a round trip
of all late enough approximating models. -/
theorem hasRoundTrip_stable (mn : ℕ → Model) (C0 : ℝ)
    (eT : ∀ n, (mn n).T = m.T) (eη : ∀ n, (mn n).η = m.η) (eγ : ∀ n, (mn n).γ = m.γ)
    (bρ : ∀ n t, (mn n).ρ t ≤ C0) (bl : ∀ n t, (mn n).lam t ≤ C0)
    (cρ : ∀ᵐ t ∂μ m, Tendsto (fun n => (mn n).ρ t) atTop (𝓝 (m.ρ t)))
    (cl : ∀ᵐ t ∂μ m, Tendsto (fun n => (mn n).lam t) atTop (𝓝 (m.lam t)))
    (h : HasRoundTrip m) : ∀ᶠ n in atTop, HasRoundTrip (mn n) := by
  obtain ⟨f, hf, sopt, neg, posv⟩ := h
  have hη := m.hη
  have hγ := m.hγ
  have eμ : ∀ n, μ (mn n) = μ m := fun n => by unfold μ; rw [eT n]
  have eA : ∀ n g, Adm (mn n) g ↔ Adm m g := fun n g => by unfold Adm; rw [eμ n]
  -- L¹ distances of the coefficients tend to zero
  have conv : ∀ (a : ℕ → ℝ → ℝ) (b : ℝ → ℝ), (∀ n, Measurable (a n)) → Measurable b →
      (∀ n t, 0 ≤ a n t) → (∀ n t, a n t ≤ C0) → (∀ t, 0 ≤ b t) → (∀ t, b t ≤ m.C) →
      (∀ᵐ t ∂μ m, Tendsto (fun n => a n t) atTop (𝓝 (b t))) →
      Tendsto (fun n => ∫ t, |a n t - b t| ∂μ m) atTop (𝓝 0) := by
    intro a b am bm a0 aC b0 bC c
    have := tendsto_integral_of_dominated_convergence (μ := μ m) (F := fun n t => |a n t - b t|)
      (f := fun _ => (0:ℝ)) (fun _ => C0 + m.C)
      (fun n => ((am n).sub bm).norm.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        have := a0 n t; have := aC n t; have := b0 t; have := bC t
        constructor <;> linarith)
      (c.mono fun t ht => by simpa using (ht.sub_const (b t)).abs)
    simpa using this
  set δ : ℕ → ℝ := fun n => ∫ t, |(mn n).ρ t - m.ρ t| ∂μ m with hδ
  set ε : ℕ → ℝ := fun n => ∫ t, |(mn n).lam t - m.lam t| ∂μ m with hε
  have δ0 : Tendsto δ atTop (𝓝 0) := conv (fun n => (mn n).ρ) m.ρ (fun n => (mn n).ρ_meas)
    m.ρ_meas (fun n => (mn n).ρ_nonneg) bρ m.ρ_nonneg m.ρ_le cρ
  have ε0 : Tendsto ε atTop (𝓝 0) := conv (fun n => (mn n).lam) m.lam (fun n => (mn n).lam_meas)
    m.lam_meas (fun n => (mn n).lam_nonneg) bl m.lam_nonneg m.lam_le cl
  have bint : ∀ (a : ℝ → ℝ) (c : ℝ), Measurable a → (∀ t, 0 ≤ a t) → (∀ t, a t ≤ c) →
      Integrable a (μ m) := fun a c am a0 ac =>
    (integrable_const c).mono' am.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (a0 t)]; exact ac t)
  -- uniform distance of the kernels
  have ρi : ∀ n, Integrable (fun t => |(mn n).ρ t - m.ρ t|) (μ m) := fun n =>
    ((bint _ C0 (mn n).ρ_meas (mn n).ρ_nonneg (bρ n)).sub
      (bint _ m.C m.ρ_meas m.ρ_nonneg m.ρ_le)).abs
  have Pd : ∀ n, ∀ t ∈ Ioc 0 m.T, |P (mn n) t - P m t| ≤ δ n := by
    intro n t ht
    unfold P
    rw [← intervalIntegral.integral_sub (ρ_int (mn n) 0 t) (ρ_int m 0 t),
      intervalIntegral.integral_of_le ht.1.le, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_set (ρi n) (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
  have Kd : ∀ n, ∀ t ∈ Ioc 0 m.T, ∀ s ∈ Ioc 0 m.T, |K (mn n) t s - K m t s| ≤ 2 * δ n := by
    intro n t ht s hs
    have lip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |exp (-x) - exp (-y)| ≤ |x - y| := by
      intro x y hx hy
      have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → |exp (-x) - exp (-y)| ≤ |x - y| := by
        intro x y hx h
        have e1 : exp (-y) ≤ exp (-x) := exp_le_exp.2 (by linarith)
        have e2 : exp (-y) = exp (-x) * exp (-(y - x)) := by rw [← exp_add]; ring_nf
        have e3 := add_one_le_exp (-(y - x))
        have e4 : exp (-x) ≤ 1 := by rw [exp_le_one_iff]; linarith
        have e5 := exp_pos (-x)
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), e2]
        nlinarith
      rcases le_total x y with h | h
      · exact key x y hx h
      · rw [abs_sub_comm, abs_sub_comm x]; exact key y x hy h
    refine (lip _ _ (abs_nonneg _) (abs_nonneg _)).trans ?_
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have a := abs_le.1 (Pd n t ht)
    have b := abs_le.1 (Pd n s hs)
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  -- a priori size of a strategy
  set N : (ℝ → ℝ) → ℝ := fun g => ∫ t, |g t| ∂μ m with hN
  set E : ℕ → ℝ → ℝ := fun n x => m.γ * δ n * x ^ 2 + ε n / 2 * (1 + x) ^ 2 with hE
  have diff : ∀ n g, MemLp g 2 (μ m) → |J (mn n) g - J m g| ≤ E n (N g) := by
    intro n g hg
    have hg' : MemLp g 2 (μ (mn n)) := by rw [eμ n]; exact hg
    have g1 := hg.integrable one_le_two
    have g1' : Integrable g (μ (mn n)) := hg'.integrable one_le_two
    have N0 : 0 ≤ N g := integral_nonneg fun _ => abs_nonneg _
    have d0 : 0 ≤ δ n := integral_nonneg fun _ => abs_nonneg _
    have bB : |B (mn n) g g - B m g g| ≤ 2 * δ n * N g ^ 2 := by
      rw [B_prod (mn n) g1' g1', B_prod m g1 g1, eμ n]
      have i1 : Integrable (fun z : ℝ × ℝ => K (mn n) z.1 z.2 * (g z.1 * g z.2))
          ((μ m).prod (μ m)) := by
        have := prodK_int (mn n) g1' g1'
        rwa [eμ n] at this
      have i2 := prodK_int m g1 g1
      rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
      have i3 : Integrable (fun z : ℝ × ℝ => 2 * δ n * (|g z.1| * |g z.2|))
          ((μ m).prod (μ m)) := (Integrable.mul_prod g1.abs g1.abs).const_mul _
      refine (norm_integral_le_of_norm_le i3 ?_).trans_eq ?_
      · have hsq : ∀ᵐ z ∂(μ m).prod (μ m), z.1 ∈ Ioc 0 m.T ∧ z.2 ∈ Ioc 0 m.T := by
          have hD : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Ioc 0 m.T ∧ z.2 ∈ Ioc 0 m.T} :=
            (measurableSet_Ioc.preimage measurable_fst).inter
              (measurableSet_Ioc.preimage measurable_snd)
          rw [Measure.ae_prod_iff_ae_ae hD]
          exact (ae_mem m).mono fun x hx => (ae_mem m).mono fun y hy => ⟨hx, hy⟩
        refine hsq.mono fun z hz => ?_
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (Kd n _ hz.1 _ hz.2) (by positivity)
      · rw [integral_const_mul, integral_prod_mul (fun t => |g t|) (fun t => |g t|), sq]
    have Xb : ∀ t ∈ Ioc 0 m.T, |X g t| ≤ 1 + N g := by
      intro t ht
      have := prim_bound m g1 ⟨ht.1.le, ht.2⟩
      unfold X
      refine (abs_sub _ _).trans ?_
      rw [abs_one]; exact add_le_add le_rfl this
    have iX : ∀ M : Model, μ M = μ m → Integrable (fun t => M.lam t * X g t ^ 2) (μ m) := by
      intro M e
      have g1M : Integrable g (μ M) := by rw [e]; exact g1
      have := lamXX_int M g1M
      rw [e] at this
      exact this.congr (Eventually.of_forall fun t => by simp only [X])
    have li : Integrable (fun t => |(mn n).lam t - m.lam t|) (μ m) :=
      ((bint _ C0 (mn n).lam_meas (mn n).lam_nonneg (bl n)).sub
        (bint _ m.C m.lam_meas m.lam_nonneg m.lam_le)).abs
    have bX : |(∫ t, (mn n).lam t * X g t ^ 2 ∂μ m) - ∫ t, m.lam t * X g t ^ 2 ∂μ m|
        ≤ ε n * (1 + N g) ^ 2 := by
      rw [← integral_sub (iX (mn n) (eμ n)) (iX m rfl), ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (li.mul_const ((1 + N g) ^ 2)) ?_).trans_eq ?_
      · refine (ae_mem m).mono fun t ht => ?_
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (Xb t ht) 2) (abs_nonneg _)
      · rw [integral_mul_const]
    have eB : J (mn n) g - J m g = m.γ / 2 * (B (mn n) g g - B m g g)
        + 1 / 2 * ((∫ t, (mn n).lam t * X g t ^ 2 ∂μ m) - ∫ t, m.lam t * X g t ^ 2 ∂μ m) := by
      rw [J_eq (mn n) hg', J_eq m hg, eμ n, eη n, eγ n]; ring
    rw [eB]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (half_pos hγ), abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have h1 := mul_le_mul_of_nonneg_left bB (half_pos hγ).le
    have h2 := mul_le_mul_of_nonneg_left bX (by norm_num : (0:ℝ) ≤ 1/2)
    simp only [hE]; linarith
  have E0 : ∀ x, Tendsto (fun n => E n x) atTop (𝓝 0) := by
    intro x
    have := ((δ0.const_mul m.γ).mul_const (x ^ 2)).add ((ε0.div_const 2).mul_const ((1 + x) ^ 2))
    simpa [hE] using this
  choose fn hfn optn using fun n => exists_opt (mn n)
  have hfm : ∀ n, Adm m (fn n) := fun n => (eA n _).1 (hfn n)
  -- uniform bounds on the approximating optimisers
  set W := 2 * (J m f + 1) / m.η with hW
  set M := (m.T + W) / 2 with hM
  have mass : (μ m).real univ = m.T := by
    simp [μ, Measure.real, ENNReal.toReal_ofReal m.hT.le]
  have key : ∀ᶠ n in atTop, ∫ t, (fn n t - f t) ^ 2 ∂μ m ≤ 2 / m.η * (E n (N f) + E n M) := by
    have small : ∀ᶠ n in atTop, E n (N f) < 1 := (E0 (N f)).eventually_lt_const one_pos
    filter_upwards [small] with n hn
    have o : J (mn n) (fn n) ≤ J (mn n) f := optn n f ((eA n f).2 hf)
    have d1 := abs_le.1 (diff n f hf.1)
    have d2 := abs_le.1 (diff n (fn n) (hfm n).1)
    have sq : m.η / 2 * (∫ t, fn n t ^ 2 ∂μ m) ≤ J (mn n) (fn n) := by
      have hq : MemLp (fn n) 2 (μ (mn n)) := (hfn n).1
      have h1 := mul_nonneg (half_pos (mn n).hγ).le (B_nonneg (mn n) (hq.integrable one_le_two))
      have h2 : 0 ≤ ∫ t, (mn n).lam t * X (fn n) t ^ 2 ∂μ (mn n) :=
        integral_nonneg fun t => mul_nonneg ((mn n).lam_nonneg t) (sq_nonneg _)
      rw [J_eq (mn n) hq, ← eμ n, ← eη n]
      linarith
    have W1 : ∫ t, fn n t ^ 2 ∂μ m ≤ W := by
      rw [hW, le_div_iff₀ hη]; linarith [d1.2]
    have NM : N (fn n) ≤ M := by
      have i := (hfm n).1.integrable_sq
      have : N (fn n) ≤ ∫ t, (1 + fn n t ^ 2) / 2 ∂μ m := by
        refine integral_mono ((hfm n).1.integrable one_le_two).abs
          (((integrable_const 1).add i).div_const 2) fun t => ?_
        have := sq_nonneg (|fn n t| - 1)
        have := sq_abs (fn n t)
        dsimp only; nlinarith
      rw [integral_div, integral_add (integrable_const 1) i, integral_const, mass, smul_eq_mul,
        mul_one] at this
      rw [hM]; linarith
    have mono : E n (N (fn n)) ≤ E n M := by
      have N0 : 0 ≤ N (fn n) := integral_nonneg fun _ => abs_nonneg _
      have d0 : 0 ≤ δ n := integral_nonneg fun _ => abs_nonneg _
      have e0 : 0 ≤ ε n := integral_nonneg fun _ => abs_nonneg _
      have := hγ.le
      simp only [hE]; gcongr
    have s := sopt (fn n) (hfm n)
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    linarith [d1.2, d2.1]
  have L2 : Tendsto (fun n => ∫ t, (fn n t - f t) ^ 2 ∂μ m) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) key ?_
    simpa using ((E0 (N f)).add (E0 M)).const_mul (2 / m.η)
  -- an L² limit that buys (sells) on a set of positive measure forces the approximants to
  have force : ∀ g : ℝ → ℝ, MemLp g 2 (μ m) → 0 < μ m {t | g t < 0} →
      ∀ gn : ℕ → ℝ → ℝ, (∀ n, MemLp (gn n) 2 (μ m)) →
      Tendsto (fun n => ∫ t, (gn n t - g t) ^ 2 ∂μ m) atTop (𝓝 0) →
      ∀ᶠ n in atTop, 0 < μ m {t | gn n t < 0} := by
    intro g hg gneg gn hgn c
    set q : ℝ → ℝ := fun t => min (g t) 0 ^ 2 with hq
    have qm : AEStronglyMeasurable q (μ m) := by
      have := (hg.aestronglyMeasurable.aemeasurable.min (aemeasurable_const (b := (0:ℝ)))).pow_const 2
      exact this.aestronglyMeasurable
    have qi : Integrable q (μ m) := by
      refine hg.integrable_sq.mono' qm (Eventually.of_forall fun t => ?_)
      simp only [hq]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rcases le_total (g t) 0 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]; nlinarith [sq_nonneg (g t)]
    have qpos : 0 < ∫ t, q t ∂μ m := by
      rw [integral_pos_iff_support_of_nonneg (fun t => sq_nonneg _) qi]
      refine gneg.trans_le (measure_mono fun t (ht : g t < 0) => ?_)
      simp only [Function.mem_support, hq, min_eq_left ht.le]
      exact pow_ne_zero 2 ht.ne
    filter_upwards [c.eventually_lt_const qpos] with n hn
    rw [pos_iff_ne_zero]
    intro h0
    have nn : ∀ᵐ t ∂μ m, 0 ≤ gn n t := by rw [ae_iff]; simpa only [not_le] using h0
    refine absurd hn (not_lt.2 (integral_mono_ae qi ((hgn n).sub hg).integrable_sq ?_))
    refine nn.mono fun t ht => ?_
    simp only [hq, Pi.sub_apply]
    rcases le_total (g t) 0 with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith [sq_nonneg (gn n t - g t)]
  have sell : 0 < μ m {t | -f t < 0} := by simpa only [neg_lt_zero] using posv
  have L2' : Tendsto (fun n => ∫ t, (-fn n t - -f t) ^ 2 ∂μ m) atTop (𝓝 0) := by
    refine L2.congr fun n => integral_congr_ae (Eventually.of_forall fun t => by simp only; ring)
  filter_upwards [force f hf.1 neg fn (fun n => (hfm n).1) L2,
    force (fun t => -f t) hf.1.neg sell (fun n t => -fn n t) (fun n => (hfm n).1.neg) L2'] with n h1 h2
  refine ⟨fn n, hfn n, fun g hg => strong_opt (mn n) (hfn n) (optn n) hg, ?_, ?_⟩
  · rwa [eμ n]
  · rw [eμ n]; simpa only [neg_lt_zero] using h2

/-- Smoothed version of `example1`: a `C^∞` step of width `1/(k+1)` and floor `1/(k+1)`. -/
def smooth1 (k : ℕ) : Model where
  T := 1
  η := 1 / 10
  γ := 20
  ρ := fun t => 10 * Real.smoothTransition ((t - 1 / 2) * (k + 1)) + 1 / ((k:ℝ) + 1)
  lam := fun t => 10 * (1 - Real.smoothTransition ((t - 1 / 2) * (k + 1))) + 1 / ((k:ℝ) + 1)
  C := 11
  hT := by norm_num
  hη := by norm_num
  hγ := by norm_num
  ρ_meas := by
    have := Real.smoothTransition.continuous
    exact Continuous.measurable (by fun_prop)
  lam_meas := by
    have := Real.smoothTransition.continuous
    exact Continuous.measurable (by fun_prop)
  ρ_nonneg := fun t => by
    have := Real.smoothTransition.nonneg ((t - 1 / 2) * (k + 1))
    have : (0:ℝ) ≤ 1 / ((k:ℝ) + 1) := by positivity
    linarith
  lam_nonneg := fun t => by
    have := Real.smoothTransition.le_one ((t - 1 / 2) * (k + 1))
    have : (0:ℝ) ≤ 1 / ((k:ℝ) + 1) := by positivity
    linarith
  ρ_le := fun t => by
    have := Real.smoothTransition.le_one ((t - 1 / 2) * (k + 1))
    have : 1 / ((k:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) k; linarith
    linarith
  lam_le := fun t => by
    have := Real.smoothTransition.nonneg ((t - 1 / 2) * (k + 1))
    have : 1 / ((k:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) k; linarith
    linarith

/-- **Smooth, strictly positive coefficients also give a round trip.** -/
theorem smooth_round_trip : ∃ m : Model, ContDiff ℝ (⊤ : ℕ∞) m.ρ ∧ ContDiff ℝ (⊤ : ℕ∞) m.lam ∧
    (∀ t, 0 < m.ρ t) ∧ (∀ t, 0 < m.lam t) ∧ HasRoundTrip m := by
  have inv : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have st : ∀ t : ℝ, Tendsto (fun k : ℕ => Real.smoothTransition ((t - 1 / 2) * (k + 1))) atTop
      (𝓝 (if t ≤ 1 / 2 then 0 else 1)) := by
    intro t
    refine tendsto_const_nhds.congr' ?_
    split_ifs with h
    · exact Eventually.of_forall fun k => (Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))).symm
    · have h' : 0 < t - 1 / 2 := by linarith [not_le.1 h]
      have : Tendsto (fun k : ℕ => (t - 1 / 2) * ((k:ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop h'
      exact (this.eventually_ge_atTop 1).mono fun k hk =>
        (Real.smoothTransition.one_of_one_le hk).symm
  have S := hasRoundTrip_stable example1 smooth1 11 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun k t => (smooth1 k).ρ_le t) (fun k t => (smooth1 k).lam_le t)
    (Eventually.of_forall fun t => by
      have := ((st t).const_mul 10).add inv
      have e : 10 * (if t ≤ 1 / 2 then (0:ℝ) else 1) + 0 = example1.ρ t := by
        simp only [example1]; split_ifs <;> norm_num
      rw [e] at this; exact this)
    (Eventually.of_forall fun t => by
      have := (((st t).const_sub 1).const_mul 10).add inv
      have e : 10 * (1 - if t ≤ 1 / 2 then (0:ℝ) else 1) + 0 = example1.lam t := by
        simp only [example1]; split_ifs <;> norm_num
      rw [e] at this; exact this)
    example1_round_trip
  obtain ⟨k, hk⟩ := S.exists
  have smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.smoothTransition ((t - 1 / 2) * (k + 1))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
  have q : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
  refine ⟨smooth1 k, (contDiff_const.mul smooth).add contDiff_const,
    (contDiff_const.mul (contDiff_const.sub smooth)).add contDiff_const, fun t => ?_, fun t => ?_, hk⟩
  · have := Real.smoothTransition.nonneg ((t - 1 / 2) * (k + 1))
    show 0 < 10 * Real.smoothTransition ((t - 1 / 2) * (k + 1)) + 1 / ((k:ℝ) + 1)
    linarith
  · have := Real.smoothTransition.le_one ((t - 1 / 2) * (k + 1))
    show 0 < 10 * (1 - Real.smoothTransition ((t - 1 / 2) * (k + 1))) + 1 / ((k:ℝ) + 1)
    linarith

end RoundTrip

end

#print axioms RoundTrip.example1_round_trip
#print axioms RoundTrip.example2_round_trip
#print axioms RoundTrip.large_penalty
#print axioms RoundTrip.hasRoundTrip_of
#print axioms RoundTrip.random_controls
#print axioms RoundTrip.hasRoundTrip_stable
#print axioms RoundTrip.smooth_round_trip
