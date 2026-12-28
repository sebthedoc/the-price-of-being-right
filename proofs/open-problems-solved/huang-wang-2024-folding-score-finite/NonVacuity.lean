import Mathlib

/-!
Huang and Wang, "Coherent risk measures and uniform integrability" (arXiv 2404.03783v3),
Remark A.6: finiteness of the folding score of a law-invariant coherent risk measure.
Kusuoka's representation and subadditivity of `ρ` enter as named hypotheses.
-/

open MeasureTheory Set
open scoped Interval

namespace FoldingScore

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Survival function. -/
noncomputable def S (Y : Ω → ℝ) (t : ℝ) : ℝ := μ.real {ω | t < Y ω}

/-- Choquet integral of `Y` with respect to `h ∘ μ`. -/
noncomputable def choquet (h : ℝ → ℝ) (Y : Ω → ℝ) : ℝ :=
  (∫ t in Ioi (0:ℝ), h (S μ Y t)) + ∫ t in Iic (0:ℝ), (h (S μ Y t) - 1)

/-- Concave distortion function. -/
structure Distortion (h : ℝ → ℝ) : Prop where
  zero : h 0 = 0
  one : h 1 = 1
  mono : MonotoneOn h (Icc 0 1)
  concave : ConcaveOn ℝ (Icc 0 1) h

/-- Bounded random variable with bound `B`. -/
structure Bdd (Y : Ω → ℝ) (B : ℝ) : Prop where
  meas : Measurable Y
  le : ∀ ω, |Y ω| ≤ B
  nonneg : 0 ≤ B

lemma S_mem (Y : Ω → ℝ) (t : ℝ) : S μ Y t ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

lemma S_anti (Y : Ω → ℝ) : Antitone (S μ Y) := fun _ _ hab =>
  measureReal_mono fun _ hω => lt_of_le_of_lt hab hω

lemma S_low {Y : Ω → ℝ} {t : ℝ} (h : ∀ ω, t < Y ω) : S μ Y t = 1 := by
  have : {ω | t < Y ω} = univ := eq_univ_of_forall h
  simp [S, this]

omit [IsProbabilityMeasure μ] in
lemma S_high {Y : Ω → ℝ} {t : ℝ} (h : ∀ ω, Y ω ≤ t) : S μ Y t = 0 := by
  have : {ω | t < Y ω} = ∅ := eq_empty_of_forall_notMem fun ω hω => not_lt.2 (h ω) hω
  simp [S, this]

variable {μ}

lemma intble {h : ℝ → ℝ} (hh : Distortion h) (Y : Ω → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t => h (S μ Y t)) volume a b :=
  Antitone.intervalIntegrable fun _ _ hab => hh.mono (S_mem μ Y _) (S_mem μ Y _) (S_anti μ Y hab)

lemma intbleS (Y : Ω → ℝ) (a b : ℝ) : IntervalIntegrable (S μ Y) volume a b :=
  (S_anti μ Y).intervalIntegrable

lemma Bdd.lower {Y : Ω → ℝ} {B : ℝ} (hY : Bdd Y B) (ω : Ω) : -B ≤ Y ω := (abs_le.1 (hY.le ω)).1
lemma Bdd.upper {Y : Ω → ℝ} {B : ℝ} (hY : Bdd Y B) (ω : Ω) : Y ω ≤ B := (abs_le.1 (hY.le ω)).2

lemma Bdd.integrable {Y : Ω → ℝ} {B : ℝ} (hY : Bdd Y B) : Integrable Y μ :=
  Integrable.of_bound hY.meas.aestronglyMeasurable B (ae_of_all _ fun ω => by simpa using hY.le ω)

lemma Bdd.neg {Y : Ω → ℝ} {B : ℝ} (hY : Bdd Y B) : Bdd (fun ω => -Y ω) B :=
  ⟨hY.meas.neg, fun ω => by simpa using hY.le ω, hY.nonneg⟩

lemma Bdd.abs {Y : Ω → ℝ} {B : ℝ} (hY : Bdd Y B) : Bdd (fun ω => |Y ω|) B :=
  ⟨hY.meas.abs, fun ω => by simpa using hY.le ω, hY.nonneg⟩

lemma Bdd.max {Y : Ω → ℝ} {B m : ℝ} (hY : Bdd Y B) (hm : |m| ≤ B) :
    Bdd (fun ω => max (Y ω) m) B :=
  ⟨hY.meas.max measurable_const, fun ω => abs_le.2
    ⟨le_trans (hY.lower ω) (le_max_left _ _), max_le (hY.upper ω) (abs_le.1 hm).2⟩, hY.nonneg⟩

lemma Bdd.min {Y : Ω → ℝ} {B m : ℝ} (hY : Bdd Y B) (hm : |m| ≤ B) :
    Bdd (fun ω => min (Y ω) m) B :=
  ⟨hY.meas.min measurable_const, fun ω => abs_le.2
    ⟨le_min (hY.lower ω) (abs_le.1 hm).1, le_trans (min_le_left _ _) (hY.upper ω)⟩, hY.nonneg⟩

/-- Reduction of the Choquet integral to a compact interval. -/
lemma choquet_eq {h : ℝ → ℝ} (hh : Distortion h) {Y : Ω → ℝ} {B : ℝ} (hY : Bdd Y B) :
    choquet μ h Y = (∫ t in (-B)..B, h (S μ Y t)) - B := by
  have hB := hY.nonneg
  have h1 : (∫ t in Ioi (0:ℝ), h (S μ Y t)) = ∫ t in (0:ℝ)..B, h (S μ Y t) := by
    rw [intervalIntegral.integral_of_le hB]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun t ht => ?_
    have hBt : B < t := by
      by_contra hc
      exact ht.2 ⟨ht.1, not_lt.1 hc⟩
    rw [S_high μ fun ω => le_trans (hY.upper ω) hBt.le, hh.zero]
  have h2 : (∫ t in Iic (0:ℝ), (h (S μ Y t) - 1)) = ∫ t in (-B)..0, (h (S μ Y t) - 1) := by
    rw [intervalIntegral.integral_of_le (neg_nonpos.2 hB), integral_Iic_eq_integral_Iio,
      ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iio
      Ico_subset_Iio_self fun t ht => ?_
    have htB : t < -B := by
      by_contra hc
      exact ht.2 ⟨not_lt.1 hc, ht.1⟩
    rw [S_low μ fun ω => lt_of_lt_of_le htB (hY.lower ω), hh.one, sub_self]
  rw [choquet, h1, h2, intervalIntegral.integral_sub (intble hh Y _ _) intervalIntegrable_const,
    ← intervalIntegral.integral_add_adjacent_intervals (intble hh Y (-B) 0) (intble hh Y 0 B)]
  simp
  ring

lemma distortion_id : Distortion id :=
  ⟨rfl, rfl, monotone_id.monotoneOn _, concaveOn_id (convex_Icc 0 1)⟩

/-- Layer cake: the expectation is the Choquet integral of the identity. -/
lemma expect_eq {Y : Ω → ℝ} {B : ℝ} (hY : Bdd Y B) :
    ∫ ω, Y ω ∂μ = (∫ t in (-B)..B, S μ Y t) - B := by
  have hZ : Integrable (fun ω => Y ω + B) μ := hY.integrable.add (integrable_const B)
  have h0 : 0 ≤ᵐ[μ] fun ω => Y ω + B :=
    ae_of_all _ fun ω => by have := hY.lower ω; simp only [Pi.zero_apply]; linarith
  have key := hZ.integral_eq_integral_meas_lt h0
  have e : ∀ t, μ.real {a | t < Y a + B} = S μ Y (t - B) := fun t => by
    unfold S; congr 1; ext a; simp [sub_lt_iff_lt_add]
  simp only [e] at key
  have h1 : (∫ t in Ioi (0:ℝ), S μ Y (t - B)) = ∫ t in (0:ℝ)..(2 * B), S μ Y (t - B) := by
    rw [intervalIntegral.integral_of_le (by linarith [hY.nonneg])]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun t ht => ?_
    have hBt : 2 * B < t := by
      by_contra hc
      exact ht.2 ⟨ht.1, not_lt.1 hc⟩
    exact S_high μ fun ω => by have := hY.upper ω; linarith
  rw [h1, intervalIntegral.integral_comp_sub_right (S μ Y) B,
    integral_add hY.integrable (integrable_const B)] at key
  rw [show (0:ℝ) - B = -B by ring, show 2 * B - B = B by ring] at key
  simp at key
  linarith

lemma Distortion.conc {h : ℝ → ℝ} (hh : Distortion h) (x y a b : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * h x + b * h y ≤ h (a * x + b * y) :=
  hh.concave.2 hx hy ha hb hab

lemma Distortion.le_self {h : ℝ → ℝ} (hh : Distortion h) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t ≤ h t := by
  have := hh.conc (0) (1) (1 - t) (t) (by simp) (by simp)
    (by linarith [ht.2]) ht.1 (by ring)
  simpa [hh.zero, hh.one] using this

lemma expect_le_choquet {h : ℝ → ℝ} (hh : Distortion h) {Y : Ω → ℝ} {B : ℝ} (hY : Bdd Y B) :
    ∫ ω, Y ω ∂μ ≤ choquet μ h Y := by
  rw [choquet_eq hh hY, expect_eq hY]
  have := intervalIntegral.integral_mono_on (by linarith [hY.nonneg] : -B ≤ B)
    (intbleS (μ := μ) Y _ _) (intble hh Y _ _) fun t _ => hh.le_self (S_mem μ Y t)
  linarith

/-- Comonotonic additivity for the pair `max Y 0`, `min Y 0`. -/
lemma choquet_split {h : ℝ → ℝ} (hh : Distortion h) {Y : Ω → ℝ} {B : ℝ} (hY : Bdd Y B) :
    choquet μ h (fun ω => max (Y ω) 0) + choquet μ h (fun ω => min (Y ω) 0) = choquet μ h Y := by
  have hB := hY.nonneg
  have h0 : |(0:ℝ)| ≤ B := by simpa using hB
  have hp := hY.max h0
  have hm := hY.min h0
  rw [choquet_eq hh hp, choquet_eq hh hm, choquet_eq hh hY,
    ← intervalIntegral.integral_add_adjacent_intervals (intble hh Y (-B) 0) (intble hh Y 0 B),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intble (μ := μ) hh (fun ω => max (Y ω) 0) (-B) 0) (intble hh _ 0 B),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intble (μ := μ) hh (fun ω => min (Y ω) 0) (-B) 0) (intble hh _ 0 B)]
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  have a1 : (∫ t in (-B)..0, h (S μ (fun ω => max (Y ω) 0) t)) = B := by
    have : (∫ t in (-B)..0, h (S μ (fun ω => max (Y ω) 0) t)) = ∫ t in (-B)..(0:ℝ), (1:ℝ) := by
      refine intervalIntegral.integral_congr_ae (hne.mono fun t ht0 ht => ?_)
      rw [uIoc_of_le (neg_nonpos.2 hB)] at ht
      have : t < 0 := lt_of_le_of_ne ht.2 ht0
      rw [S_low μ fun ω => lt_of_lt_of_le this (le_max_right _ _), hh.one]
    simpa using this
  have a2 : (∫ t in (0:ℝ)..B, h (S μ (fun ω => max (Y ω) 0) t)) = ∫ t in (0:ℝ)..B, h (S μ Y t) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [uIoc_of_le hB] at ht
    congr 1; unfold S; congr 1; ext ω
    simp [lt_max_iff, not_lt.2 ht.1.le]
  have a3 : (∫ t in (-B)..0, h (S μ (fun ω => min (Y ω) 0) t)) = ∫ t in (-B)..0, h (S μ Y t) := by
    refine intervalIntegral.integral_congr_ae (hne.mono fun t ht0 ht => ?_)
    rw [uIoc_of_le (neg_nonpos.2 hB)] at ht
    have : t < 0 := lt_of_le_of_ne ht.2 ht0
    congr 1; unfold S; congr 1; ext ω
    simp [lt_min_iff, this]
  have a4 : (∫ t in (0:ℝ)..B, h (S μ (fun ω => min (Y ω) 0) t)) = 0 := by
    have : (∫ t in (0:ℝ)..B, h (S μ (fun ω => min (Y ω) 0) t)) = ∫ t in (0:ℝ)..B, (0:ℝ) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
      rw [uIoc_of_le hB] at ht
      rw [S_high μ fun ω => le_trans (min_le_right _ _) ht.1.le, hh.zero]
    simpa using this
  rw [a1, a2, a3, a4]
  ring

/-- Deviation bound for a distortion with `h (1/2) > 1/2`. -/
lemma choquet_dev {h : ℝ → ℝ} (hh : Distortion h) {Y : Ω → ℝ} {B : ℝ} (hY : Bdd Y B)
    (hhalf : 1/2 ≤ h (1/2)) :
    (h (1/2) - 1/2) * ∫ ω, |Y ω - ∫ x, Y x ∂μ| ∂μ ≤ choquet μ h Y - ∫ ω, Y ω ∂μ := by
  have hB := hY.nonneg
  set c := 2 * h (1/2) - 1 with hc
  have hc0 : 0 ≤ c := by linarith
  -- concavity
  have conc : ∀ p ∈ Icc (0:ℝ) 1, c * min p (1 - p) ≤ h p - p := by
    intro p hp
    rcases le_or_gt p (1/2) with hp2 | hp2
    · rw [min_eq_left (by linarith)]
      have := hh.conc (0) (1/2) (1 - 2 * p) (2 * p) (by simp) (by norm_num)
        (by linarith) (by linarith [hp.1]) (by ring)
      simp only [smul_eq_mul, hh.zero, mul_zero, zero_add] at this
      rw [show 2 * p * (1/2) = p by ring] at this
      rw [hc]; linarith
    · rw [min_eq_right (by linarith)]
      have := hh.conc (1/2) (1) (2 - 2 * p) (2 * p - 1) (by norm_num) (by simp)
        (by linarith [hp.2]) (by linarith) (by ring)
      simp only [smul_eq_mul, hh.one, mul_one] at this
      rw [show (2 - 2 * p) * (1/2) + (2 * p - 1) = p by ring] at this
      rw [hc]; linarith
  -- a median
  set A : Set ℝ := {t | S μ Y t ≤ 1/2} with hA
  have hBA : B ∈ A := by
    show S μ Y B ≤ 1/2
    rw [S_high μ hY.upper]; norm_num
  have hlow : ∀ t ∈ A, -B ≤ t := by
    intro t ht
    by_contra hcon
    have : S μ Y t = 1 := S_low μ fun ω => lt_of_lt_of_le (not_le.1 hcon) (hY.lower ω)
    have ht' : S μ Y t ≤ 1/2 := ht
    linarith
  have hbdd : BddBelow A := ⟨-B, hlow⟩
  set m := sInf A with hm
  have hm1 : -B ≤ m := le_csInf ⟨B, hBA⟩ hlow
  have hm2 : m ≤ B := csInf_le hbdd hBA
  have hmB : |m| ≤ B := abs_le.2 ⟨hm1, hm2⟩
  have above : ∀ t, m < t → S μ Y t ≤ 1/2 := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt ⟨B, hBA⟩ ht
    exact le_trans (S_anti μ Y hst.le) hs
  have below : ∀ t, t < m → 1/2 < S μ Y t := by
    intro t ht
    by_contra hcon
    exact (not_le.2 ht) (csInf_le hbdd (show t ∈ A from not_lt.1 hcon))
  -- the two one-sided expectations
  have up : ∫ ω, max (Y ω) m ∂μ = m + ∫ t in m..B, S μ Y t := by
    rw [expect_eq (hY.max hmB),
      ← intervalIntegral.integral_add_adjacent_intervals (intbleS _ (-B) m) (intbleS _ m B)]
    have e1 : (∫ t in (-B)..m, S μ (fun ω => max (Y ω) m) t) = m + B := by
      have : (∫ t in (-B)..m, S μ (fun ω => max (Y ω) m) t) = ∫ t in (-B)..m, (1:ℝ) := by
        have hne : ∀ᵐ t : ℝ ∂volume, t ≠ m := by simp [ae_iff]
        refine intervalIntegral.integral_congr_ae (hne.mono fun t ht0 ht => ?_)
        rw [uIoc_of_le hm1] at ht
        exact S_low μ fun ω => lt_of_lt_of_le (lt_of_le_of_ne ht.2 ht0) (le_max_right _ _)
      simpa using this
    have e2 : (∫ t in m..B, S μ (fun ω => max (Y ω) m) t) = ∫ t in m..B, S μ Y t := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
      rw [uIoc_of_le hm2] at ht
      unfold S; congr 1; ext ω
      simp [lt_max_iff, not_lt.2 ht.1.le]
    rw [e1, e2]; ring
  have dn : ∫ ω, min (Y ω) m ∂μ = (∫ t in (-B)..m, S μ Y t) - B := by
    rw [expect_eq (hY.min hmB),
      ← intervalIntegral.integral_add_adjacent_intervals (intbleS _ (-B) m) (intbleS _ m B)]
    have e1 : (∫ t in (-B)..m, S μ (fun ω => min (Y ω) m) t) = ∫ t in (-B)..m, S μ Y t := by
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ m := by simp [ae_iff]
      refine intervalIntegral.integral_congr_ae (hne.mono fun t ht0 ht => ?_)
      rw [uIoc_of_le hm1] at ht
      have : t < m := lt_of_le_of_ne ht.2 ht0
      unfold S; congr 1; ext ω
      simp [lt_min_iff, this]
    have e2 : (∫ t in m..B, S μ (fun ω => min (Y ω) m) t) = 0 := by
      have : (∫ t in m..B, S μ (fun ω => min (Y ω) m) t) = ∫ t in m..B, (0:ℝ) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
        rw [uIoc_of_le hm2] at ht
        exact S_high μ fun ω => le_trans (min_le_right _ _) ht.1.le
      simpa using this
    rw [e1, e2, add_zero]
  -- mean absolute deviation from the median
  have imax := (hY.max hmB).integrable (μ := μ)
  have imin := (hY.min hmB).integrable (μ := μ)
  have mad : ∫ ω, |Y ω - m| ∂μ = (∫ t in (-B)..m, (1 - S μ Y t)) + ∫ t in m..B, S μ Y t := by
    have : (fun ω => |Y ω - m|) = fun ω => max (Y ω) m - min (Y ω) m := by
      funext ω; rw [max_sub_min_eq_abs, abs_sub_comm]
    rw [this, integral_sub imax imin, up, dn,
      intervalIntegral.integral_sub intervalIntegrable_const (intbleS _ _ _)]
    simp; ring
  -- lower bound for the distortion premium
  have gint : ∀ a b, IntervalIntegrable (fun t => h (S μ Y t) - S μ Y t) volume a b :=
    fun a b => (intble hh Y a b).sub (intbleS Y a b)
  have prem : choquet μ h Y - ∫ ω, Y ω ∂μ = ∫ t in (-B)..B, (h (S μ Y t) - S μ Y t) := by
    rw [choquet_eq hh hY, expect_eq hY,
      intervalIntegral.integral_sub (intble hh Y _ _) (intbleS _ _ _)]
    ring
  have key : c * ∫ ω, |Y ω - m| ∂μ ≤ choquet μ h Y - ∫ ω, Y ω ∂μ := by
    rw [prem, mad, ← intervalIntegral.integral_add_adjacent_intervals (gint (-B) m) (gint m B),
      mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine add_le_add ?_ ?_
    · refine intervalIntegral.integral_mono_on_of_le_Ioo hm1
        ((intervalIntegrable_const.sub (intbleS _ _ _)).const_mul c) (gint _ _) fun t ht => ?_
      have := below t ht.2
      have h' := conc _ (S_mem μ Y t)
      rwa [min_eq_right (by linarith)] at h'
    · refine intervalIntegral.integral_mono_on_of_le_Ioo hm2
        ((intbleS _ _ _).const_mul c) (gint _ _) fun t ht => ?_
      have := above t ht.1
      have h' := conc _ (S_mem μ Y t)
      rwa [min_eq_left (by linarith)] at h'
  -- pass from the median to the mean
  have half : ∫ ω, |Y ω - ∫ x, Y x ∂μ| ∂μ ≤ 2 * ∫ ω, |Y ω - m| ∂μ := by
    set e := ∫ x, Y x ∂μ with he
    have i1 : Integrable (fun ω => |Y ω - m|) μ := (hY.integrable.sub (integrable_const m)).abs
    have i2 : Integrable (fun ω => |Y ω - e|) μ := (hY.integrable.sub (integrable_const e)).abs
    have h1 : |m - e| ≤ ∫ ω, |Y ω - m| ∂μ := by
      have : e - m = ∫ ω, (Y ω - m) ∂μ := by
        rw [integral_sub hY.integrable (integrable_const m), he]; simp
      rw [abs_sub_comm, this]; exact abs_integral_le_integral_abs
    have h2 : ∫ ω, |Y ω - e| ∂μ ≤ ∫ ω, (|Y ω - m| + |m - e|) ∂μ :=
      integral_mono i2 (i1.add (integrable_const _)) fun ω => abs_sub_le _ _ _
    rw [integral_add i1 (integrable_const _)] at h2
    simp at h2
    linarith
  have := mul_le_mul_of_nonneg_left half (by linarith : 0 ≤ h (1/2) - 1/2)
  have e : (h (1/2) - 1/2) * (2 * ∫ ω, |Y ω - m| ∂μ) = c * ∫ ω, |Y ω - m| ∂μ := by
    rw [hc]; ring
  linarith

/-- **Folding score bound.** `ρ` is the supremum of the concave distortion risk measures
indexed by `H` (Kusuoka, `hK`), is subadditive (`hsub`), and some `h₀ ∈ H` has `h₀ (1/2) > 1/2`. -/
theorem folding_bound
    (ρ : (Ω → ℝ) → ℝ) (H : Set (ℝ → ℝ))
    (hH : ∀ h ∈ H, Distortion h)
    (hK : ∀ (Y : Ω → ℝ) (B : ℝ), Bdd Y B → IsLUB ((fun h => choquet μ h Y) '' H) (ρ Y))
    (hsub : ∀ (Y Z : Ω → ℝ) (B C : ℝ), Bdd Y B → Bdd Z C → ρ (fun ω => Y ω + Z ω) ≤ ρ Y + ρ Z)
    (h₀ : ℝ → ℝ) (h₀H : h₀ ∈ H) (hhalf : 1/2 < h₀ (1/2))
    (X : Ω → ℝ) (B : ℝ) (hX : Bdd X B) :
    ρ (fun ω => |X ω|) ≤
      (2 + 1 / (h₀ (1/2) - 1/2)) * max |ρ X| |ρ (fun ω => -X ω)| := by
  set M := max |ρ X| |ρ (fun ω => -X ω)| with hM
  have hh₀ := hH _ h₀H
  have h0 : |(0:ℝ)| ≤ B := by simpa using hX.nonneg
  set k := h₀ (1/2) - 1/2 with hk
  have kpos : 0 < k := by linarith
  have khalf : 2 * k ≤ 1 := by
    have := (hh₀.mono (a := 1/2) (b := 1) (by norm_num) (by simp) (by norm_num))
    rw [hh₀.one] at this
    linarith
  -- positive parts
  have pos : ∀ Y : Ω → ℝ, Bdd Y B →
      ρ (fun ω => max (Y ω) 0) ≤ ρ Y + ∫ ω, max (-Y ω) 0 ∂μ := by
    intro Y hY
    refine (isLUB_le_iff (hK _ B (hY.max h0))).2 ?_
    rintro _ ⟨h, hmem, rfl⟩
    have s := choquet_split (μ := μ) (hH h hmem) hY
    have e := expect_le_choquet (μ := μ) (hH h hmem) (hY.min h0)
    have u : choquet μ h Y ≤ ρ Y := (hK Y B hY).1 ⟨h, hmem, rfl⟩
    have n : ∫ ω, max (-Y ω) 0 ∂μ = -∫ ω, min (Y ω) 0 ∂μ := by
      rw [← integral_neg]; congr 1; funext ω
      rw [← max_neg_neg, neg_zero]
    linarith
  -- size of `E |X|`
  set e := ∫ x, X x ∂μ with he
  set D := ∫ ω, |X ω - e| ∂μ with hD
  have Dnn : 0 ≤ D := integral_nonneg fun _ => abs_nonneg _
  have low : ∀ Y : Ω → ℝ, Bdd Y B → (∫ x, Y x ∂μ) + k * (∫ ω, |Y ω - ∫ x, Y x ∂μ| ∂μ) ≤ ρ Y := by
    intro Y hY
    have a := choquet_dev (μ := μ) hh₀ hY hhalf.le
    rw [← hk] at a
    have b : choquet μ h₀ Y ≤ ρ Y := (hK Y B hY).1 ⟨h₀, h₀H, rfl⟩
    linarith
  have l1 : e + k * D ≤ M :=
    le_trans (low X hX) (le_trans (le_abs_self _) (le_max_left _ _))
  have l2 : -e + k * D ≤ M := by
    have a := low _ hX.neg
    have en : ∫ x, -X x ∂μ = -e := by rw [integral_neg]
    have dn : (∫ ω, |-X ω - ∫ x, -X x ∂μ| ∂μ) = D := by
      rw [en, hD]; congr 1; funext ω
      rw [← abs_neg]; congr 1; ring
    rw [dn, en] at a
    exact le_trans a (le_trans (le_abs_self _) (le_max_right _ _))
  have l3 : |e| + k * D ≤ M := by
    rcases abs_cases e with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
  have EX : ∫ ω, |X ω| ∂μ ≤ |e| + D := by
    have i : Integrable (fun ω => |X ω - e|) μ := (hX.integrable.sub (integrable_const e)).abs
    have := integral_mono hX.abs.integrable (i.add (integrable_const |e|)) fun ω => by
      have := abs_sub_abs_le_abs_sub (X ω) e
      simp only [Pi.add_apply]; linarith
    rw [integral_add' i (integrable_const _)] at this
    simp at this
    linarith
  have EXM : k * ∫ ω, |X ω| ∂μ ≤ M := by
    have a := mul_le_mul_of_nonneg_left EX kpos.le
    have b : k * |e| ≤ |e| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    rw [mul_add] at a
    linarith
  -- assembly
  have P := pos X hX
  have N := pos _ hX.neg
  simp only [neg_neg] at N
  have pp := hX.max h0
  have nn := hX.neg.max h0
  have dec : (fun ω => |X ω|) = fun ω => max (X ω) 0 + max (-X ω) 0 := by
    funext ω
    rcases le_total 0 (X ω) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.2 h), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_add]
  have sub := hsub _ _ B B pp nn
  rw [← dec] at sub
  have parts : (∫ ω, max (-X ω) 0 ∂μ) + ∫ ω, max (X ω) 0 ∂μ = ∫ ω, |X ω| ∂μ := by
    rw [dec, integral_add pp.integrable nn.integrable, add_comm]
  have r1 : ρ X ≤ M := le_trans (le_abs_self _) (le_max_left _ _)
  have r2 : ρ (fun ω => -X ω) ≤ M := le_trans (le_abs_self _) (le_max_right _ _)
  have E1 : ∫ ω, |X ω| ∂μ ≤ 1 / k * M := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ kpos, mul_comm]; exact EXM
  rw [add_mul]
  linarith

/-- A concave distortion other than the identity has `h (1/2) > 1/2`. -/
lemma half_lt {h : ℝ → ℝ} (hh : Distortion h) (ne : ∃ t ∈ Icc (0:ℝ) 1, h t ≠ t) :
    1/2 < h (1/2) := by
  obtain ⟨t, ht, hne⟩ := ne
  have hlt : t < h t := lt_of_le_of_ne (hh.le_self ht) (Ne.symm hne)
  rcases le_or_gt t (1/2) with h2 | h2
  · have := hh.conc (t) (1) (1 / (2 * (1 - t))) (1 - 1 / (2 * (1 - t))) ht (by simp)
      (by apply div_nonneg <;> linarith)
      (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) (by ring)
    simp only [smul_eq_mul, hh.one, mul_one] at this
    have e : 1 / (2 * (1 - t)) * t + (1 - 1 / (2 * (1 - t))) = 1/2 := by
      have : (1 - t) ≠ 0 := by linarith
      field_simp; ring
    rw [e] at this
    have p : 0 < 1 / (2 * (1 - t)) := by apply div_pos <;> linarith
    have q := mul_lt_mul_of_pos_left hlt p
    linarith
  · have tpos : 0 < t := by linarith
    have := hh.conc (0) (t) (1 - 1 / (2 * t)) (1 / (2 * t)) (by simp) ht
      (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
      (by apply div_nonneg <;> linarith) (by ring)
    simp only [smul_eq_mul, hh.zero, mul_zero, zero_add] at this
    have e : 1 / (2 * t) * t = 1/2 := by field_simp
    rw [e] at this
    have p : 0 < 1 / (2 * t) := by apply div_pos <;> linarith
    have q := mul_lt_mul_of_pos_left hlt p
    linarith

/-- **Remark A.6.** If some distortion in the representation is not the identity,
the folding score is finite. -/
theorem folding_score_finite
    (ρ : (Ω → ℝ) → ℝ) (H : Set (ℝ → ℝ))
    (hH : ∀ h ∈ H, Distortion h)
    (hK : ∀ (Y : Ω → ℝ) (B : ℝ), Bdd Y B → IsLUB ((fun h => choquet μ h Y) '' H) (ρ Y))
    (hsub : ∀ (Y Z : Ω → ℝ) (B C : ℝ), Bdd Y B → Bdd Z C → ρ (fun ω => Y ω + Z ω) ≤ ρ Y + ρ Z)
    (ne : ∃ h ∈ H, ∃ t ∈ Icc (0:ℝ) 1, h t ≠ t) :
    ∃ s : ℝ, ∀ (X : Ω → ℝ) (B : ℝ), Bdd X B →
      ρ (fun ω => |X ω|) ≤ s * max |ρ X| |ρ (fun ω => -X ω)| := by
  obtain ⟨h₀, hmem, ne⟩ := ne
  exact ⟨_, fun X B hX =>
    folding_bound ρ H hH hK hsub h₀ hmem (half_lt (hH _ hmem) ne) X B hX⟩

/-- If `ρ` is not the expectation, the representation contains a non-identity distortion. -/
lemma exists_ne_id
    (ρ : (Ω → ℝ) → ℝ) (H : Set (ℝ → ℝ))
    (hH : ∀ h ∈ H, Distortion h)
    (hK : ∀ (Y : Ω → ℝ) (B : ℝ), Bdd Y B → IsLUB ((fun h => choquet μ h Y) '' H) (ρ Y))
    (notE : ∃ (Y : Ω → ℝ) (B : ℝ), Bdd Y B ∧ ρ Y ≠ ∫ ω, Y ω ∂μ) :
    ∃ h ∈ H, ∃ t ∈ Icc (0:ℝ) 1, h t ≠ t := by
  obtain ⟨Y, B, hY, hne⟩ := notE
  by_contra hc
  push Not at hc
  have val : ∀ h ∈ H, choquet μ h Y = ∫ ω, Y ω ∂μ := by
    intro h hmem
    rw [choquet_eq (hH h hmem) hY, expect_eq hY]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact hc h hmem _ (S_mem μ Y t)
  have L := hK Y B hY
  have Hne : H.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    rw [he, image_empty, isLUB_empty_iff] at L
    exact not_isBot _ L
  have : (fun h => choquet μ h Y) '' H = {∫ ω, Y ω ∂μ} := by
    rw [image_congr val, Hne.image_const]
  rw [this] at L
  exact hne (L.unique isLUB_singleton)

#print axioms folding_bound
#print axioms folding_score_finite
#print axioms exists_ne_id

end FoldingScore

namespace GateNV
open MeasureTheory Set FoldingScore

noncomputable def μ2 : Measure Bool := (2:ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)
instance : IsProbabilityMeasure μ2 := ⟨by
  simp [μ2, one_add_one_eq_two, ENNReal.inv_two_add_inv_two]⟩
noncomputable def h0 (t : ℝ) : ℝ := if t ≤ 0 then 0 else 1
lemma dist : Distortion h0 where
  zero := by simp [h0]
  one := by simp [h0]
  mono := fun a _ b _ hab => by
    unfold h0; split_ifs <;> linarith
  concave := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, h0]
    have hx0 : 0 ≤ x := hx.1
    have hy0 : 0 ≤ y := hy.1
    have pos : ∀ t : ℝ, 0 < t → (if t ≤ 0 then (0:ℝ) else 1) = 1 := fun t ht => by
      rw [if_neg (not_le.2 ht)]
    have le1 : ∀ t : ℝ, (if t ≤ 0 then (0:ℝ) else 1) ≤ 1 := fun t => by split_ifs <;> norm_num
    have nn : ∀ t : ℝ, 0 ≤ (if t ≤ 0 then (0:ℝ) else 1) := fun t => by split_ifs <;> norm_num
    by_cases hz : 0 < a * x + b * y
    · rw [pos _ hz]
      nlinarith [mul_le_mul_of_nonneg_left (le1 x) ha, mul_le_mul_of_nonneg_left (le1 y) hb]
    · have hz' : a * x + b * y ≤ 0 := not_lt.1 hz
      have p : a * x = 0 := le_antisymm (by nlinarith [mul_nonneg hb hy0]) (mul_nonneg ha hx0)
      have q : b * y = 0 := le_antisymm (by nlinarith [mul_nonneg ha hx0]) (mul_nonneg hb hy0)
      have ex : a * (if x ≤ 0 then (0:ℝ) else 1) = 0 := by
        rcases mul_eq_zero.1 p with h | h
        · rw [h, zero_mul]
        · rw [if_pos h.le, mul_zero]
      have ey : b * (if y ≤ 0 then (0:ℝ) else 1) = 0 := by
        rcases mul_eq_zero.1 q with h | h
        · rw [h, zero_mul]
        · rw [if_pos h.le, mul_zero]
      rw [ex, ey, if_pos hz', add_zero]

noncomputable def ρ2 (Y : Bool → ℝ) : ℝ := max (Y true) (Y false)

lemma S_zero (Y : Bool → ℝ) (t : ℝ) : h0 (S μ2 Y t) = if t < ρ2 Y then 1 else 0 := by
  have key : S μ2 Y t ≤ 0 ↔ ¬ t < ρ2 Y := by
    have : S μ2 Y t ≤ 0 ↔ μ2 {ω | t < Y ω} = 0 := by
      unfold S
      rw [← measureReal_eq_zero_iff]
      exact ⟨fun h => le_antisymm h measureReal_nonneg, fun h => h.le⟩
    rw [this]
    unfold ρ2 μ2
    by_cases a : t < Y true <;> by_cases b : t < Y false <;> simp [a, b, lt_max_iff]
  unfold h0
  by_cases c : t < ρ2 Y
  · rw [if_neg (fun h => key.1 h c), if_pos c]
  · rw [if_pos (key.2 c), if_neg c]

lemma ch (Y : Bool → ℝ) (B : ℝ) (hY : Bdd Y B) : choquet μ2 h0 Y = ρ2 Y := by
  rw [choquet_eq dist hY]
  have e : (fun t => h0 (S μ2 Y t)) = fun t => if t < ρ2 Y then (1:ℝ) else 0 :=
    funext (S_zero Y)
  rw [e]
  have hB := hY.nonneg
  have h1 := (abs_le.1 (hY.le true)); have h2 := (abs_le.1 (hY.le false))
  have lo : -B ≤ ρ2 Y := le_trans h1.1 (le_max_left _ _)
  have hi : ρ2 Y ≤ B := max_le h1.2 h2.2
  have i : (∫ t in (-B)..B, (if t < ρ2 Y then (1:ℝ) else 0)) = ρ2 Y + B := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have : (fun t => if t < ρ2 Y then (1:ℝ) else 0) = (Iio (ρ2 Y)).indicator (fun _ => (1:ℝ)) := by
      funext t; simp [indicator_apply]
    rw [this, setIntegral_indicator measurableSet_Iio]
    have : Ioc (-B) B ∩ Iio (ρ2 Y) = Ioo (-B) (ρ2 Y) := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      constructor
      · intro h; exact ⟨h.1.1, h.2⟩
      · intro h; exact ⟨⟨h.1, (h.2.le.trans hi)⟩, h.2⟩
    rw [this, setIntegral_const, Real.volume_real_Ioo_of_le lo, smul_eq_mul, mul_one, sub_neg_eq_add]
  rw [i]; ring

/-- Non-vacuity: all hypotheses hold for the maximum of two equally likely states, which is not E. -/
example : (∀ h ∈ ({h0} : Set (ℝ → ℝ)), Distortion h) ∧
    (∀ (Y : Bool → ℝ) (B : ℝ), Bdd Y B → IsLUB ((fun h => choquet μ2 h Y) '' {h0}) (ρ2 Y)) ∧
    (∀ (Y Z : Bool → ℝ) (B C : ℝ), Bdd Y B → Bdd Z C → ρ2 (fun ω => Y ω + Z ω) ≤ ρ2 Y + ρ2 Z) ∧
    (∃ h ∈ ({h0} : Set (ℝ → ℝ)), ∃ t ∈ Icc (0:ℝ) 1, h t ≠ t) := by
  refine ⟨fun h hh => ?_, fun Y B hY => ?_, fun Y Z _ _ _ _ => ?_, ⟨h0, rfl, 1/2, by norm_num, ?_⟩⟩
  · rw [mem_singleton_iff.1 hh]; exact dist
  · rw [image_singleton, ch Y B hY]; exact isLUB_singleton
  · exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  · norm_num [h0]
#print axioms ch

end GateNV
